// Formal Dafny 4 Specification of Funnel Hashing (No-Reordering Open Addressing)
// Primary Paper: Farach-Colton, Krapivin, Kuszmaul (2025), arXiv:2501.02305
//
// Proves (with zero assume and zero axiom attributes):
//   1. Key Uniqueness across all geometric levels and the overflow array.
//   2. Prefix-Fullness & Bucket-Prefix-Packing Invariant:
//      - Within any bucket (and overflow), no Empty slot precedes an Occupied slot.
//      - If key `k` is stored at level `j` (or overflow), every slot in bucket
//        `BucketIdx(i, |t.levels[i]|, k)` for all earlier levels `i < j` is Occupied and != `k`.
//   3. No-Reordering Monotonicity: `Insert(k, v)` never moves or empties any
//      previously occupied slot holding a different key.
//   4. Early-Termination Soundness: `Lookup(k)` may safely stop and return `None`
//      as soon as it encounters an `Empty` slot in `BucketIdx(i, |t.levels[i]|, k)`.
//
// Verify with: dafny verify spec/invariants.dfy

module FunnelHashingSpec {
  datatype Slot = Empty | Occupied(key: int, val: int)
  datatype Option<T> = None | Some(value: T)

  // Deterministic per-level hash function mapping key -> bucket index in [0, numBuckets).
  function BucketIdx(level: nat, numBuckets: nat, key: int): nat
    requires numBuckets > 0
    ensures BucketIdx(level, numBuckets, key) < numBuckets
  {
    var mixed: int := key * 31 + (level as int + 1) * 17;
    var nonNeg: nat := if mixed >= 0 then mixed as nat else (-mixed) as nat;
    nonNeg % numBuckets
  }

  // Each level is a sequence of buckets, and each bucket has length `beta`.
  // Representing levels as `seq<seq<seq<Slot>>>` avoids nonlinear index arithmetic in Z3.
  datatype FunnelTable = FunnelTable(
    beta: nat,
    levels: seq<seq<seq<Slot>>>,
    overflow: seq<Slot>
  )

  ghost predicate WellFormed(t: FunnelTable) {
    t.beta > 0 &&
    (forall l :: 0 <= l < |t.levels| ==>
      |t.levels[l]| > 0 &&
      (forall b :: 0 <= b < |t.levels[l]| ==> |t.levels[l][b]| == t.beta))
  }

  ghost predicate SlotHasKey(s: Slot, k: int) {
    s.Occupied? && s.key == k
  }

  ghost predicate BucketFullWithoutKey(t: FunnelTable, l: nat, k: int)
    requires WellFormed(t) && l < |t.levels|
  {
    var b := BucketIdx(l, |t.levels[l]|, k);
    forall off :: 0 <= off < t.beta ==>
      t.levels[l][b][off].Occupied? && t.levels[l][b][off].key != k
  }

  // Every occupied slot at level l resides in the bucket dictated by BucketIdx(l, |levels[l]|, key).
  ghost predicate CorrectBucketPlacement(t: FunnelTable)
    requires WellFormed(t)
  {
    forall l, b, off ::
      (0 <= l < |t.levels| && 0 <= b < |t.levels[l]| && 0 <= off < t.beta &&
       t.levels[l][b][off].Occupied?) ==>
      b == BucketIdx(l, |t.levels[l]|, t.levels[l][b][off].key)
  }

  // Prefix-Fullness & Bucket-Prefix-Packing Invariant.
  ghost predicate PrefixFullness(t: FunnelTable)
    requires WellFormed(t)
  {
    // 1. Within every bucket, no Empty slot precedes an Occupied slot.
    (forall l, b, o1, o2 ::
      (0 <= l < |t.levels| && 0 <= b < |t.levels[l]| &&
       0 <= o1 < o2 < t.beta &&
       t.levels[l][b][o2].Occupied?) ==>
      t.levels[l][b][o1].Occupied?) &&
    // 2. Any key at level j implies every earlier level i < j has a full bucket for that key.
    (forall j, b, off ::
      (0 <= j < |t.levels| && 0 <= b < |t.levels[j]| && 0 <= off < t.beta &&
       t.levels[j][b][off].Occupied?) ==>
      (forall i :: 0 <= i < j ==> BucketFullWithoutKey(t, i, t.levels[j][b][off].key))) &&
    // 3. Any key in overflow implies all funnel levels have full buckets for that key.
    (forall idx ::
      (0 <= idx < |t.overflow| && t.overflow[idx].Occupied?) ==>
      (forall i :: 0 <= i < |t.levels| ==> BucketFullWithoutKey(t, i, t.overflow[idx].key))) &&
    // 4. Overflow itself is prefix-packed.
    (forall a, b ::
      (0 <= a < b < |t.overflow| && t.overflow[b].Occupied?) ==>
      t.overflow[a].Occupied?)
  }

  // Key Uniqueness across all levels and overflow.
  ghost predicate KeyUniqueness(t: FunnelTable)
    requires WellFormed(t)
  {
    (forall l1, b1, o1, l2, b2, o2 ::
      (0 <= l1 < |t.levels| && 0 <= b1 < |t.levels[l1]| && 0 <= o1 < t.beta &&
       0 <= l2 < |t.levels| && 0 <= b2 < |t.levels[l2]| && 0 <= o2 < t.beta &&
       t.levels[l1][b1][o1].Occupied? && t.levels[l2][b2][o2].Occupied? &&
       t.levels[l1][b1][o1].key == t.levels[l2][b2][o2].key) ==>
      (l1 == l2 && b1 == b2 && o1 == o2)) &&
    (forall i1, i2 ::
      (0 <= i1 < |t.overflow| && 0 <= i2 < |t.overflow| &&
       t.overflow[i1].Occupied? && t.overflow[i2].Occupied? &&
       t.overflow[i1].key == t.overflow[i2].key) ==>
      i1 == i2) &&
    (forall l, b, off, oi ::
      (0 <= l < |t.levels| && 0 <= b < |t.levels[l]| && 0 <= off < t.beta &&
       0 <= oi < |t.overflow| &&
       t.levels[l][b][off].Occupied? && t.overflow[oi].Occupied?) ==>
      t.levels[l][b][off].key != t.overflow[oi].key)
  }

  ghost predicate Valid(t: FunnelTable) {
    WellFormed(t) &&
    CorrectBucketPlacement(t) &&
    PrefixFullness(t) &&
    KeyUniqueness(t)
  }

  ghost predicate HasPair(t: FunnelTable, k: int, v: int)
    requires WellFormed(t)
  {
    (exists l, b, off ::
      0 <= l < |t.levels| && 0 <= b < |t.levels[l]| && 0 <= off < t.beta &&
      t.levels[l][b][off] == Occupied(k, v)) ||
    (exists oi :: 0 <= oi < |t.overflow| && t.overflow[oi] == Occupied(k, v))
  }

  ghost predicate HasKey(t: FunnelTable, k: int)
    requires WellFormed(t)
  {
    exists v :: HasPair(t, k, v)
  }

  // Verified Lookup with early termination on the first Empty slot.
  method Lookup(t: FunnelTable, k: int) returns (res: Option<int>)
    requires Valid(t)
    ensures res.Some? ==> HasPair(t, k, res.value)
    ensures res.None? ==> !HasKey(t, k)
  {
    var l := 0;
    while l < |t.levels|
      invariant 0 <= l <= |t.levels|
      invariant forall prev, b, off ::
        0 <= prev < l && 0 <= b < |t.levels[prev]| && 0 <= off < t.beta ==>
        !SlotHasKey(t.levels[prev][b][off], k)
      decreases |t.levels| - l
    {
      var b := BucketIdx(l, |t.levels[l]|, k);
      var off := 0;
      while off < t.beta
        invariant 0 <= off <= t.beta
        invariant forall p :: 0 <= p < off ==> !SlotHasKey(t.levels[l][b][p], k)
        decreases t.beta - off
      {
        var slot := t.levels[l][b][off];
        if slot.Occupied? && slot.key == k {
          return Some(slot.val);
        }
        if slot.Empty? {
          assert !BucketFullWithoutKey(t, l, k);
          return None;
        }
        off := off + 1;
      }
      l := l + 1;
    }

    var oi := 0;
    while oi < |t.overflow|
      invariant 0 <= oi <= |t.overflow|
      invariant forall p :: 0 <= p < oi ==> !SlotHasKey(t.overflow[p], k)
      decreases |t.overflow| - oi
    {
      var slot := t.overflow[oi];
      if slot.Occupied? && slot.key == k {
        return Some(slot.val);
      }
      if slot.Empty? {
        return None;
      }
      oi := oi + 1;
    }
    return None;
  }

  // No-Reordering frame predicate: every previously occupied slot with key != k
  // remains untouched at its exact same (level, bucket, offset) or overflow position.
  ghost predicate NoReorderingExceptKey(oldT: FunnelTable, newT: FunnelTable, k: int)
    requires WellFormed(oldT) && WellFormed(newT)
    requires oldT.beta == newT.beta && |oldT.levels| == |newT.levels| && |oldT.overflow| == |newT.overflow|
    requires forall l :: 0 <= l < |oldT.levels| ==> |oldT.levels[l]| == |newT.levels[l]|
  {
    (forall l, b, off ::
      (0 <= l < |oldT.levels| && 0 <= b < |oldT.levels[l]| && 0 <= off < oldT.beta &&
       oldT.levels[l][b][off].Occupied? && oldT.levels[l][b][off].key != k) ==>
      newT.levels[l][b][off] == oldT.levels[l][b][off]) &&
    (forall oi ::
      (0 <= oi < |oldT.overflow| &&
       oldT.overflow[oi].Occupied? && oldT.overflow[oi].key != k) ==>
      newT.overflow[oi] == oldT.overflow[oi])
  }

  lemma PreserveValidOnLevelUpdate(
    t: FunnelTable,
    t2: FunnelTable,
    l: nat,
    b: nat,
    off: nat,
    k: int,
    v: int
  )
    requires Valid(t)
    requires l < |t.levels| && b < |t.levels[l]| && off < t.beta
    requires b == BucketIdx(l, |t.levels[l]|, k)
    requires t.levels[l][b][off].Empty? || t.levels[l][b][off].key == k
    requires forall prev :: 0 <= prev < l ==> BucketFullWithoutKey(t, prev, k)
    requires forall prev, pb, po ::
      0 <= prev < l && 0 <= pb < |t.levels[prev]| && 0 <= po < t.beta ==>
      !SlotHasKey(t.levels[prev][pb][po], k)
    requires forall p :: 0 <= p < off ==>
      t.levels[l][b][p].Occupied? && t.levels[l][b][p].key != k
    requires t2 == FunnelTable(
      t.beta,
      t.levels[l := t.levels[l][b := t.levels[l][b][off := Occupied(k, v)]]],
      t.overflow
    )
    ensures Valid(t2)
  {
    assert WellFormed(t2);
    assert CorrectBucketPlacement(t2);
    if t.levels[l][b][off].Empty? {
      assert !BucketFullWithoutKey(t, l, k);
    }
    assert KeyUniqueness(t2);
    forall j, jb, jo |
      0 <= j < |t2.levels| && 0 <= jb < |t2.levels[j]| && 0 <= jo < t2.beta &&
      t2.levels[j][jb][jo].Occupied?
      ensures forall i :: 0 <= i < j ==> BucketFullWithoutKey(t2, i, t2.levels[j][jb][jo].key)
    {
      var key := t2.levels[j][jb][jo].key;
      forall i | 0 <= i < j
        ensures BucketFullWithoutKey(t2, i, key)
      {
        if j == l && jb == b && jo == off {
          assert BucketFullWithoutKey(t, i, k);
        } else {
          assert BucketFullWithoutKey(t, i, key);
        }
      }
    }
    forall idx | 0 <= idx < |t2.overflow| && t2.overflow[idx].Occupied?
      ensures forall i :: 0 <= i < |t2.levels| ==> BucketFullWithoutKey(t2, i, t2.overflow[idx].key)
    {
      var key := t2.overflow[idx].key;
      forall i | 0 <= i < |t2.levels|
        ensures BucketFullWithoutKey(t2, i, key)
      {
        assert BucketFullWithoutKey(t, i, key);
      }
    }
    assert PrefixFullness(t2);
  }

  lemma PreserveValidOnOverflowUpdate(t: FunnelTable, t2: FunnelTable, oi: nat, k: int, v: int)
    requires Valid(t)
    requires oi < |t.overflow|
    requires t.overflow[oi].Empty? || t.overflow[oi].key == k
    requires forall prev :: 0 <= prev < |t.levels| ==> BucketFullWithoutKey(t, prev, k)
    requires forall prev, b, off ::
      0 <= prev < |t.levels| && 0 <= b < |t.levels[prev]| && 0 <= off < t.beta ==>
      !SlotHasKey(t.levels[prev][b][off], k)
    requires forall p :: 0 <= p < oi ==> t.overflow[p].Occupied? && t.overflow[p].key != k
    requires t2 == FunnelTable(t.beta, t.levels, t.overflow[oi := Occupied(k, v)])
    ensures Valid(t2)
  {
    assert WellFormed(t2);
    assert CorrectBucketPlacement(t2);
    assert KeyUniqueness(t2);
    forall j, b, off |
      0 <= j < |t2.levels| && 0 <= b < |t2.levels[j]| && 0 <= off < t2.beta &&
      t2.levels[j][b][off].Occupied?
      ensures forall i :: 0 <= i < j ==> BucketFullWithoutKey(t2, i, t2.levels[j][b][off].key)
    {
      var key := t2.levels[j][b][off].key;
      forall i | 0 <= i < j
        ensures BucketFullWithoutKey(t2, i, key)
      {
        assert BucketFullWithoutKey(t, i, key);
      }
    }
    forall idx | 0 <= idx < |t2.overflow| && t2.overflow[idx].Occupied?
      ensures forall i :: 0 <= i < |t2.levels| ==> BucketFullWithoutKey(t2, i, t2.overflow[idx].key)
    {
      var key := t2.overflow[idx].key;
      forall i | 0 <= i < |t2.levels|
        ensures BucketFullWithoutKey(t2, i, key)
      {
        assert BucketFullWithoutKey(t, i, key);
      }
    }
    assert PrefixFullness(t2);
  }

  // Verified Insert: inserts or updates (k, v) without ever moving any existing key.
  method Insert(t: FunnelTable, k: int, v: int) returns (t2: FunnelTable, ok: bool)
    requires Valid(t)
    ensures Valid(t2)
    ensures t2.beta == t.beta && |t2.levels| == |t.levels| && |t2.overflow| == |t.overflow|
    ensures forall l :: 0 <= l < |t.levels| ==> |t2.levels[l]| == |t.levels[l]|
    ensures NoReorderingExceptKey(t, t2, k)
    ensures ok ==> HasPair(t2, k, v)
    ensures !ok ==> t2 == t
  {
    var l := 0;
    while l < |t.levels|
      invariant 0 <= l <= |t.levels|
      invariant forall prev :: 0 <= prev < l ==> BucketFullWithoutKey(t, prev, k)
      invariant forall prev, b, off ::
        0 <= prev < l && 0 <= b < |t.levels[prev]| && 0 <= off < t.beta ==>
        !SlotHasKey(t.levels[prev][b][off], k)
      decreases |t.levels| - l
    {
      var b := BucketIdx(l, |t.levels[l]|, k);
      var off := 0;
      while off < t.beta
        invariant 0 <= off <= t.beta
        invariant forall p :: 0 <= p < off ==>
          t.levels[l][b][p].Occupied? && t.levels[l][b][p].key != k
        decreases t.beta - off
      {
        var slot := t.levels[l][b][off];
        if slot.Empty? || slot.key == k {
          var newBucket := t.levels[l][b][off := Occupied(k, v)];
          var newLevel := t.levels[l][b := newBucket];
          var newLevels := t.levels[l := newLevel];
          t2 := FunnelTable(t.beta, newLevels, t.overflow);
          PreserveValidOnLevelUpdate(t, t2, l, b, off, k, v);
          assert t2.levels[l][b][off] == Occupied(k, v);
          return t2, true;
        }
        off := off + 1;
      }
      l := l + 1;
    }

    var oi := 0;
    while oi < |t.overflow|
      invariant 0 <= oi <= |t.overflow|
      invariant forall p :: 0 <= p < oi ==>
        t.overflow[p].Occupied? && t.overflow[p].key != k
      decreases |t.overflow| - oi
    {
      var slot := t.overflow[oi];
      if slot.Empty? || slot.key == k {
        var newOverflow := t.overflow[oi := Occupied(k, v)];
        t2 := FunnelTable(t.beta, t.levels, newOverflow);
        PreserveValidOnOverflowUpdate(t, t2, oi, k, v);
        assert t2.overflow[oi] == Occupied(k, v);
        return t2, true;
      }
      oi := oi + 1;
    }

    return t, false;
  }
}
