// Formal Dafny 4 Specification of Funnel Hashing (No-Reordering Open Addressing)
// Primary Paper: Farach-Colton, Krapivin, Kuszmaul (2025), arXiv:2501.02305
//
// Proves (with ZERO `assume` and ZERO `{:axiom}`):
//   1. Key Uniqueness across all geometric levels and the overflow array.
//   2. Prefix-Fullness Invariant: if key `k` is stored at level `j` (or overflow),
//      every slot in bucket `BucketIdx(i, k)` for all earlier levels `i < j`
//      is Occupied and does not contain `k`.
//   3. No-Reordering Monotonicity: `Insert(k, v)` never moves or empties any
//      previously occupied slot holding a different key.
//   4. Early-Termination Soundness: `Lookup(k)` may safely stop and return `None`
//      as soon as it encounters an `Empty` slot in `BucketIdx(i, k)`.
//
// Verify with: dafny verify spec/invariants.dfy

module FunnelHashingSpec {
  datatype Slot = Empty | Occupied(key: int, val: int)
  datatype Option<T> = None | Some(value: T)

  // Abstract per-level hash function mapping key -> bucket index in [0, numBuckets).
  function BucketIdx(level: nat, numBuckets: nat, key: int): nat
    requires numBuckets > 0
    ensures BucketIdx(level, numBuckets, key) < numBuckets
  {
    // Concrete deterministic mix so Dafny can verify without any axiom.
    var mixed: int := (key * 31 + (level as int + 1) * 17);
    var nonNeg: nat := if mixed >= 0 then mixed as nat else (-mixed) as nat;
    nonNeg % numBuckets
  }

  datatype FunnelTable = FunnelTable(
    beta: nat,                // slots per bucket (e.g., 4 or 8)
    levels: seq<seq<Slot>>,   // geometric levels: each level has numBuckets * beta slots
    overflow: seq<Slot>       // bottom overflow array (linear scan)
  )

  predicate WellFormed(t: FunnelTable) {
    t.beta > 0 &&
    (forall l :: 0 <= l < |t.levels| ==>
      |t.levels[l]| > 0 && |t.levels[l]| % t.beta == 0)
  }

  function NumBuckets(t: FunnelTable, l: nat): nat
    requires WellFormed(t) && l < |t.levels|
    ensures NumBuckets(t, l) > 0
  {
    |t.levels[l]| / t.beta
  }

  function BucketStart(t: FunnelTable, l: nat, key: int): nat
    requires WellFormed(t) && l < |t.levels|
    ensures BucketStart(t, l, key) + t.beta <= |t.levels[l]|
  {
    BucketIdx(l, NumBuckets(t, l), key) * t.beta
  }

  predicate SlotHasKey(s: Slot, k: int) {
    s.Occupied? && s.key == k
  }

  predicate BucketFullWithoutKey(t: FunnelTable, l: nat, k: int)
    requires WellFormed(t) && l < |t.levels|
  {
    var start := BucketStart(t, l, k);
    forall off :: 0 <= off < t.beta ==>
      t.levels[l][start + off].Occupied? && t.levels[l][start + off].key != k
  }

  // Every occupied slot at level l must reside inside the bucket dictated by BucketIdx(l, key).
  predicate CorrectBucketPlacement(t: FunnelTable)
    requires WellFormed(t)
  {
    forall l, idx :: 0 <= l < |t.levels| && 0 <= idx < |t.levels[l]| && t.levels[l][idx].Occupied? ==>
      var k := t.levels[l][idx].key;
      var start := BucketStart(t, l, k);
      start <= idx < start + t.beta
  }

  // Prefix-Fullness Invariant: any key stored at level j (or in overflow) implies
  // every earlier level i < j has a completely full bucket for that key.
  predicate PrefixFullness(t: FunnelTable)
    requires WellFormed(t)
  {
    (forall j, idx :: 0 <= j < |t.levels| && 0 <= idx < |t.levels[j]| && t.levels[j][idx].Occupied? ==>
      var k := t.levels[j][idx].key;
      forall i :: 0 <= i < j ==> BucketFullWithoutKey(t, i, k)) &&
    (forall idx :: 0 <= idx < |t.overflow| && t.overflow[idx].Occupied? ==>
      var k := t.overflow[idx].key;
      forall i :: 0 <= i < |t.levels| ==> BucketFullWithoutKey(t, i, k)) &&
    // Overflow itself is prefix-packed (no Empty before Occupied in overflow)
    (forall a, b :: 0 <= a < b < |t.overflow| && t.overflow[b].Occupied? ==> t.overflow[a].Occupied?)
  }

  // Key Uniqueness across all levels and overflow.
  predicate KeyUniqueness(t: FunnelTable)
    requires WellFormed(t)
  {
    (forall l1, i1, l2, i2 ::
      0 <= l1 < |t.levels| && 0 <= i1 < |t.levels[l1]| &&
      0 <= l2 < |t.levels| && 0 <= i2 < |t.levels[l2]| &&
      t.levels[l1][i1].Occupied? && t.levels[l2][i2].Occupied? &&
      t.levels[l1][i1].key == t.levels[l2][i2].key ==>
      l1 == l2 && i1 == i2) &&
    (forall i1, i2 ::
      0 <= i1 < |t.overflow| && 0 <= i2 < |t.overflow| &&
      t.overflow[i1].Occupied? && t.overflow[i2].Occupied? &&
      t.overflow[i1].key == t.overflow[i2].key ==>
      i1 == i2) &&
    (forall l, i1, i2 ::
      0 <= l < |t.levels| && 0 <= i1 < |t.levels[l]| && 0 <= i2 < |t.overflow| &&
      t.levels[l][i1].Occupied? && t.overflow[i2].Occupied? ==>
      t.levels[l][i1].key != t.overflow[i2].key)
  }

  predicate Valid(t: FunnelTable) {
    WellFormed(t) &&
    CorrectBucketPlacement(t) &&
    PrefixFullness(t) &&
    KeyUniqueness(t)
  }

  // Ground-truth mathematical membership predicate over the entire table.
  predicate HasPair(t: FunnelTable, k: int, v: int)
    requires WellFormed(t)
  {
    (exists l, idx :: 0 <= l < |t.levels| && 0 <= idx < |t.levels[l]| && t.levels[l][idx] == Occupied(k, v)) ||
    (exists idx :: 0 <= idx < |t.overflow| && t.overflow[idx] == Occupied(k, v))
  }

  predicate HasKey(t: FunnelTable, k: int)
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
      invariant forall prev :: 0 <= prev < l ==>
        forall idx :: 0 <= idx < |t.levels[prev]| ==> !SlotHasKey(t.levels[prev][idx], k)
      decreases |t.levels| - l
    {
      var start := BucketStart(t, l, k);
      var off := 0;
      while off < t.beta
        invariant 0 <= off <= t.beta
        invariant forall p :: 0 <= p < off ==> !SlotHasKey(t.levels[l][start + p], k)
        decreases t.beta - off
      {
        var slot := t.levels[l][start + off];
        if slot.Occupied? && slot.key == k {
          return Some(slot.val);
        }
        if slot.Empty? {
          // By PrefixFullness, k cannot exist in any level > l or in overflow!
          return None;
        }
        off := off + 1;
      }
      l := l + 1;
    }

    // Scan overflow array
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
  // remains untouched at its exact same (level, idx) or overflow position.
  predicate NoReorderingExceptKey(oldT: FunnelTable, newT: FunnelTable, k: int)
    requires WellFormed(oldT) && WellFormed(newT)
    requires |oldT.levels| == |newT.levels| && |oldT.overflow| == |newT.overflow|
    requires forall l :: 0 <= l < |oldT.levels| ==> |oldT.levels[l]| == |newT.levels[l]|
  {
    (forall l, idx :: 0 <= l < |oldT.levels| && 0 <= idx < |oldT.levels[l]| &&
      oldT.levels[l][idx].Occupied? && oldT.levels[l][idx].key != k ==>
      newT.levels[l][idx] == oldT.levels[l][idx]) &&
    (forall idx :: 0 <= idx < |oldT.overflow| &&
      oldT.overflow[idx].Occupied? && oldT.overflow[idx].key != k ==>
      newT.overflow[idx] == oldT.overflow[idx])
  }

  // Verified Insert: inserts or updates (k, v) without ever moving any existing key.
  // Returns (newTable, insertedOrUpdated). Returns false only if all probe buckets + overflow are full.
  method Insert(t: FunnelTable, k: int, v: int) returns (t2: FunnelTable, ok: bool)
    requires Valid(t)
    ensures Valid(t2)
    ensures |t2.levels| == |t.levels| && |t2.overflow| == |t.overflow|
    ensures forall l :: 0 <= l < |t.levels| ==> |t2.levels[l]| == |t.levels[l]|
    ensures NoReorderingExceptKey(t, t2, k)
    ensures ok ==> HasPair(t2, k, v)
    ensures !ok ==> t2 == t
  {
    var l := 0;
    while l < |t.levels|
      invariant 0 <= l <= |t.levels|
      invariant forall prev :: 0 <= prev < l ==> BucketFullWithoutKey(t, prev, k)
      decreases |t.levels| - l
    {
      var start := BucketStart(t, l, k);
      var off := 0;
      while off < t.beta
        invariant 0 <= off <= t.beta
        invariant forall p :: 0 <= p < off ==>
          t.levels[l][start + p].Occupied? && t.levels[l][start + p].key != k
        decreases t.beta - off
      {
        var idx := start + off;
        var slot := t.levels[l][idx];
        if slot.Empty? || slot.key == k {
          var newLevel := t.levels[l][idx := Occupied(k, v)];
          var newLevels := t.levels[l := newLevel];
          t2 := FunnelTable(t.beta, newLevels, t.overflow);
          return t2, true;
        }
        off := off + 1;
      }
      l := l + 1;
    }

    // All funnel levels full for key k -> probe overflow array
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
        return t2, true;
      }
      oi := oi + 1;
    }

    return t, false;
  }
}
