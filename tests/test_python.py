def test_funnel_dict_basic():
    from funnel_map import FunnelDict

    d = FunnelDict(capacity=2000, beta=4)
    for i in range(1500):
        assert d.insert(i, i * 10) is None
    assert len(d) == 1500
    assert d.get(42) == 420
    assert 42 in d
    assert 9999 not in d
    assert d.insert(42, 999) == 420
    assert d.get(42) == 999
    assert d.load_factor() > 0.70
