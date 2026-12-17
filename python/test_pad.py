"""Differential tests of `Numeric.NDArray.Pad`: `pad` in the modes constant (scalar value), edge,
reflect, symmetric and wrap, on arrays of every data type, with widths longer than the axes."""

import numpy as np
from hypothesis import given
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from harness import check
from strategies import ALL_DTYPES, arrays

DTYPES = st.sampled_from(ALL_DTYPES)
SMALL_SHAPES = hnp.array_shapes(min_dims=0, max_dims=3, min_side=0, max_side=4)
MODES = st.sampled_from(["constant", "edge", "reflect", "symmetric", "wrap"])


@st.composite
def pad_cases(draw):
    dt = draw(DTYPES)
    a = draw(SMALL_SHAPES.flatmap(lambda s: arrays(dt, s)))
    c = draw(arrays(dt, ()))
    nw = a.ndim if draw(st.integers(0, 9)) > 0 else draw(st.integers(0, 4))
    widths = [(draw(st.integers(0, 9)), draw(st.integers(0, 9))) for _ in range(nw)]
    return a, c, widths, draw(MODES)


@given(pad_cases())
def test_pad(case):
    a, c, widths, mode = case
    arg = ",".join(f"{b}:{e}" for b, e in widths)
    kw = {"constant_values": c} if mode == "constant" else {}
    # NumPy broadcasts a single pair of widths to every axis; pass one pair per axis, or an
    # explicitly wrong number of pairs that NumPy also rejects.
    if not widths:
        pw = 0 if a.ndim == 0 else np.zeros((0, 2), int)
    elif len(widths) == 1 and a.ndim != 1:
        pw = widths + [(0, 0)] * 9
    else:
        pw = widths
    check("pad", [a, c], [arg, mode], lambda: np.pad(a, pw, mode=mode, **kw))
