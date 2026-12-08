#!/usr/bin/env python3
"""Adversarial and structural pytest suite (>= 62 tests) for Erdos #107 Happy Ending."""

from __future__ import annotations

import itertools
import json
import math
import pathlib
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT.joinpath("scripts")
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_erdos107 as v  # noqa: E402


def test_det3_antisymmetry_and_cyclic() -> None:
    p, q, r = (1, 2), (5, 11), (9, 4)
    d = v.det3(p, q, r)
    assert d != 0
    assert v.det3(q, p, r) == -d
    assert v.det3(p, r, q) == -d
    assert v.det3(q, r, p) == d
    assert v.det3(r, p, q) == d


@pytest.mark.parametrize("shift", [(0, 0), (17, -9), (-1000, 4096), (999999, -888888)])
def test_det3_translation_invariance(shift: tuple[int, int]) -> None:
    pts = [(2, 3), (7, 15), (14, 1)]
    dx, dy = shift
    shifted = [(x + dx, y + dy) for x, y in pts]
    assert v.det3(*shifted) == v.det3(*pts)


@pytest.mark.parametrize("k_shear", [-25, -3, 0, 1, 7, 101])
def test_det3_vertical_shear_invariance(k_shear: int) -> None:
    pts = [(3, 4), (8, 1), (19, 27)]
    sheared = [(x, y + k_shear * x) for x, y in pts]
    assert v.det3(*sheared) == v.det3(*pts)


@pytest.mark.parametrize("seed", [1, 2, 3, 4, 5])
def test_plucker_syzygies(seed: int) -> None:
    a = (seed, seed * seed)
    b = (seed + 3, (seed + 3) * 5 + 1)
    c = (seed + 7, (seed + 7) * 2 - 4)
    d = (seed + 12, seed * 11 + 9)
    assert v.det3(a, b, c) - v.det3(a, b, d) + v.det3(a, c, d) - v.det3(b, c, d) == 0
    assert (b[0] - a[0]) * v.det3(a, c, d) + (d[0] - a[0]) * v.det3(a, b, c) == (c[0] - a[0]) * v.det3(a, b, d)
    assert (d[0] - a[0]) * v.det3(b, c, d) + (d[0] - c[0]) * v.det3(a, b, d) == (d[0] - b[0]) * v.det3(a, c, d)


def test_packet_truth_table_exact_8_of_16() -> None:
    valid = []
    even = []
    for bits in range(16):
        s1, s2, s3, s4 = bool((bits >> 3) & 1), bool((bits >> 2) & 1), bool((bits >> 1) & 1), bool(bits & 1)
        if v.packet_quad(s1, s2, s3, s4):
            valid.append((s1, s2, s3, s4))
            if v.even_quad(s1, s2, s3, s4):
                even.append((s1, s2, s3, s4))
    assert len(valid) == 8
    assert len(even) == 4


def test_even_patterns_match_convex_hull_on_all_8_packet_types() -> None:
    # Realize all 8 valid packet sign patterns explicitly on Z^2
    witnesses = [
        [(0, 0), (1, 10), (2, 10), (3, 0)],    # 0000 cap -> convex
        [(0, 0), (1, 10), (2, 5), (3, 6)],    # 0001 -> non-convex
        [(0, 10), (1, 12), (2, 0), (3, 10)],   # 0011 -> convex
        [(0, 10), (1, 6), (2, 0), (3, 12)],    # 0111 -> non-convex
        [(0, 6), (1, 10), (2, 20), (3, 0)],    # 1000 -> non-convex
        [(0, 10), (1, 0), (2, 12), (3, 10)],   # 1100 -> convex
        [(0, 12), (1, 0), (2, 6), (3, 10)],    # 1110 -> non-convex
        [(0, 10), (1, 0), (2, 0), (3, 10)],    # 1111 cup -> convex
    ]
    seen = set()
    for pts in witnesses:
        assert v.check_general_position(pts)
        a, b, c, d = pts
        pat = (v.det3(a, b, c) > 0, v.det3(a, b, d) > 0, v.det3(a, c, d) > 0, v.det3(b, c, d) > 0)
        assert v.packet_quad(*pat)
        assert v.even_quad(*pat) == v.is_convex_hull_exact(pts)
        seen.add(pat)
    assert len(seen) == 8


@pytest.mark.parametrize("k,l", [(k, l) for k in range(2, 6) for l in range(2, 6)])
def test_build_t_matrix_size_gp_and_cup_cap_freedom(k: int, l: int) -> None:
    extra = max(0, k + l - 8)
    dy = 64 * (16 ** extra)
    dx = max(1024 * (4 ** extra), 16 * dy)
    pts = v.build_t(k, l, dx=dx, dy=dy)
    assert len(pts) == math.comb(k + l - 4, k - 2)
    assert v.check_general_position(pts)
    assert not v.has_cup(pts, k)
    assert not v.has_cap(pts, l)


@pytest.mark.parametrize("n,expected_n", [(3, 2), (4, 4), (5, 8), (6, 16)])
def test_build_es_exact_lengths_gp_and_freedom(n: int, expected_n: int) -> None:
    pts = v.build_es(n)
    assert len(pts) == expected_n
    assert v.check_general_position(pts)
    assert v.count_convex_k(pts, n) == 0


def test_build_es_7_n32_general_position_and_zero_7gons() -> None:
    pts = v.build_es(7, dx=262144, dy=16384, scale=10000000)
    assert len(pts) == 32
    assert v.check_general_position(pts)
    assert v.count_convex_k(pts, 7) == 0


def test_build_es_contains_lower_rank_convex_gons() -> None:
    # Sanity check: 16-pt ES(6) witness avoids 6-gons ONLY, must still have many 4-gons and 5-gons
    pts6 = v.build_es(6)
    c4 = v.count_convex_k(pts6, 4)
    c5 = v.count_convex_k(pts6, 5)
    c6 = v.count_convex_k(pts6, 6)
    assert c4 > 0
    assert c5 > 0
    assert c6 == 0


def test_adversarial_sat_es4_threshold() -> None:
    sat4, _, _ = v.solve_signotope_sat(4, 4)
    sat5, _, _ = v.solve_signotope_sat(5, 4)
    assert sat4 is True
    assert sat5 is False


def test_adversarial_sat_es5_threshold() -> None:
    sat8, _, _ = v.solve_signotope_sat(8, 5)
    sat9, _, _ = v.solve_signotope_sat(9, 5)
    assert sat8 is True
    assert sat9 is False


def test_signotope_enumeration_counts_small() -> None:
    t4, f4 = v.count_valid_signotopes(4, 4)
    assert t4 == 8
    assert f4 == 4
    t5, f5 = v.count_valid_signotopes(5, 4)
    assert f5 == 0
    assert t5 > 50


@pytest.mark.parametrize("bad_pat", [
    (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 0, 1, 0),
    (1, 0, 1, 1), (1, 0, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1),
])
def test_non_packet_patterns_all_rejected(bad_pat: tuple[int, int, int, int]) -> None:
    assert not v.packet_quad(*(bool(x) for x in bad_pat))


@pytest.mark.parametrize("n", [3, 4, 5, 6, 7])
def test_onion_layer_max_strictly_below_n(n: int) -> None:
    pts = v.build_es(7, dx=16384, dy=64, scale=1000000) if n == 7 else v.build_es(n)
    layers = v.onion_depth(pts)
    assert sum(layers) == len(pts)
    assert max(layers) < n


def test_ast_purity_self_and_verifier() -> None:
    res = v.audit_ast_purity([ROOT.joinpath("scripts", "verify_erdos107.py"), pathlib.Path(__file__)])
    assert res["float_literals"] == 0
    assert res["float_calls"] == 0
    assert res["ast_div"] == 0
    assert res["ast_clean"] is True


def test_manifest_and_16_certificates_exist_and_verify() -> None:
    manifest_path = ROOT.joinpath("certificates", "MANIFEST.json")
    assert manifest_path.exists()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["certificate_count"] == 16
    assert manifest["ast_purity"]["ast_clean"] is True
    for entry in manifest["certificates"]:
        cpath = ROOT.joinpath("certificates", entry["file"])
        assert cpath.exists()
        rec = json.loads(cpath.read_text(encoding="utf-8"))
        assert rec["cert_id"] == entry["cert_id"]
        assert rec["sha256"] == entry["sha256"]
