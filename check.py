#!/usr/bin/env python3
"""check.py — comparator harness for the unsplittable-flow verification.

Five checks, one summary line each, exit non-zero on any failure:

  1. build   `lake build` succeeds; no `sorry` outside the sealed Statement.lean.
  2. axioms  `#print axioms` on the eleven named results matches the allowlist:
             propext, Classical.choice, Quot.sound everywhere, plus PolyTime on
             the two polynomial-time refutations only.  sorryAx and
             IsAcyclicMultidigraph are fatal.
  3. bridge  the six refutations elaborate against the SEALED propositions
             (`example : ¬ GoemansConjecture_X := not_goemans_X`), so the
             theorems prove the sealed statements rather than local lookalikes.
             The C6 refutation likewise elaborates against the TRANSCRIBED
             `DGG.DGGCostConjectureFull` — the statement fixed by check 5, not a
             sealed one.
  4. seal    sha256(UnsplittableFlow/Statement.lean) equals the sealed
             pre-registration hash.
  5. transcription  sha256 of the block between the BEGIN/END TRANSCRIPTION
             markers in UnsplittableFlow/Hickey.lean equals the hash recorded at
             transcription time from jyh/dinitz-verify Challenge.lean @ 3657ed5.
             This attests the transcription is unmodified — NOT a seal: the
             statement predates neither the counterexample nor the proof; its
             evidential value is independent authorship (see Hickey.lean).

`--brute` additionally runs a dependency-free Python enumeration of the same
claims (copied from cupel-candidates dgg-2026-001/50-formal/test-vectors/
run_vectors.py) against dgg_counterexample_instance.json, for comparison with
the kernel results.

Checks 2 and 3 share one `lake env lean` invocation: the scratch file elaborates
the bridge examples first, then prints the axioms, and errors are attributed to
the two checks by line number.  This keeps the (expensive) Mathlib import to a
single run.
"""

import hashlib
import itertools
import json
import re
import subprocess
import sys
import tempfile
from fractions import Fraction  # noqa: F401  (kept for parity with run_vectors.py)
from pathlib import Path

REPO = Path(__file__).resolve().parent
STATEMENT = REPO / "UnsplittableFlow" / "Statement.lean"
INSTANCE = REPO / "dgg_counterexample_instance.json"

SEALED_SHA256 = "6f768fe4d48deb57455eb59846bab24f794b0477d72c09de40effb52b10ba60b"

# C6: sha256 of the block between the TRANSCRIPTION markers in Hickey.lean, recorded
# when it was transcribed from jyh/dinitz-verify Challenge.lean @ 3657ed5 (an
# immutability pin for the independently authored statement; not a seal).
TRANSCRIPTION = REPO / "UnsplittableFlow" / "Hickey.lean"
TRANSCRIPTION_SHA256 = "bef43e7edb34ef5736b9fc433c0c89ff615a3200900a168a5064925481e71a78"
TRANSCRIPTION_BEGIN = "-- ===== BEGIN TRANSCRIPTION"
TRANSCRIPTION_END = "-- ===== END TRANSCRIPTION"

BASE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
POLYTIME_NAMES = {"not_goemans_TVZ", "not_goemans_STVZ"}
AUDITED = [
    "not_goemans_TVZ",
    "not_goemans_STVZ",
    "not_goemans_MSS_cost",
    "not_goemans_MSS_convexComb",
    "not_goemans_ALM_footnote",
    "not_goemans_ALM_convexComb",
    "not_goemansCore_rat",
    "not_goemansCore_real",
    "no_good_routes",
    "no_good_walks",
    "not_DGGCostConjectureFull_rat",
]

BRIDGE = [
    ("GoemansConjecture_TVZ", "not_goemans_TVZ"),
    ("GoemansConjecture_STVZ", "not_goemans_STVZ"),
    ("GoemansConjecture_MSS_cost", "not_goemans_MSS_cost"),
    ("GoemansConjecture_MSS_convexComb", "not_goemans_MSS_convexComb"),
    ("GoemansConjecture_ALM_footnote", "not_goemans_ALM_footnote"),
    ("GoemansConjecture_ALM_convexComb", "not_goemans_ALM_convexComb"),
    # C6: elaborates against the transcribed statement (pinned by check 5), not a
    # sealed one.
    ("DGG.DGGCostConjectureFull ℚ", "not_DGGCostConjectureFull_rat"),
]


def report(name, ok, detail):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    return ok


# ---- check 1: build ---------------------------------------------------------

SORRY_RE = re.compile(r"warning: ([^:]+):\d+:\d+: declaration uses [`']sorry'?`?")


def check_build():
    proc = subprocess.run(["lake", "build"], cwd=REPO, capture_output=True, text=True)
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        return False, f"lake build exited {proc.returncode}"
    errors = [l for l in out.splitlines() if "error:" in l]
    if errors:
        return False, f"lake build reported errors: {errors[0]}"
    stray = [
        m.group(1)
        for m in map(SORRY_RE.match, (l.strip() for l in out.splitlines()))
        if m and Path(m.group(1)).name != "Statement.lean"
    ]
    if stray:
        return False, f"`sorry` outside the sealed file: {sorted(set(stray))}"
    n_sealed = sum(
        1
        for l in out.splitlines()
        if SORRY_RE.match(l.strip()) and "Statement.lean" in l
    )
    return True, (
        f"lake build succeeded; `sorry` only in the sealed Statement.lean "
        f"({n_sealed} placeholder targets)"
    )


# ---- checks 2 + 3: axiom audit and statement-identity bridge ----------------

AXIOMS_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"'([^']+)' does not depend on any axioms")


def scratch_source():
    lines = ["import UnsplittableFlow", ""]
    for prop, thm in BRIDGE:
        lines.append(f"example : ¬ {prop} := {thm}")
    bridge_last = len(lines)  # 1-indexed line number of the last bridge example
    lines.append("")
    for name in AUDITED:
        lines.append(f"#print axioms {name}")
    return "\n".join(lines) + "\n", bridge_last


def parse_axioms(out):
    """Map each audited name to its axiom set, from `lake env lean` output."""
    found = {}
    for line in out.splitlines():
        m = AXIOMS_RE.search(line)
        if m:
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[m.group(1)] = axs
            continue
        m = NO_AXIOMS_RE.search(line)
        if m:
            found[m.group(1)] = set()
    return found


def audit_axioms(found):
    """Return (ok, detail) for the allowlist check over parsed axiom sets."""
    problems = []
    for name in AUDITED:
        if name not in found:
            problems.append(f"{name}: no axiom report")
            continue
        allowed = BASE_AXIOMS | ({"PolyTime"} if name in POLYTIME_NAMES else set())
        extra = found[name] - allowed
        if extra:
            problems.append(f"{name}: disallowed {sorted(extra)}")
    if problems:
        return False, "; ".join(problems)
    n_poly = sum(1 for n in POLYTIME_NAMES if "PolyTime" in found[n])
    return True, (
        f"{len(AUDITED)} results use exactly propext, Classical.choice, "
        f"Quot.sound; PolyTime on the {n_poly} poly-time refutations only"
    )


def check_axioms_and_bridge():
    src, bridge_last = scratch_source()
    with tempfile.NamedTemporaryFile(
        "w", suffix=".lean", prefix="check_scratch_", delete=False
    ) as f:
        f.write(src)
        scratch = Path(f.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(scratch)],
            cwd=REPO,
            capture_output=True,
            text=True,
        )
        out = proc.stdout + proc.stderr
        err_lines = [
            int(m.group(1))
            for m in re.finditer(
                re.escape(scratch.name) + r":(\d+):\d+: error", out
            )
        ]
        bridge_errs = [n for n in err_lines if n <= bridge_last]
        other_errs = [n for n in err_lines if n > bridge_last]
        if proc.returncode != 0 and not err_lines:
            msg = f"lake env lean exited {proc.returncode} with no located error"
            return (False, msg), (False, msg)
        if bridge_errs:
            bridge_res = (False, f"elaboration errors at lines {bridge_errs}")
        else:
            bridge_res = (
                True,
                "the six refutations elaborate against the sealed propositions, "
                "and C6 against the transcribed Hickey statement",
            )
        if other_errs:
            axioms_res = (False, f"errors at lines {other_errs}")
        else:
            axioms_res = audit_axioms(parse_axioms(out))
        return axioms_res, bridge_res
    finally:
        scratch.unlink(missing_ok=True)


# ---- check 4: seal ----------------------------------------------------------

def check_seal(path=STATEMENT, expected=SEALED_SHA256):
    got = hashlib.sha256(path.read_bytes()).hexdigest()
    if got != expected:
        return False, (
            f"SEAL BROKEN: sha256({path.name}) = {got}, sealed hash is "
            f"{expected} — the statement file has been modified"
        )
    return True, (
        f"sha256({path.name}) matches the sealed pre-registration hash "
        f"{expected[:12]}… — the statement was fixed and hashed before any "
        f"proof existed"
    )


# ---- check 5: transcription -------------------------------------------------

def check_transcription(path=TRANSCRIPTION, expected=TRANSCRIPTION_SHA256):
    try:
        lines = path.read_text().splitlines()
    except FileNotFoundError:
        return False, f"{path.name} not found"
    begins = [i for i, l in enumerate(lines) if l.startswith(TRANSCRIPTION_BEGIN)]
    ends = [i for i, l in enumerate(lines) if l.startswith(TRANSCRIPTION_END)]
    if len(begins) != 1 or len(ends) != 1 or not begins[0] < ends[0]:
        return False, (
            f"expected exactly one BEGIN and one END transcription marker in "
            f"{path.name}, in order; found {len(begins)} and {len(ends)}"
        )
    block = "\n".join(lines[begins[0] + 1 : ends[0]]) + "\n"
    got = hashlib.sha256(block.encode()).hexdigest()
    if got != expected:
        return False, (
            f"TRANSCRIPTION MODIFIED: sha256(block) = {got}, recorded hash is "
            f"{expected} — the statement under refutation is no longer the one "
            f"transcribed from jyh/dinitz-verify"
        )
    return True, (
        f"sha256 of the transcribed block matches the recorded hash "
        f"{expected[:12]}… — byte-identical to jyh/dinitz-verify Challenge.lean "
        f"@ 3657ed5 (immutability pin, not a seal: see Hickey.lean header)"
    )


# ---- --brute: independent enumeration (copied from run_vectors.py) ----------

def brute(inst_path=INSTANCE):
    """TV0, TV1, TV3, TV4 plus the C5 controls. Integer arithmetic only.

    Body copied from cupel-candidates dgg-2026-001/50-formal/test-vectors/
    run_vectors.py (sealed at gate 5); the C5 control block at the end is new.
    Returns True iff every brute-force claim matches the kernel-checked one.
    """
    INST = json.load(open(inst_path))

    src = INST["source"]
    dem = INST["terminals"]
    arcs = [(a["tail"], a["head"], a["x"], a["cost"]) for a in INST["arcs"]]
    nodes = sorted({a[0] for a in arcs} | {a[1] for a in arcs})
    X = {(t, h): x for t, h, x, c in arcs}
    C = {(t, h): c for t, h, x, c in arcs}
    dmax = max(dem.values())

    print("nodes:", nodes, "| dmax:", dmax)

    # sanity: conservation and cost of the fractional flow
    tot = sum(dem.values())
    for v in nodes:
        out = sum(x for t, h, x, c in arcs if t == v)
        inn = sum(x for t, h, x, c in arcs if h == v)
        want = tot if v == src else (-dem[v] if v in dem else 0)
        assert out - inn == want, f"conservation fails at {v}: {out - inn} != {want}"
    cost_x = sum(x * c for t, h, x, c in arcs)
    print(f"conservation OK; cost(x) = {cost_x}")

    # TV0: series-parallel exclusion
    sinks = [v for v in nodes if not any(t == v for t, h, x, c in arcs)]
    print(f"\nTV0  sinks (out-degree 0): {sinks}  -> {len(sinks)} of them")
    print("     MSW Def: two-terminal, designated end v0; by induction every node")
    print("     but v0 has an outgoing arc, so an SP digraph has exactly ONE sink.")
    tv0 = "match (not series-parallel)" if len(sinks) > 1 else "MISMATCH - investigate"
    print(f"     verdict: {tv0}")

    # TV1: divisibility chain
    vals = sorted(set(dem.values()))
    chain = all(
        vals[j] % vals[i] == 0
        for i in range(len(vals))
        for j in range(i, len(vals))
    )
    print(f"\nTV1  demand values {vals}; divisibility chain? {chain}")
    print(
        f"     verdict: "
        f"{'MISMATCH - inside Skutella 2002' if chain else 'match (outside proven case)'}"
    )

    # enumerate simple paths FROM THE GRAPH
    def simple_paths(a, b):
        out = []

        def go(v, seen, path):
            if v == b:
                out.append(tuple(path))
                return
            for t, h, x, c in arcs:
                if t == v and h not in seen:
                    go(h, seen | {h}, path + [(t, h)])

        go(a, {a}, [])
        return out

    paths = {t: simple_paths(src, t) for t in dem}
    for t in sorted(paths):
        print(f"\n  s->{t}: {len(paths[t])} simple paths")
        for p in paths[t]:
            print(
                f"     cost {sum(C[e] for e in p):>2}  "
                f"{'  '.join(f'{a}->{b}' for a, b in p)}"
            )

    # all routings
    terms = sorted(dem)
    rows = []
    for combo in itertools.product(*(paths[t] for t in terms)):
        load = {}
        for t, p in zip(terms, combo):
            for e in p:
                load[e] = load.get(e, 0) + dem[t]
        viol = max(load.get(e, 0) - X[e] for e in X)
        cost = sum(dem[t] * sum(C[e] for e in p) for t, p in zip(terms, combo))
        rows.append((combo, load, viol, cost))

    print(f"\nTV3/TV4  {len(rows)} routings\n")
    print(f"  {'viol':>5} {'cost':>5}  status")
    for combo, load, viol, cost in rows:
        print(f"  {viol:>5} {cost:>5}  {'GOOD' if viol <= dmax else 'bad'}")

    good = [(c, l, v, k) for c, l, v, k in rows if v <= dmax]
    print(f"\nTV3  routings satisfying UpperBound (viol <= {dmax}): {len(good)}")
    print(f"     verdict: {'match' if good else 'MISMATCH - contradicts DGG Thm 3.1'}")

    strict = [(c, l, v, k) for c, l, v, k in rows if v < dmax]
    print(f"     strict (viol < {dmax}, DGG Thm 3.1 as stated): {len(strict)}")

    boundary = [(c, l, v, k) for c, l, v, k in rows if v == dmax]
    print(f"\nTV4  routings at violation exactly {dmax}: {len(boundary)}")
    print(
        f"     verdict: "
        f"{'match (empty; strict/non-strict moot)' if not boundary else 'MISMATCH - readings diverge'}"
    )

    ok = True
    if good:
        mn = min(k for c, l, v, k in good)
        print(f"\nRESULT  min cost over congestion-good routings = {mn}; cost(x) = {cost_x}")
        print(f"        separation {'HOLDS' if mn > cost_x else 'FAILS'} ({mn} > {cost_x})")
        ok &= mn > cost_x
    else:
        ok = False

    # C5 controls, brute-forced over the same routings (new; not in run_vectors.py)
    print("\nC5 controls (same 8 routings, integer arithmetic):")

    def c5(name, cond, detail):
        nonlocal ok
        ok &= cond
        print(f"  [{'PASS' if cond else 'FAIL'}] {name}: {detail}")

    min_all = min(k for c, l, v, k in rows)
    c5(
        "exists_capacity_good",
        len(good) > 0,
        f"{len(good)} routings meet the congestion bound (viol <= {dmax})",
    )
    c5(
        "cost_clause_alone_satisfiable",
        min_all <= cost_x,
        f"cheapest routing overall costs {min_all} <= {cost_x}",
    )
    mn_good = min(k for c, l, v, k in good) if good else None
    c5(
        "min_cost_capacity_good",
        mn_good == 60,
        f"min cost over congestion-good routings = {mn_good} (expect 60)",
    )
    n_sixty = sum(1 for c, l, v, k in good if k == 60)
    c5(
        "cost_sixty_attained",
        n_sixty > 0,
        f"{n_sixty} congestion-good routings cost exactly 60",
    )
    two_sided = [
        (v, k)
        for c, l, v, k in rows
        if k <= cost_x and all(-30 <= l.get(e, 0) - X[e] <= 30 for e in X)
    ]
    c5(
        "two_dmax_holds_here",
        len(two_sided) > 0,
        f"{len(two_sided)} routings within x±30 everywhere at cost <= {cost_x} "
        f"(deviations {sorted(set(v for v, k in two_sided))})",
    )
    return ok


# ---- main -------------------------------------------------------------------

def main(argv):
    run_brute = "--brute" in argv

    failures = 0

    ok, detail = check_build()
    failures += not report("build", ok, detail)

    if ok:
        axioms_res, bridge_res = check_axioms_and_bridge()
    else:
        skip = "skipped: build failed, oleans would be stale"
        axioms_res = bridge_res = (False, skip)
    failures += not report("axioms", *axioms_res)
    failures += not report("bridge", *bridge_res)

    ok, detail = check_seal()
    failures += not report("seal", ok, detail)

    ok, detail = check_transcription()
    failures += not report("transcription", ok, detail)

    if run_brute:
        print("\n--- brute-force enumeration (independent of Lean) ---")
        ok = brute()
        print()
        failures += not report(
            "brute",
            ok,
            "dependency-free enumeration agrees with the kernel-checked claims"
            if ok
            else "enumeration DISAGREES with the kernel-checked claims",
        )

    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
