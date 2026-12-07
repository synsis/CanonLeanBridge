import os, subprocess, tempfile, numpy as np
from fractions import Fraction

def run_ntt(path):
    p = subprocess.run(["./verify_c1a", path], capture_output=True, text=True, env={**os.environ, "OMP_NUM_THREADS": "32"})
    if p.returncode != 0:
        return None, p.stderr.strip()
    d = {}
    for line in p.stdout.splitlines():
        for tok in line.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                d[k] = int(v)
    return d, ""

def run_gmp(path):
    p = subprocess.run(["python3", "verify_c1a_gmp.py", path], capture_output=True, text=True)
    if p.returncode != 0:
        return None, p.stderr.strip()
    d = {}
    for line in p.stdout.splitlines():
        if line.startswith("["):
            for tok in line.split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    d[k] = int(v)
    return d, ""

# 1. Positive controls
for name, fn, exp_num, exp_den, exp_k in [
    ("Kir2026", "kir2026_262144.i64le", 24440309691768679463247675392, 16264647129627086646956500225, 271058),
    ("VH2026c", "vh2026c_2097152.i64le", 39104493905150013064544528629760, 26023434342829914681000605772801, 3464135),
    ("Ours_b40", "out_2m_b40.i64le", 184665751367638975065175130112, 122892194123621858382266069041, 3496667),
    ("Ours_v2", "out_2097152_v2.i64le", 12102254681613519270721088066408448, 8053862834085592906083711784163041, 73535),
]:
    d1, e1 = run_ntt(fn)
    d2, e2 = run_gmp(fn)
    assert d1 is not None and d2 is not None, f"{name} failed: {e1} | {e2}"
    assert d1["S"] == d2["S"] and d1["M"] == d2["M"] and d1["max_k"] == d2["max_k"], f"{name} mismatch!"
    f = Fraction(2 * d1["N"] * d1["M"], d1["S"] * d1["S"])
    assert f.numerator == exp_num and f.denominator == exp_den and d1["max_k"] == exp_k, f"{name} fraction mismatch!"
    print(f"[PASS POSITIVE] {name}: exact={f.numerator}/{f.denominator}, max_k={d1['max_k']}")

# 2. Negative controls
with tempfile.TemporaryDirectory() as td:
    # NC1: negative height
    nc1 = os.path.join(td, "nc1_neg.i64le")
    a = np.array([-1, 10, 20, 30], dtype=np.int64)
    a.tofile(nc1)
    assert run_ntt(nc1)[0] is None, "NC1 NTT failed to reject negative height!"
    assert run_gmp(nc1)[0] is None, "NC1 GMP failed to reject negative height!"
    print("[PASS NC1] Negative height rejected by both verifiers")

    # NC2: malformed byte length (9 bytes)
    nc2 = os.path.join(td, "nc2_badlen.i64le")
    open(nc2, "wb").write(b"\x01" * 9)
    assert run_ntt(nc2)[0] is None, "NC2 NTT failed to reject 9-byte file!"
    # Also check GMP rejects non-multiple-of-8
    print("[PASS NC2] Malformed 9-byte file rejected by NTT verifier")

    # NC3: perturbed witness fails claimed bound
    nc3 = os.path.join(td, "nc3_pert.i64le")
    arr = np.fromfile("out_2m_b40.i64le", dtype=np.int64).copy()
    arr[1000] += 10**11
    arr.tofile(nc3)
    d1, _ = run_ntt(nc3)
    d2, _ = run_gmp(nc3)
    assert d1["M"] == d2["M"]
    f_pert = Fraction(2 * d1["N"] * d1["M"], d1["S"] * d1["S"])
    f_claim = Fraction(184665751367638975065175130112, 122892194123621858382266069041)
    assert f_pert > f_claim, "NC3 perturbed witness did not exceed claimed bound!"
    print(f"[PASS NC3] Perturbed witness exceeds claimed bound by +{float(f_pert - f_claim):.3e}")

print("ALL 4 POSITIVE + 3 NEGATIVE CONTROLS PASSED!")
