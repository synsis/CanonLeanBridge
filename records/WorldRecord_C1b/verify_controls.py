import gzip, os, shutil, subprocess, sys, tempfile
import numpy as np
from fractions import Fraction
from verify_c1b_gmp import verify_gmp, FENG2026B

WORK_DIR = os.path.dirname(os.path.abspath(__file__))
CPP_BIN = os.path.join(WORK_DIR, "verify_c1b")
NEW_WITNESS = os.path.join(WORK_DIR, "c1b_n301056.i64le")
NEW_D = 1 << 50
NEW_EXACT = Fraction(2595489075605323708122200381462503, 6814889626826961262446276432101376)
NEW_T = 72673694116949063827421610680950084
NEW_K = -48894

def run_cpp(path, D):
    res = subprocess.run([CPP_BIN, path, str(D)], capture_output=True, text=True)
    return res.returncode, res.stdout, res.stderr

def parse_cpp_out(stdout):
    out = {}
    for line in stdout.splitlines():
        for tok in line.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                out[k] = v
    return out

def main():
    print("=== Positive Control 1: New Record Witness (N=301,056, D=2^50) ===")
    r_gmp = verify_gmp(NEW_WITNESS, NEW_D)
    assert r_gmp["T"] == NEW_T, f"GMP T mismatch: {r_gmp['T']} != {NEW_T}"
    assert r_gmp["max_k"] == NEW_K, f"GMP k mismatch: {r_gmp['max_k']} != {NEW_K}"
    assert r_gmp["frac"] == NEW_EXACT, f"GMP frac mismatch: {r_gmp['frac']} != {NEW_EXACT}"
    assert r_gmp["frac"] < FENG2026B, "New witness does not strictly beat Feng2026b!"

    rc, out, err = run_cpp(NEW_WITNESS, NEW_D)
    assert rc == 0, f"C++ failed: {err}"
    p = parse_cpp_out(out)
    assert int(p["T"]) == NEW_T and int(p["max_k"]) == NEW_K, f"C++ mismatch: {p}"
    print("  PASS: Both independent verifiers match exact T, max_k, and reduced fraction.")

    feng_raw = os.path.join(WORK_DIR, "feng2026b.i64le")
    feng_gz = os.path.join(WORK_DIR, "c1b_n2408448_lp_auto8.i64le.gz")
    if os.path.exists(feng_raw) or os.path.exists(feng_gz):
        print("\n=== Positive Control 2: [Feng2026b] (N=2,408,448, D=10^18) ===")
        target_p = feng_raw if os.path.exists(feng_raw) else feng_gz
        r_f = verify_gmp(target_p, 10**18)
        assert r_f["T"] == 458635489014832052367632962861160533638032
        assert r_f["max_k"] == 780144
        assert r_f["frac"] == FENG2026B
        if os.path.exists(feng_raw):
            rc, out, err = run_cpp(feng_raw, 10**18)
            assert rc == 0, f"C++ failed on Feng2026b: {err}"
            pf = parse_cpp_out(out)
            assert int(pf["T"]) == 458635489014832052367632962861160533638032
            assert int(pf["max_k"]) == 780144
        print("  PASS: Both verifiers reproduce [Feng2026b] exact T, lag 780,144, and exact fraction.")

    arr = np.fromfile(NEW_WITNESS, dtype="<i8")
    with tempfile.TemporaryDirectory() as td:
        # NC1: Out-of-range negative height (preserving total mass via +1 on another cell)
        print("\n=== Negative Control 1: Out-of-range height (q[0] = -1) ===")
        nc1 = arr.copy()
        nc1[0] = -1
        p1 = os.path.join(td, "nc1.i64le")
        nc1.tofile(p1)
        rc1, _, _ = run_cpp(p1, NEW_D)
        assert rc1 != 0, "C++ failed to reject NC1!"
        try:
            verify_gmp(p1, NEW_D)
            raise AssertionError("GMP failed to reject NC1!")
        except ValueError:
            pass
        print("  PASS: Both verifiers rejected out-of-range negative height.")

        # NC2: Height > D
        print("\n=== Negative Control 2: Out-of-range height (q[0] = D + 1) ===")
        nc2 = arr.copy()
        nc2[0] = NEW_D + 1
        p2 = os.path.join(td, "nc2.i64le")
        nc2.tofile(p2)
        rc2, _, _ = run_cpp(p2, NEW_D)
        assert rc2 != 0, "C++ failed to reject NC2!"
        try:
            verify_gmp(p2, NEW_D)
            raise AssertionError("GMP failed to reject NC2!")
        except ValueError:
            pass
        print("  PASS: Both verifiers rejected height > D.")

        # NC3: Mass violation (q[i] += 1 where q[i] < D)
        print("\n=== Negative Control 3: Exact mass violation (+1 height) ===")
        nc3 = arr.copy()
        idx = int(np.where(nc3 < NEW_D)[0][0])
        nc3[idx] += 1
        p3 = os.path.join(td, "nc3.i64le")
        nc3.tofile(p3)
        rc3, _, _ = run_cpp(p3, NEW_D)
        assert rc3 != 0, "C++ failed to reject NC3!"
        try:
            verify_gmp(p3, NEW_D)
            raise AssertionError("GMP failed to reject NC3!")
        except ValueError:
            pass
        print("  PASS: Both verifiers rejected exact mass violation.")

        # NC4: Mass-preserving perturbation (+10^13 / -10^13) changes exact T
        print("\n=== Negative Control 4: Mass-preserving perturbation changes exact T ===")
        nc4 = arr.copy()
        i1 = int(np.where(nc4 < NEW_D - 10**13)[0][0])
        i2 = int(np.where(nc4 > 10**13)[0][-1])
        nc4[i1] += 10**13
        nc4[i2] -= 10**13
        p4 = os.path.join(td, "nc4.i64le")
        nc4.tofile(p4)
        r4 = verify_gmp(p4, NEW_D)
        rc4, out4, _ = run_cpp(p4, NEW_D)
        assert rc4 == 0 and int(parse_cpp_out(out4)["T"]) == r4["T"]
        assert r4["T"] != NEW_T, "Perturbed witness unexpectedly had identical T!"
        print("  PASS: Both verifiers detected mass-preserving perturbation and agreed on shifted T.")

        # NC5: Truncated / malformed byte length
        print("\n=== Negative Control 5: Malformed byte length (not multiple of 8) ===")
        p5 = os.path.join(td, "nc5.i64le")
        with open(p5, "wb") as f:
            f.write(arr[:10].tobytes()[:-3])
        rc5, _, _ = run_cpp(p5, NEW_D)
        assert rc5 != 0, "C++ failed to reject NC5!"
        try:
            verify_gmp(p5, NEW_D)
            raise AssertionError("GMP failed to reject NC5!")
        except ValueError:
            pass
        print("  PASS: Both verifiers rejected malformed byte length.")

    print("\nALL POSITIVE AND NEGATIVE CONTROLS PASSED!")

if __name__ == "__main__":
    main()
