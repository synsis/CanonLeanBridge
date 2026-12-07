import argparse, gzip, hashlib, json, os, subprocess, tempfile, urllib.request
import numpy as np
from fractions import Fraction

WORK_DIR = os.path.dirname(os.path.abspath(__file__))
WITNESS_PATH = os.path.join(WORK_DIR, "c1a_n2097152.i64le")
WITNESS_SHA256 = "1c5163bb89776c5beeb9b1da259451a8c5fb826509865d353c128817ee535c97"
CLAIM_NUM = 12102254681613519270721088066408448
CLAIM_DEN = 8053862834085592906083711784163041
CLAIM_K = 73535

EXTERNAL_CONTROLS = [
    {
        "name": "Kir2026",
        "url": "https://raw.githubusercontent.com/willk30/optimization-certificates/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper/results/witness_262144_v3.json",
        "sha256": "3d395c6a3ce7616d2ff4360b3e78484663a8a0f28bdf7ec641b4875ab6908775",
        "format": "json_heights",
        "exp_num": 24440309691768679463247675392,
        "exp_den": 16264647129627086646956500225,
        "exp_k": 271058,
    },
    {
        "name": "VH2026c",
        "url": "https://raw.githubusercontent.com/mvanhorn/beat-alphaevolve/cef354d1d59d6bb0b7e818ec2726830d3134aca8/c1a_n2097152/c1a_n2097152.i64le.gz",
        "sha256": "ba82a66ebec304052d8bfbc653957f326fa765cd45d8e285bc95c3bb905051e6",
        "format": "i64le_gz",
        "exp_num": 39104493905150013064544528629760,
        "exp_den": 26023434342829914681000605772801,
        "exp_k": 3464135,
    },
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_ntt(path):
    exe = os.path.join(WORK_DIR, "verify_c1a")
    p = subprocess.run([exe, path], capture_output=True, text=True, env={**os.environ, "OMP_NUM_THREADS": "32"})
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
    script = os.path.join(WORK_DIR, "verify_c1a_gmp.py")
    p = subprocess.run(["python3", script, path], capture_output=True, text=True)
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


def check_positive(name, fn, exp_num, exp_den, exp_k):
    d1, e1 = run_ntt(fn)
    d2, e2 = run_gmp(fn)
    assert d1 is not None and d2 is not None, f"{name} failed: {e1} | {e2}"
    assert d1["N"] == d2["N"] and d1["S"] == d2["S"] and d1["M"] == d2["M"] and d1["max_k"] == d2["max_k"], f"{name} mismatch!"
    f = Fraction(2 * d1["N"] * d1["M"], d1["S"] * d1["S"])
    assert f.numerator == exp_num and f.denominator == exp_den and d1["max_k"] == exp_k, f"{name} fraction/lag mismatch!"
    print(f"[PASS POSITIVE] {name}: exact={f.numerator}/{f.denominator}, max_k={d1['max_k']}")


def main():
    parser = argparse.ArgumentParser(description="Run positive and negative controls for both C1a zero-float verifiers.")
    parser.add_argument("--fetch-external", action="store_true", help="Download pinned [Kir2026] and [VH2026c] witnesses, verify SHA-256s, and run external positive controls.")
    args = parser.parse_args()

    if not os.path.exists(WITNESS_PATH):
        raise FileNotFoundError(f"Missing {WITNESS_PATH}. Run `gunzip -k c1a_n2097152.i64le.gz` first.")
    got_sha = sha256_file(WITNESS_PATH)
    assert got_sha == WITNESS_SHA256, f"Witness SHA-256 mismatch: {got_sha} != {WITNESS_SHA256}"

    # 1. Self-contained positive controls (work out of the box with only c1a_n2097152.i64le)
    check_positive("Ours_c1a_n2097152", WITNESS_PATH, CLAIM_NUM, CLAIM_DEN, CLAIM_K)

    with tempfile.TemporaryDirectory() as td:
        # Built-in exact analytical positive control: uniform N=8 step function -> exact ratio 2, max_k = 7
        unif = os.path.join(td, "pc_uniform_n8.i64le")
        np.ones(8, dtype="<i8").tofile(unif)
        check_positive("Uniform_N8", unif, 2, 1, 7)

        # Optional external positive controls ([Kir2026], [VH2026c]) from pinned URLs with SHA-256 verification
        if args.fetch_external:
            for ctrl in EXTERNAL_CONTROLS:
                raw_path = os.path.join(td, ctrl["name"] + "_raw")
                urllib.request.urlretrieve(ctrl["url"], raw_path)
                h = sha256_file(raw_path)
                assert h == ctrl["sha256"], f"{ctrl['name']} SHA-256 mismatch: {h} != {ctrl['sha256']}"
                i64_path = os.path.join(td, ctrl["name"] + ".i64le")
                if ctrl["format"] == "i64le_gz":
                    with gzip.open(raw_path, "rb") as fin, open(i64_path, "wb") as fout:
                        fout.write(fin.read())
                elif ctrl["format"] == "json_heights":
                    data = json.load(open(raw_path))
                    heights = data["weights"] if isinstance(data, dict) and "weights" in data else data["heights"] if isinstance(data, dict) else data
                    np.array(heights, dtype="<i8").tofile(i64_path)
                check_positive(ctrl["name"], i64_path, ctrl["exp_num"], ctrl["exp_den"], ctrl["exp_k"])

        # 2. Negative controls (every control checked against BOTH NTT and GMP verifiers)
        # NC1: negative height
        nc1 = os.path.join(td, "nc1_neg.i64le")
        np.array([-1, 10, 20, 30], dtype="<i8").tofile(nc1)
        assert run_ntt(nc1)[0] is None, "NC1 NTT failed to reject negative height!"
        assert run_gmp(nc1)[0] is None, "NC1 GMP failed to reject negative height!"
        print("[PASS NC1] Negative height rejected by both verifiers")

        # NC2: malformed byte length (9 bytes, not a multiple of 8)
        nc2 = os.path.join(td, "nc2_badlen.i64le")
        with open(nc2, "wb") as f:
            f.write(b"\x01" * 9)
        assert run_ntt(nc2)[0] is None, "NC2 NTT failed to reject 9-byte file!"
        assert run_gmp(nc2)[0] is None, "NC2 GMP failed to reject 9-byte file!"
        print("[PASS NC2] Malformed 9-byte file rejected by both verifiers")

        # NC3: perturbed witness fails claimed bound
        nc3 = os.path.join(td, "nc3_pert.i64le")
        arr = np.fromfile(WITNESS_PATH, dtype="<i8").copy()
        arr[1000] += 10**11
        arr.tofile(nc3)
        d1, e1 = run_ntt(nc3)
        d2, e2 = run_gmp(nc3)
        assert d1 is not None and d2 is not None, f"NC3 unexpected failure: {e1} | {e2}"
        assert d1["S"] == d2["S"] and d1["M"] == d2["M"], "NC3 verifier mismatch!"
        f_pert = Fraction(2 * d1["N"] * d1["M"], d1["S"] * d1["S"])
        f_claim = Fraction(CLAIM_NUM, CLAIM_DEN)
        assert f_pert > f_claim, "NC3 perturbed witness did not exceed claimed bound!"
        print(f"[PASS NC3] Perturbed witness exceeds claimed bound by +{float(f_pert - f_claim):.3e} (both verifiers agree)")

    n_pos = 4 if args.fetch_external else 2
    print(f"ALL {n_pos} POSITIVE + 3 NEGATIVE CONTROLS PASSED (BOTH VERIFIERS)!")


if __name__ == "__main__":
    main()
