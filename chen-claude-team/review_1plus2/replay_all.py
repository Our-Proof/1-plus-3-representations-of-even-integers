"""Full replay of every finite-cell command listed in the snapshot's COVERAGE.md,
using the final code in the snapshot (lead review, 2026-11-27).

Usage: python -B replay_all.py WORKERS
Writes rerun/NNN.log per command and rerun/SUMMARY.tsv.
"""
import concurrent.futures as cf
import os
import re
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SNAP = os.path.join(HERE, "snapshot")
OUT = os.path.join(HERE, "rerun")
PY = sys.executable


def commands():
    text = open(os.path.join(SNAP, "COVERAGE.md"), encoding="utf-8").read()
    start = text.index("## Closed cells")
    block = text[start:]
    block = block[block.index("```powershell") + len("```powershell"):]
    block = block[:block.index("```")]
    cmds = [ln.strip() for ln in block.splitlines() if ln.strip().startswith("python -B spectral.py --cover")]
    return cmds


def run(idx, cmd):
    args = shlex.split(cmd)
    assert args[:3] == ["python", "-B", "spectral.py"]
    m = re.search(r"--cover (\S+) (\S+)", cmd)
    a, b = m.group(1), m.group(2)
    t0 = time.time()
    p = subprocess.run([PY, "-B", "spectral.py"] + args[3:], cwd=SNAP,
                       capture_output=True, text=True)
    dt = time.time() - t0
    log = os.path.join(OUT, f"{idx:03d}.log")
    with open(log, "w", encoding="utf-8") as f:
        f.write("> " + cmd + "\n" + p.stdout + p.stderr + f"\nexit {p.returncode}\n")
    passline = [ln for ln in p.stdout.splitlines() if ln.startswith("PASS")]
    mm = re.search(r"Minimum margin (\S+)\.", passline[-1]) if passline else None
    return idx, a, b, p.returncode, (mm.group(1) if mm else "NA"), round(dt, 1)


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    os.makedirs(OUT, exist_ok=True)
    cmds = commands()
    print(f"{len(cmds)} commands, {workers} workers", flush=True)
    rows = []
    with cf.ThreadPoolExecutor(workers) as ex:
        futs = [ex.submit(run, i, c) for i, c in enumerate(cmds)]
        for fu in cf.as_completed(futs):
            r = fu.result()
            rows.append(r)
            print("\t".join(map(str, r)), flush=True)
    rows.sort()
    with open(os.path.join(OUT, "SUMMARY.tsv"), "w", encoding="utf-8") as f:
        f.write("idx\ta\tb\trc\tmin_margin\tsec\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")
    bad = [r for r in rows if r[3] != 0 or r[4] == "NA"]
    print(f"DONE {len(rows)} commands, failures {len(bad)}", flush=True)


if __name__ == "__main__":
    main()
