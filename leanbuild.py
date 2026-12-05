"""Build only the local modules, against the read-only cached Question 13 objects."""
import os
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
tree = Path(os.environ.get("Q13_TREE", here.parent / "coset-csp-all-groups-2026-12-03"))
lake = tree / "follow-up/question13-formal/.lake"
build = here / ".build"
build.mkdir(exist_ok=True)
roots = [build, lake / "build/lib/lean", tree / "formal/.lake/build/lib/lean",
         tree / "sources/upstream-v2.00/lean/.lake/build/lib/lean",
         Path(os.environ.get("MATHLIB_ROOT", Path.home() / ".cache/lean-research/4.35.0/mathlib4")) / ".lake/build/lib/lean"]
roots += [p / ".lake/build/lib/lean" for p in sorted((lake/"packages").iterdir())]
lean = Path(os.environ.get("LEAN_EXE", Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in roots if p.is_dir()))
MODULES = ["PinCut", "LatticeBound", "LatticeCert", "CuttingPlanes", "ParallelCut",
           "LocalCNF", "Marginals", "CoverMatrix", "Refutation", "Trace",
           "CoefficientBits", "EndToEnd", "Semantics", "TriangleReplay"]

if __name__ == "__main__":
    for name in (sys.argv[1:] or MODULES):
        mod = Path(name).stem
        result = subprocess.run([str(lean), "-o", str(build/(mod+".olean")), mod+".lean"],
                                cwd=here, env=env)
        if result.returncode:
            sys.exit(result.returncode)

