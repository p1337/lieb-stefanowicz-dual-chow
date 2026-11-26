#!/usr/bin/env python3
"""Recompile and kernel-check all 20 sources in lean/ inside the pinned project's lake env.

Usage: lake env python3 /absolute/path/to/replay.py
"""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


MODULES = (
    "MixedCertificate", "MixedRootCriterion", "DeletionBridge", "SelectionWitness",
    "MixedGeometry", "MixedStages", "GroundGeometry", "LabelTransport",
    "AmbientStages", "StageTransport", "MixedFlagBridge", "MixedRootCounts",
    "RootLocations", "RootMultiplicity", "DeletionChain",
    "ReviewMatroid", "ReviewInterlacing", "ReviewConclusion",
    "MidpointCollapse", "RankFourEqualLines",
)


def main():
    sources = Path(__file__).resolve().parent / "lean"
    environment = os.environ.copy()
    inherited = [
        str(Path(path).resolve()) for path in environment.get("LEAN_PATH", "").split(os.pathsep)
        if path
    ]
    subprocess.run(["lean", "--version"], env=environment, check=True)
    with tempfile.TemporaryDirectory(prefix="cfh-review-build-") as temporary:
        build_dir = Path(temporary)
        environment["LEAN_PATH"] = os.pathsep.join([str(build_dir), *inherited])
        for module in MODULES:
            source = sources / (module + ".lean")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            print(f"Compiling {module} (source sha256 {digest})", flush=True)
            subprocess.run(
                ["lean", "-j1", "-DwarningAsError=true", "-R", str(sources),
                 "-o", str(build_dir / (module + ".olean")), str(source)],
                env=environment, check=True,
            )
        for module in MODULES:
            subprocess.run(["leanchecker", "-v", module], env=environment, check=True)
    print("All 20 source compilations and all 20 kernel replays passed.", flush=True)


if __name__ == "__main__":
    main()
