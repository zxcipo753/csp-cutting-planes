"""Export the transitive theorem closure and replay it with both standalone checkers."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from leanbuild import here, build, lean, env, MODULES

TARGETS = ["CohProof.wnu_onehot_bit_refutations", "CohProof.directList_spec",
           "CohProof.Valid.unique", "CohProof.CP.sound", "CohProof.Checked.sound",
           "CohProof.onehot_models_iff_hom", "CohProof.TriangleReplay.replay"]

def sha(path):
    with path.open("rb") as stream:
        digest = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024*1024), b""):
            digest.update(chunk)
        return digest.hexdigest()

def main():
    environment = dict(env, PATH=str(lean.parent)+os.pathsep+env["PATH"])
    raw = build / "onehot-cp.ndjson"
    archive = here / "onehot-cp.ndjson.gz"
    with raw.open("wb") as out:
        subprocess.run([str(lean.parent/"leanexport"), "Semantics", "TriangleReplay", "--", *TARGETS],
                       cwd=here, env=environment, check=True, stdout=out)
    config = dict(export_file_path=str(raw), permitted_axioms=["propext","Classical.choice","Quot.sound"],
                  unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                  pp_to_stdout=True, print_success_message=True, num_threads=4)
    config_file = build/"nanoda.json"
    config_file.write_text(json.dumps(config))
    checks = {}
    for name, args in [("leanchecker", ["--from-export", str(raw)]),
                       ("nanoda_bin", [str(config_file)])]:
        r = subprocess.run([str(lean.parent/name), *args], env=environment, cwd=here,
                           capture_output=True, text=True)
        checks[name] = {"exit": r.returncode, "output": (r.stdout+r.stderr).strip()}
        print(name, r.returncode, checks[name]["output"], flush=True)
        r.check_returncode()
    with raw.open("rb") as src, archive.open("wb") as file, gzip.GzipFile(
            filename="", mode="wb", fileobj=file, compresslevel=6, mtime=0) as dst:
        shutil.copyfileobj(src, dst)
    record(raw, archive, checks)

def record(raw, archive, checks):
    receipt = dict(lean=subprocess.check_output([lean, "--version"], text=True).strip(),
                   targets=TARGETS, modules={m:sha(here/(m+".lean")) for m in MODULES},
                   checks=checks, export_bytes=raw.stat().st_size, export_sha256=sha(raw),
                   gzip_bytes=archive.stat().st_size, gzip_sha256=sha(archive))
    (here/"kernel-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")

if __name__ == "__main__":
    main()
