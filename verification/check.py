"""Check source inventory, content contracts, dependencies and comparator interfaces."""

from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def load(name):
    return json.loads((ROOT/name).read_text())

def files():
    return {str(p.relative_to(ROOT)): p for p in ROOT.rglob("*")
            if p.is_file() and not any(s in {".lake", ".git", "__pycache__"} for s in p.relative_to(ROOT).parts)}

def module_name(name):
    for prefix in ("comparators/", "vendor/PhaseCorrelations/", "vendor/matrixBougerol/",
                   "vendor/laguerrePilot/", "vendor/cauchyMoments/", ""):
        if name.startswith(prefix):
            return name.removeprefix(prefix).removesuffix(".lean").replace("/", ".")
    raise ValueError(name)

def validate():
    if not __debug__:
        raise SystemExit("Run Python without optimization.")
    self_test()
    actual = files()
    expected = {}
    for line in (ROOT/"verification/files.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        assert re.fullmatch("[0-9a-f]{64}", digest), name
        p = ROOT/name
        assert p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink(), name
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    assert set(actual) == set(expected) | {"verification/files.sha256"}, sorted(set(actual) ^ (set(expected)|{"verification/files.sha256"}))
    assert not (ROOT/".github").exists()
    contracts = load("verification/lean-sources.json")
    assert set(contracts) == {name for name in actual if name.endswith(".lean")}
    modules = {}
    holes = []
    prohibited = re.compile(r"/workspace/|/home/|github\.com/theoassiotis/lean-|\b(?:approved|approval|checkpoint|session|codex|GPT|TODO|FIXME)\b", re.I)
    imports = re.compile(r"^(?:(?:public|private|meta) )*import (\S+)", re.M)
    for name, contract in contracts.items():
        s = actual[name].read_text()
        assert token_hash(s) == contract["executable_token_sha256"], name
        module = module_name(name)
        assert module not in modules, module
        modules[module] = (name, s)
        for kind, word in spans(s):
            if kind == "identifier" and word in {"sorry", "admit", "axiom"}:
                holes.append((name, word))
            if kind == "comment":
                assert not prohibited.search(word), name
    wanted_holes = {f"comparators/Comparator/{suite}/Challenge.lean": n
                    for suite,n in [("Main",4),("Fourier",2),("Phase",1),("Continuation",2)]}
    assert len(holes) == 9 and all(word=="sorry" for _,word in holes)
    assert {name: sum(n==name for n,_ in holes) for name in wanted_holes} == wanted_holes
    for name,s in modules.values():
        for imported in imports.findall(s):
            assert imported in modules or imported.split(".")[0] in {
                "Mathlib","Lean","Init","Std","Lake","Batteries","Aesop","Qq","Plausible","ProofWidgets","ImportGraph","LeanSearchClient","Cli"
            }, (name,imported)
    public = {p["name"]:p["rev"] for p in load("lake-manifest.json")["packages"] if p["type"]=="git"}
    for p in load("lake-manifest.json")["packages"]:
        if p["type"]=="git":
            assert re.fullmatch("[0-9a-f]{40}",p["rev"])
            assert p["url"].split("/")[3] in {"leanprover","leanprover-community"}
        else:
            assert p["type"]=="path" and (ROOT/p["dir"]).is_dir()
    for name in ("matrixBougerol","laguerrePilot","cauchyMoments"):
        m=load(f"vendor/{name}/lake-manifest.json")
        assert {p["name"]:p["rev"] for p in m["packages"] if p["type"]=="git"}==public
    for config in ROOT.rglob("lakefile.toml"):
        if any(part in {".lake", ".git", "__pycache__"} for part in config.relative_to(ROOT).parts):
            continue
        parsed=tomllib.loads(config.read_text())
        for dep in parsed.get("require",[]):
            if "path" in dep:
                target=(config.parent/dep["path"]).resolve()
                assert target.is_relative_to(ROOT) and (target/"lakefile.toml").is_file()
            else:
                assert dep["name"] in public and dep["rev"]==public[dep["name"]]
    ledger=load("verification/statements.json")["statements"]
    assert len(ledger)==9
    target_names=set()
    actual_signatures={}
    for suite in ("Main","Fourier","Phase","Continuation"):
        base=f"comparators/Comparator/{suite}"
        cfg=load(base+"/comparator.json")
        assert set(cfg["permitted_axioms"])==AXIOMS and not cfg.get("definition_names")
        assert cfg["challenge_module"]==f"Comparator.{suite}.Challenge"
        assert cfg["solution_module"]==f"Comparator.{suite}.Solution"
        ch=(ROOT/base/"Challenge.lean").read_text()
        sol=(ROOT/base/"Solution.lean").read_text()
        heads=lambda s:re.findall(r"(?m)^(theorem\s+[\s\S]*?) :=\n",s)
        assert [token_hash(x) for x in heads(ch)]==[token_hash(x) for x in heads(sol)]
        names=["BKTComparator."+h.split()[1] for h in heads(ch)]
        assert names==cfg["theorem_names"]
        target_names.update(names)
        actual_signatures.update(zip(names, heads(ch)))
    assert target_names=={s["declaration"] for s in ledger}
    for st in ledger:
        assert token_hash(st["signature"])==st["signature_token_sha256"]
        assert token_hash(actual_signatures[st["declaration"]])==st["signature_token_sha256"]
    for item in load("verification/evidence/index.json")["logs"]:
        p=ROOT/"verification/evidence"/item["file"]
        assert hashlib.sha256(p.read_bytes()).hexdigest()==item["excerpt_sha256"], p
        assert item["exit_status"]==(1 if item["file"]=="Main-independent.log" else 0)
    print(f"Inventory and hashes verified for {len(actual)} files.")
    print(f"Executable token contracts verified for {len(contracts)} Lean files.")
    print("Local import closure, TOML dependency paths and exact public pins checked.")
    print("Nine comparator signatures, isolated challenge holes, and evidence hashes checked.")

def axiom_log(path):
    text=Path(path).read_text()
    found={}
    for name,raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text,re.S):
        found[name]={x.strip() for x in raw.split(",") if x.strip()}
        assert found[name] <= AXIOMS, (name,found[name])
    required={s["declaration"] for s in load("verification/statements.json")["statements"]}
    required.update({"SineBetaBKT.MoMReuse.theorem11_checked","SineBetaBKT.MoMReuse.mainStatements_checked"})
    assert required <= set(found), sorted(required-set(found))
    print("All eleven required axiom reports use only the permitted axioms.")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--axiom-log")
    args=parser.parse_args()
    validate()
    if args.axiom_log:
        axiom_log(args.axiom_log)
