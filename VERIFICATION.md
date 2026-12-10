# Verification

The lightweight source checker requires Python 3.11 or later.

```sh
python3 verification/check.py
```

It checks the file inventory and hashes, executable Lean token contracts, local companion import closure, exact public dependency pins, comparator signatures, placement of challenge placeholders and retained evidence hashes.

To compile the mathematical library, the integrated theorem, all solution modules and the exact-type consumer with its axiom reports, run

```sh
bash scripts/verify.sh
```

The consumer is `verification/Check.lean`. It applies the production theorem and the combined law, density and asymptotic statement at their full recorded types. It prints the axioms of all nine comparator exports and the two production exports. The checker enforces the allowlist `propext`, `Classical.choice` and `Quot.sound`.

The comparator command requires Linux and Bubblewrap with working user namespaces.

```sh
bash scripts/verify-comparator.sh
bash scripts/verify-comparator.sh --independent
```

Each of the four suites builds and exports its challenge and solution in the supported Bubblewrap sandbox. The comparator compares the named statements and their defining declarations, checks the solution axiom dependencies and replays the exported solution through Lean's kernel. The independent option also requests Lean paranoid, lean4lean, nanoda, con-leche and con-ron from the pinned toolchain. The script constrains CPU affinity to the available quota, at most four CPUs. It retains the inner comparator sandbox when an outer mount namespace is needed to provide `/run/user` and a writable temporary directory.

The nine intentional `sorry` proofs occur only in the four `comparators/Comparator/*/Challenge.lean` files. Challenge modules are outside the default build and are not imported by the solutions or `verification/Check.lean`. The four-suite layout retains the original module paths and target names.

Each build/check script writes logs and exit statuses under `.lake/release-verification`. The source snapshot is described by `verification/source.json`, `verification/lean-sources.json`, `verification/statements.json` and `verification/files.sha256`. Mathematical assumptions and omissions are in [CORRESPONDENCE.md](CORRESPONDENCE.md). Actual verification evidence is described in [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md).
