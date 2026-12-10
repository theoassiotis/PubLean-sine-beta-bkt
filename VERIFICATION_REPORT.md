# Verification report

The historical verification below was performed on 5 December 2026 using Lean 4.35.0, Mathlib at the revision in this package, and the corresponding companion source before bundling. Executable-token comparisons bind the mathematical source, definitions, proof bodies and comparator signatures to this snapshot. The Lake path arrangement and script entry points have changed for source distribution. There has been no clean build or comparator run of this packaged snapshot.

| Historical check | Result and scope |
| --- | --- |
| Main comparator | Exit 0 for the law, stationarity, continuous density and Theorem 1.1. The comparator accepted statement agreement, the axiom allowlist and Lean default kernel replay of the closed export. |
| Fourier comparator | Exit 0 for both Proposition 3.3 targets. Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron accepted. |
| Phase comparator | Exit 0 for Lemma 3.1 at the explicit phase-entrance interface. All six named kernels accepted. |
| Continuation comparator | Exit 0 for Lemma 4.1 and Proposition 4.2 at their explicit input interfaces. All six named kernels accepted. |
| Separate solution axiom audits | All nine solution exports used only `propext`, `Classical.choice` and `Quot.sound`. |
| Ordinary kernel replay | Passed separately for each of the four compiled solution modules with imports loaded. |
| Ordinary project build | Exit 0, 4,446 Lake jobs. The Main solution build completed 5,756 jobs including the integrated companion proof closure. |
| Additional Main kernels | Con-ron accepted 93,011 declarations in verified mode and nanoda accepted the same solution export. The subsequent duplicate Lean default replay was stopped after these two acceptances. That follow-up invocation exited 1 and logged process status 143. It has no completed combined comparator verdict. |
| Unsuccessful launch/export checks | Earlier invocations stopped at namespace setup or read-only filesystem errors before comparison. They have no accepted comparator verdict. |

The historical Main build emitted 152 lint and deprecation warnings in companion moment source and the expected four challenge-placeholder warnings. The other suites reported their expected challenge placeholders. Solutions had no proof-hole or unpermitted-axiom reports.

## Evidence files

The files under `verification/evidence/` are excerpts of historical logs. They retain build completion messages, kernel verdicts, theorem axiom reports and ordinary replay lines. Path-bearing traces, compiler warning details and environment/process records were omitted. Each excerpt has its own SHA-256 and the unabridged input log's SHA-256 recorded in [index.json](verification/evidence/index.json). The original unabridged evidence is preserved separately. The unsuccessful follow-up retains both independent acceptances and the interrupted default-kernel status.

## Source checks on this snapshot

The checks performed on 6 December 2026 are lexical source-preservation comparisons, static import and dependency resolution, file and hash inventory checks, documentation-link checks, commentary/privacy scans, comparator interface and evidence-consistency checks, shell syntax checks and ZIP inventory verification. They establish the recorded content and dependency arrangement. The packaged Lake configuration, new consumer and relocated wrappers have not been elaborated or built in this check.

The exact source inventory and executable-token contracts appear in `verification/lean-sources.json`. All existing mathematical Lean files preserve their executable token streams. The sole additional Lean file is the exact-type and axiom consumer `verification/Check.lean`. The snapshot content hash is recorded in `verification/source.json`.
