# BKT transition for Sine beta

A Lean formalisation of [BKT transition for Sine beta, arXiv:2610.13484v1](https://arxiv.org/abs/2610.13484v1).

For each fixed β>0, the unit-intensity Sine beta process has a unique continuous ordered factorial two-point density. Its truncated correlation is asymptotic to −1/(π²βr²) for β<2. For β>2 it has an oscillatory leading term with coefficient 2Γ(1+2/β)²/(2π)^(4/β) and envelope r^(−4/β). At β=2 the exact expression is (cos(2πr)−1)/(2π²r²) for every r>0.

The main declaration is `SineBetaBKT.MoMReuse.theorem11_checked`. The conjunction `SineBetaBKT.MoMReuse.mainStatements_checked` supplies existence and uniqueness of the law and continuous density together with the asymptotics. The mathematical definitions are in `SineBetaBKT/Statements.lean`, and the integrated proof is in `vendor/PhaseCorrelations/Integrated.lean`.

[CORRESPONDENCE.md](CORRESPONDENCE.md) gives exact declarations, hypotheses, conventions and omissions. [CORRECTIONS.md](CORRECTIONS.md) describes source corrections in an input paper and alternative proof routes.

## Build

Install [Lean using elan](https://github.com/leanprover/elan). The toolchain is Lean 4.35.0. Public dependencies are pinned by the Lake manifest.

```sh
lake exe cache get
lake build
```

The default build includes the BKT library and the integrated theorem. Companion source, including its transitive inputs, is bundled under `vendor/`. [DEPENDENCIES.md](DEPENDENCIES.md) explains the arrangement.

## Verify

```sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

Comparator requires Linux and Bubblewrap with working user namespaces. There are four suites and nine target declarations. Intentional challenge placeholders are excluded from the default build. [VERIFICATION.md](VERIFICATION.md) describes the commands, and [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) records the clean-checkout build, historical checks and source-contract coverage.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE). Retained dependency notices are described in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md)
