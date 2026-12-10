module

public import Integrated

public section

set_option autoImplicit false

open Filter MeasureTheory SineBetaBKT
open scoped Asymptotics

namespace BKTComparator

theorem sineBetaLaw (β : ℝ) (hβ : 0 < β) :
    (∃! P : Measure Configuration, IsSineBeta β P) ∧
      ∀ P, IsSineBeta β P → HasUnitIntensity P :=
  MoMReuse.mainStatements_checked.1 β hβ

theorem stationarity (β : ℝ) (hβ : 0 < β) (P : Measure Configuration)
    (hP : IsSineBeta β P) (t : ℝ) :
    P.map (mapConfiguration (Homeomorph.subRight t)) = P :=
  DLRReuse.isSineBeta_map_translate hβ hP t

theorem continuousDensity (β : ℝ) (hβ : 0 < β) (P : Measure Configuration)
    (hP : IsSineBeta β P) :
    ∃! ρ : ℝ × ℝ → ℝ, IsContinuousFactorialTwoPoint P ρ :=
  MoMReuse.mainStatements_checked.2.1 β hβ P hP

theorem theorem11 (β : ℝ) (hβ : 0 < β) (P : Measure Configuration)
    (hP : IsSineBeta β P) (ρ : ℝ × ℝ → ℝ) (hρ : IsContinuousFactorialTwoPoint P ρ) :
    (β < 2 → (fun r : ℝ => ρ (0, r) - 1 - (-1 / (Real.pi ^ 2 * β * r ^ 2))) =o[atTop]
      (fun r => Real.rpow r (-2))) ∧
    (β = 2 → ∀ r : ℝ, 0 < r →
      ρ (0, r) - 1 = (Real.cos (2 * Real.pi * r) - 1) / (2 * Real.pi ^ 2 * r ^ 2)) ∧
    (2 < β → (fun r : ℝ => ρ (0, r) - 1 -
        (2 * Real.Gamma (1 + 2 / β) ^ 2 / Real.rpow (2 * Real.pi) (4 / β)) *
          Real.cos (2 * Real.pi * r) * Real.rpow r (-4 / β)) =o[atTop]
      (fun r => Real.rpow r (-4 / β))) :=
  MoMReuse.theorem11_checked β hβ P hP ρ hρ

end BKTComparator
