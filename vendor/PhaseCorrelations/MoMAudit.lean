module

import Integrated

open MeasureTheory SineBetaBKT

example : theorem11Statement := MoMReuse.theorem11_checked

example : continuousFactorialTwoPointStatement := MoMReuse.continuousFactorialTwoPointStatement_mom

example : sineBetaLawStatement ∧ continuousFactorialTwoPointStatement ∧ theorem11Statement :=
  MoMReuse.mainStatements_checked

example (β : ℝ) (hβ : 0 < β) :
    ∃ (P : Measure Configuration) (ρ : ℝ × ℝ → ℝ),
      IsSineBeta β P ∧ HasUnitIntensity P ∧
      (∀ t : ℝ, P.map (mapConfiguration (Homeomorph.subRight t)) = P) ∧
      IsContinuousFactorialTwoPoint P ρ ∧ BKTAsymptotics β (truncated ρ) := by
  have h := MoMReuse.mainStatements_checked
  obtain ⟨P, hP, _⟩ := (h.1 β hβ).1
  obtain ⟨ρ, hρ, _⟩ := h.2.1 β hβ P hP
  exact ⟨P, ρ, hP, (h.1 β hβ).2 P hP, DLRReuse.isSineBeta_map_translate hβ hP, hρ,
    h.2.2 β hβ P hP ρ hρ⟩

#print axioms SineBetaMom.phaseExistence_checked
#print axioms SineBetaMom.tendsto_integral_bktAnchoredNumericalCount_product
#print axioms SineBetaMom.theorem1_8_checked
#print axioms MoMReuse.circularAngleMeasure_eq_mom_circularLaw
#print axioms MoMReuse.anchoredMeasure_eq_mom_jacobiLaw
#print axioms MoMReuse.anchored_count_laws_of_mom
#print axioms MoMReuse.exists_numerical_phase_entrances_of_mom
#print axioms MoMReuse.continuousFactorialTwoPointStatement_mom
#print axioms MoMReuse.theorem11_checked
#print axioms MoMReuse.mainStatements_checked
