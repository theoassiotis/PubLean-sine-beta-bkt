module

public import SineBetaBKT.PhaseLemma31

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory SineBetaBKT SineBetaBKT.Fourier
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs

namespace BKTComparator

theorem lemma31 {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
    {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 < a) (ν : ℝ → Measure ℝ)
    (S : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a ν) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ n : ℤ,
      (1 + |(n : ℝ)|) ^ s * ‖phaseMoments ν x n‖ ≤ C :=
  lemma31_of_actual_phase_entrance hBC ha S s

end BKTComparator
