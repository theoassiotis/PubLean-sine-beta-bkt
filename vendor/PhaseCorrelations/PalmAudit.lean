module

import PalmTheorem11

open MeasureTheory ProbabilityTheory SineBetaBKT SineBetaBKT.CappedBrownianShift

example {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
    {hB : IsBrownianReal continuousFirstDriver P}
    {hC : IsBrownianReal continuousSecondDriver P}
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a →
      Nonempty (NumericalPhaseEntrance (P := P) (hB := hB) (hC := hC) a (ν a))) :
    sineBetaLawStatement ∧ theorem11Statement :=
  ⟨DLRReuse.sineBetaLawStatement_of_dlr,
    DLRReuse.theorem11_of_dlr_and_numerical_phase_entrances hBC hPhase⟩

#print axioms SineBetaDLR.IsSineBeta.tendsto_periodicCircular_reducedPalm_of_arcVariance
#print axioms DLRReuse.eventually_anchored_count_eq_periodicPalm
#print axioms DLRReuse.tendsto_count_Ioc_laws_of_moving_endpoints
#print axioms DLRReuse.palm_intensityMeasure_eq_factorialDensity
#print axioms DLRReuse.palm_raw_interval_mean
#print axioms DLRReuse.rawPalmRationalAngleCounts_of_dlr
#print axioms DLRReuse.theorem11_of_dlr_and_numerical_phase_entrances
