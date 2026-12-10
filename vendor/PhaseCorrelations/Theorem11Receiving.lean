module

public import LaguerreEvaluationAdapter
public import SineBetaBKT.PhaseLemma31
public import SineBetaBKT.PhasePalmFourier
public import SineBetaBKT.PhaseNumericalSourceAssembly
public import SineBetaBKT.SelbergContourExpansion

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open SineBetaBKT SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.PhasePalmFourier SineBetaBKT.Selberg.Corners

namespace SelbergReceiving


 
theorem theorem11_of_palm_and_rotated_corners
    {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
    {hB : IsBrownianReal continuousFirstDriver P}
    {hC : IsBrownianReal continuousSecondDriver P}
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a : ℝ, 0 < a →
      ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a (ν a))
    (hPalm : HasQuValkoPalmWeightDensity ν)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D)
    (hRot : HasRotatedCornerDecomposition) : theorem11Statement :=
  theorem11_of_actual_phase_entrances hBC hPhase
    (hasQuValkoRawSeries_of_weight_density (fun a ha x hx => (hPhase a ha).probability x hx) hPalm)
    hF hAN (forresterLeadingTerm_of_rotated_decomposition hRot)


 
theorem hasForresterEvenLeadingTerm :
    HasForresterEvenLeadingTerm SineBetaBKT.Selberg.evenProfile :=
  SineBetaBKT.Selberg.Contour.hasForresterEvenLeadingTerm_of_masses
    hasClassicalSelbergEvaluation hasLaguerreEndpointMasses

universe u

/-- The BKT conclusion from represented phase entrances on independent
Brownian drivers and compact pair square bounds.
The comparison, contour deformation and mass evaluations are internal. -/
theorem theorem11_of_represented_phase_entrances_and_square_bounds
    {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
    {hB : IsBrownianReal continuousFirstDriver P}
    {hC : IsBrownianReal continuousSecondDriver P}
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a →
      Nonempty (RepresentedPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hSq : ∀ a, 0 < a → HasCircularCompactPairSquareBound (2*a)) : theorem11Statement :=
  theorem11_of_represented_phase_entrances_and_selbergLeading hBC hPhase hSq
    hasForresterEvenLeadingTerm

/-- The conditional BKT theorem from the numerical count-law inputs
and compact second-moment bounds. -/
theorem theorem11_of_numerical_phase_entrances_and_square_bounds
    {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
    {hB : IsBrownianReal continuousFirstDriver P}
    {hC : IsBrownianReal continuousSecondDriver P}
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a →
      Nonempty (NumericalPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hSq : ∀ a, 0 < a → HasCircularCompactPairSquareBound (2*a)) : theorem11Statement :=
  theorem11_of_numerical_phase_entrances_and_selbergLeading hBC hPhase hSq
    hasForresterEvenLeadingTerm

end SelbergReceiving
