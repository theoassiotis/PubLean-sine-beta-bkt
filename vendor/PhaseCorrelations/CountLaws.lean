module

public import FiniteLaws
public import SineBetaBKT.PhaseNumericalSourceAssembly
public import SineBetaMom.BKTPhaseCountExport
public import SineBetaMom.BKTTerminalAngleNormalization

/-! The MoM numerical interval convergence at the exact BKT retained-rank scale. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
open SineBetaBKT.CircularPalm SineBetaBKT.PhasePalmCount
open SineBetaBKT.PhasePalmPrimitive SineBetaBKT.PhasePalmFourier

namespace SineBetaBKT.MoMReuse

theorem terminalLaw_eq_bkt_terminalAngleMeasure {a : ℝ} (ha : 0 < a) :
    SineBetaMom.terminalLaw a = terminalAngleMeasure a := by
  rw [SineBetaMom.terminalLaw_eq_withDensity_normalized_cosine_Ioc ha]
  simp only [terminalAngleMeasure, density, base, add_zero, angleNormalizer, cosineMean,
    ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- The actual MoM count limit uses the literal BKT anchored configuration count
and the independent normalized angle on the product space. -/
theorem anchored_count_laws_of_mom {a : ℝ} (ha : 0 < a) {P : SineBetaMom.PhaseModel}
    (hP : SineBetaMom.IsPhaseModel P (2*a) a) :
    HasAnchoredPositiveRationalNumericalCountLawLimit (2*a) (P.law.prod (terminalAngleMeasure a))
      (terminalNumericalCount (fun r => P.phase r 0)) := by
  intro u v _ huv F
  have h := SineBetaMom.tendsto_integral_bktAnchoredNumericalCount_product ha hP u v huv F
  rw [terminalLaw_eq_bkt_terminalAngleMeasure ha] at h
  change Tendsto _ atTop (𝓝 (∫ p, F (terminalNumericalCount (fun r => P.phase r 0) u v p)
    ∂P.law.prod (terminalAngleMeasure a))) at h
  apply h.congr
  intro n
  rw [← anchoredMeasure_eq_mom_jacobiLaw ha n]
  apply integral_congr_ae
  filter_upwards [anchoredMeasure_ae_injective n (mul_pos two_pos ha)] with θ hθ
  rw [realCount_anchoredRawConfiguration hθ]

end SineBetaBKT.MoMReuse
