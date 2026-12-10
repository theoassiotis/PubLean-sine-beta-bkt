module

public import SineBetaBKT.CircularMeasure
public import SineBetaDLR.CircularLaw




 

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SineBetaBKT.DLRReuse

/-- The finite Vandermonde weights agree, including the empty product. -/
theorem labelledCircularWeight_eq (N : ℕ) (β : ℝ) (θ : Fin N → ℝ) :
    SineBetaDLR.labelledCircularWeight β θ = ENNReal.ofReal (circularWeight β θ) := by
  unfold SineBetaDLR.labelledCircularWeight circularWeight
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp only [mul_comm Complex.I]

/-- The scalar introduced by normalized uniform principal angles. -/
def angularBaseScalar (N : ℕ) : ℝ≥0∞ :=
  (volume (Ico (-Real.pi) Real.pi))⁻¹ ^ N

theorem angularBaseScalar_ne_zero (N : ℕ) : angularBaseScalar N ≠ 0 := by
  unfold angularBaseScalar
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp only [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

theorem angularBaseScalar_ne_top (N : ℕ) : angularBaseScalar N ≠ ∞ := by
  unfold angularBaseScalar
  apply ENNReal.pow_ne_top
  apply ENNReal.inv_ne_top.mpr
  rw [Real.volume_Ico,ENNReal.ofReal_ne_zero_iff]
  linarith [Real.pi_pos]

/-- Independent normalized angles differ from restricted product Lebesgue
measure by one explicit positive finite scalar. -/
theorem independent_uniform_angles_eq (N : ℕ) :
    SineBetaDLR.independentCoordinates N (SineBetaDLR.uniformOn (Ico (-Real.pi) Real.pi)) =
      angularBaseScalar N • (volume : Measure (Fin N → ℝ)).restrict (circularAngleBox N) := by
  have hproduct :
      SineBetaDLR.independentCoordinates N (SineBetaDLR.uniformOn (Ico (-Real.pi) Real.pi)) =
      angularBaseScalar N • Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Ico (-Real.pi) Real.pi)) := by
    let _ : IsProbabilityMeasure (SineBetaDLR.uniformOn (Ico (-Real.pi) Real.pi)) :=
      SineBetaDLR.uniformOn_probability SineBetaDLR.circularAngleWindow
    unfold SineBetaDLR.independentCoordinates
    apply Measure.pi_eq
    intro s hs
    simp only [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,SineBetaDLR.uniformOn,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,angularBaseScalar]
  rw [hproduct]
  congr 1
  rw [← Measure.restrict_pi_pi,← volume_pi]
  congr 1
  ext θ
  simp only [circularAngleBox,mem_ofPred_eq,mem_univ_pi]

/-- Multiplication of an unnormalized measure by a positive finite scalar
cancels exactly in its probability normalization. -/
theorem normalize_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hcTop : c ≠ ∞) :
    ((c • μ) univ)⁻¹ • (c • μ) = (μ univ)⁻¹ • μ := by
  rw [Measure.smul_apply,smul_eq_mul,smul_smul,ENNReal.mul_inv (Or.inl hc₀) (Or.inl hcTop)]
  congr 1
  calc
    c⁻¹*(μ univ)⁻¹*c = (c⁻¹*c)*(μ univ)⁻¹ := by ac_rfl
    _ = (μ univ)⁻¹ := by rw [ENNReal.inv_mul_cancel hc₀ hcTop,one_mul]


 
theorem circularAngleMeasure_eq_labelledCircularLaw (N : ℕ) (β : ℝ) :
    circularAngleMeasure N β = SineBetaDLR.labelledCircularLaw β N := by
  have hw : SineBetaDLR.labelledCircularWeight (N := N) β =
      (fun θ => ENNReal.ofReal (circularWeight β θ)) := funext (labelledCircularWeight_eq N β)
  have hn : SineBetaDLR.labelledCircularLaw β N =
      ((SineBetaDLR.independentCoordinates N (SineBetaDLR.uniformOn (Ico (-Real.pi) Real.pi))).withDensity
        (SineBetaDLR.labelledCircularWeight β) univ)⁻¹ •
      (SineBetaDLR.independentCoordinates N (SineBetaDLR.uniformOn (Ico (-Real.pi) Real.pi))).withDensity
        (SineBetaDLR.labelledCircularWeight β) := by
    rw [SineBetaDLR.labelledCircularLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [hn,independent_uniform_angles_eq,hw,withDensity_smul_measure,
    normalize_smul _ (angularBaseScalar_ne_zero N) (angularBaseScalar_ne_top N)]
  rfl

end SineBetaBKT.DLRReuse
