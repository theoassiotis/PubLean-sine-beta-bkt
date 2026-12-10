module

public import SineBetaBKT.CircularPalmAnchoredWeakLimit
public import SineBetaMom.FiniteLaws

/-! Equality of the exact labelled finite angle laws on the shared principal chart. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace SineBetaBKT.MoMReuse

private theorem normalize_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hZ : 0 < ∫ x, f x ∂μ) :
    ((μ.withDensity (fun x => ENNReal.ofReal (f x))) univ)⁻¹ •
      μ.withDensity (fun x => ENNReal.ofReal (f x)) =
        μ.withDensity (fun x => ENNReal.ofReal (f x / (∫ t, f t ∂μ))) := by
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hn),
    withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ hf.ennreal_ofReal]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]

theorem principalBoxMeasure_eq_mom_anglesVolume (n : ℕ) :
    CircularPalm.principalBoxMeasure n = SineBetaMom.anglesVolume n := rfl

theorem circularWeight_eq_mom_circularWeight {n : ℕ} (β : ℝ) (θ : Fin n → ℝ) :
    circularWeight β θ = SineBetaMom.circularWeight β θ := by
  unfold circularWeight SineBetaMom.circularWeight SineBetaMom.pairProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp only [SineBetaMom.unitPoint, mul_comm Complex.I]

private theorem anchor_chord_norm (t : ℝ) :
    ‖1 - SineBetaMom.unitPoint (-t)‖ = ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
  have hUnit : SineBetaMom.unitPoint t * SineBetaMom.unitPoint (-t) = 1 := by
    rw [← SineBetaMom.unitPoint_add, add_neg_cancel, SineBetaMom.unitPoint_zero]
  have he : (1 : ℂ) - SineBetaMom.unitPoint (-t) =
      (SineBetaMom.unitPoint t - 1) * SineBetaMom.unitPoint (-t) := by
    rw [sub_mul, hUnit, one_mul]
  rw [he, norm_mul, SineBetaMom.norm_unitPoint, mul_one]
  simp only [SineBetaMom.unitPoint, mul_comm Complex.I]

theorem anchoredWeight_eq_mom_jacobiWeight {n : ℕ} (a : ℝ) (θ : Fin n → ℝ) :
    CircularPalm.anchoredWeight (2*a) θ = SineBetaMom.jacobiWeight (2*a) a θ := by
  rw [CircularPalm.anchoredWeight_eq, circularWeight_eq_mom_circularWeight]
  unfold SineBetaMom.jacobiWeight SineBetaMom.characteristic
  simp only [one_mul, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) (2*a),
    anchor_chord_norm]
  exact mul_comm _ _

/-- The literal finite labelled CβE laws agree at every rank. -/
theorem circularAngleMeasure_eq_mom_circularLaw {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    circularAngleMeasure n β = SineBetaMom.circularLaw β n := by
  have h : (fun θ : Fin n → ℝ => circularWeight β θ) = SineBetaMom.circularWeight β :=
    funext (circularWeight_eq_mom_circularWeight β)
  have hμ := (CircularPalm.principalBoxMeasure_eq n).symm.trans
    (principalBoxMeasure_eq_mom_anglesVolume n)
  unfold circularAngleMeasure SineBetaMom.circularLaw SineBetaMom.circularZ
  change ((((volume : Measure (Fin n → ℝ)).restrict (circularAngleBox n)).withDensity
    (fun θ => ENNReal.ofReal (circularWeight β θ))) univ)⁻¹ •
      ((volume : Measure (Fin n → ℝ)).restrict (circularAngleBox n)).withDensity
        (fun θ => ENNReal.ofReal (circularWeight β θ)) = _
  simp only [hμ,h]
  exact normalize_withDensity_ofReal _ _ (SineBetaMom.continuous_circularWeight hβ.le n).measurable
    (SineBetaMom.integrable_circularWeight hβ.le n) (SineBetaMom.circularWeight_nonneg β)
    (SineBetaMom.circularZ_pos hβ.le n)

/-- The BKT reduced circular law is the MoM Jacobi law at the same retained rank. -/
theorem anchoredMeasure_eq_mom_jacobiLaw {a : ℝ} (ha : 0 < a) (n : ℕ) :
    CircularPalm.anchoredMeasure n (2*a) = SineBetaMom.jacobiLaw (2*a) a n := by
  have hβ : 0 ≤ 2*a := mul_nonneg (by norm_num) ha.le
  have hw : (fun θ : Fin n → ℝ => CircularPalm.anchoredWeight (2*a) θ) =
      SineBetaMom.jacobiWeight (2*a) a := funext (anchoredWeight_eq_mom_jacobiWeight a)
  unfold CircularPalm.anchoredMeasure CircularPalm.unnormalizedAnchoredMeasure
    SineBetaMom.jacobiLaw SineBetaMom.jacobiZ
  simp only [principalBoxMeasure_eq_mom_anglesVolume, hw]
  exact normalize_withDensity_ofReal _ _ (SineBetaMom.continuous_jacobiWeight hβ ha.le n).measurable
    (SineBetaMom.integrable_jacobiWeight hβ ha.le n) (SineBetaMom.jacobiWeight_nonneg _ _)
    (SineBetaMom.jacobiZ_pos hβ ha.le n)

end SineBetaBKT.MoMReuse
