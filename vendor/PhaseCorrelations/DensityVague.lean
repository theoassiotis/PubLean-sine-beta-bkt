module

public import SineBetaBKT.CircularFactorialTestLimit
public import SineBetaBKT.CorrelationDensity
public import SineBetaBKT.CircularSquareBoundCoordinates
import Mathlib.Tactic.FinCases

/-! The density-existence bridge uses vague convergence and uniform integrability
before a limiting factorial density has been identified. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction CompactlySupported NNReal Topology

namespace SineBetaBKT.MoMReuse

/-- The nonnegative raw-coordinate test corresponding to a unit-intensity pair test. -/
def rawPairTest (f : (ℝ × ℝ) →C_c ℝ) : (Fin 2 → ℝ) →C_c ℝ≥0 := by
  let e := Homeomorph.finTwoArrow (X := ℝ)
  let L := 2*Real.pi
  let g := fun x : Fin 2 → ℝ => (f (L⁻¹ • e x)).toNNReal
  have hC : Continuous g := continuous_real_toNNReal.comp
    (f.continuous.comp ((continuous_const_smul _).comp e.continuous))
  refine ⟨⟨g,hC⟩,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (f.hasCompactSupport.image (e.symm.continuous.comp (continuous_const_smul L)))
  intro x hx
  have hx' : f (L⁻¹ • e x) ≠ 0 := fun h => hx (by simp [g,h])
  refine ⟨L⁻¹ • e x,subset_tsupport _ hx',?_⟩
  change e.symm (L • (L⁻¹ • e x)) = x
  rw [smul_smul,mul_inv_cancel₀ Real.two_pi_pos.ne',one_smul,e.symm_apply_apply]

def orderedPairEquiv (N : ℕ) : DistinctPair N ≃ (Fin 2 ↪ Fin N) where
  toFun p := { toFun := ![p.val.1,p.val.2]
               inj' := by
                 intro i j hij
                 fin_cases i <;> fin_cases j
                 · rfl
                 · exact (p.property hij).elim
                 · exact (p.property hij.symm).elim
                 · rfl }
  invFun e := ⟨(e 0,e 1), fun h => (by decide : (0:Fin 2) ≠ 1) (e.injective h)⟩
  left_inv p := Subtype.ext rfl
  right_inv e := by
    apply Function.Embedding.ext
    intro j
    fin_cases j <;> rfl

/-- The finite statistic is literally the ordered raw tuple test on distinct labels. -/
theorem pairSum_eq_rawPairTest {N : ℕ} {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    (f : (ℝ × ℝ) →C_c ℝ) (hf : ∀ z, 0 ≤ f z) :
    pairSum f (circularConfiguration N θ) =
      ∑ e : Fin 2 ↪ Fin N, (rawPairTest f (fun j => (N:ℝ)*θ (e j)):ℝ) := by
  rw [pairSum_circularConfiguration_of_injective hθ]
  apply Fintype.sum_equiv (orderedPairEquiv N)
  intro p
  change f (scaledPair ((N:ℝ)/(2*Real.pi)) p θ) =
    ((f ((2*Real.pi)⁻¹ • ((N:ℝ)*θ p.val.1,(N:ℝ)*θ p.val.2))).toNNReal:ℝ)
  rw [Real.coe_toNNReal _ (hf _)]
  congr 1
  change (((N:ℝ)/(2*Real.pi))*θ p.val.1,((N:ℝ)/(2*Real.pi))*θ p.val.2) =
    ((2*Real.pi)⁻¹*((N:ℝ)*θ p.val.1),(2*Real.pi)⁻¹*((N:ℝ)*θ p.val.2))
  rw [div_eq_inv_mul,mul_assoc,mul_assoc]

/-- Two raw spatial coordinates are compressed by `2π`, including the full Jacobian. -/
def unitPairDensity (R : (Fin 2 → ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  (2*Real.pi)^2 * R ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm ((2*Real.pi) • z))

theorem continuous_unitPairDensity {R : (Fin 2 → ℝ) → ℝ} (hR : Continuous R) :
    Continuous (unitPairDensity R) := by
  exact continuous_const.mul (hR.comp
    ((Homeomorph.piFinTwo (fun _ : Fin 2 => ℝ)).symm.continuous.comp
      (continuous_const_smul (2*Real.pi))))

theorem integral_rawPairTest (f : (ℝ × ℝ) →C_c ℝ) (hf : ∀ z, 0 ≤ f z)
    (R : (Fin 2 → ℝ) → ℝ) :
    (∫ x : Fin 2 → ℝ, (rawPairTest f x : ℝ) * R x) =
      ∫ z, f z * unitPairDensity R z ∂pairVolume := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let L := 2*Real.pi
  have hL : 0 < L := Real.two_pi_pos
  have htest (x : Fin 2 → ℝ) : (rawPairTest f x : ℝ) = f (L⁻¹ • e x) :=
    Real.coe_toNNReal _ (hf _)
  simp_rw [htest]
  have he := (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).integral_comp'
    (fun z => f (L⁻¹ • z) * R (e.symm z))
  have hchange : (∫ x : Fin 2 → ℝ, f (L⁻¹ • e x) * R x) =
      ∫ z, f (L⁻¹ • z) * R (e.symm z) ∂pairVolume := by
    simpa only [e,MeasurableEquiv.symm_apply_apply,← volume_pi,pairVolume] using he
  rw [hchange]
  have hscale := integral_rawPairDensity (inv_pos.mpr hL) (fun z => f z) (fun z => R (e.symm z))
  convert hscale.symm using 1
  ·
    simp only [rawPairDensity,unitPairDensity,inv_inv,inv_pow,L,e]

/-- Vague convergence and the finite square bound give the limiting first
factorial moment, without assuming that this moment already has a density. -/
theorem integrable_pairSum_and_tendsto_of_squareBound {β : ℝ} (hβ : 0 < β)
    {P : Measure Configuration} (hP : IsSineBeta β P)
    (hSq : HasCircularCompactPairSquareBound β)
    (f : (ℝ × ℝ) →C_c ℝ) (hf : ∀ z, 0 ≤ f z) :
    Integrable (pairSum f) P ∧
      Tendsto (fun N => ∫ θ, pairSum f (circularConfiguration N θ)
        ∂circularAngleMeasure N β) atTop (𝓝 (∫ c, pairSum f c ∂P)) := by
  let : IsProbabilityMeasure P := hP.1
  let μ (N : ℕ) := circularAngleMeasure N β
  let : ∀ N, IsProbabilityMeasure (μ N) := fun N =>
    isProbabilityMeasure_circularAngleMeasure N hβ
  let Y := pairSum f
  let X (N : ℕ) (θ : Fin N → ℝ) := Y (circularConfiguration N θ)
  have hY (c : Configuration) : 0 ≤ Y c := tsum_nonneg (fun p => hf _)
  have hC : Continuous Y := continuous_pairSum f
  obtain ⟨M,hM,hBound⟩ := hSq f hf
  apply integrable_and_tendsto_integral_of_nonnegative_square_bound μ X Y
    (fun N => hC.measurable.comp_aemeasurable (aemeasurable_circularConfiguration N hβ))
    (fun N => ae_of_all _ fun θ => hY (circularConfiguration N θ))
    hC.aemeasurable (ae_of_all _ hY) M hM hBound
  intro b hb
  exact (hP.2 (nonnegativeTruncation Y hY hC b hb)).2

/-- Identification of the independent finite-test limit gives the continuous
factorial density of every vague Sineβ realization. -/
theorem isContinuousFactorialTwoPoint_of_finite_test_limit {β : ℝ} (hβ : 0 < β)
    {P : Measure Configuration} (hP : IsSineBeta β P)
    (hSq : HasCircularCompactPairSquareBound β)
    {ρ : ℝ × ℝ → ℝ} (hρ : Continuous ρ)
    (hLim : CircularPalm.HasCircularFactorialTestLimit β ρ) :
    IsContinuousFactorialTwoPoint P ρ := by
  refine ⟨hρ,fun f hf => ?_⟩
  obtain ⟨hi,ht⟩ := integrable_pairSum_and_tendsto_of_squareBound hβ hP hSq f hf
  exact ⟨hi,tendsto_nhds_unique ht (hLim f hf)⟩


 
theorem continuousFactorialTwoPointStatement_of_finite_test_limits
    (hSq : ∀ β : ℝ, 0 < β → HasCircularCompactPairSquareBound β)
    (hLim : ∀ β : ℝ, 0 < β → ∃ ρ : ℝ × ℝ → ℝ,
      Continuous ρ ∧ CircularPalm.HasCircularFactorialTestLimit β ρ) :
    continuousFactorialTwoPointStatement := by
  intro β hβ P hP
  obtain ⟨ρ,hρ,hTest⟩ := hLim β hβ
  have hDensity := isContinuousFactorialTwoPoint_of_finite_test_limit hβ hP (hSq β hβ) hρ hTest
  exact ⟨ρ,hDensity,fun σ hσ => hσ.unique hDensity⟩

end SineBetaBKT.MoMReuse
