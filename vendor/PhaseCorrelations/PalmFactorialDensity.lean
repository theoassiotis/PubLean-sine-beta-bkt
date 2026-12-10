module

public import NativeSineBeta
public import SineBetaBKT.CircularPalmBulkTests
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

 

@[expose] public section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace SineBetaBKT.DLRReuse

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Config" => SineBetaDLR.Configuration

private theorem lintegral_simple (γ : SimpleConfiguration) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂γ.val.measure = ∑' x : (toBKT γ).val, g x := by
  let s := γ.val.measure.support
  have hrestrict : γ.val.measure.restrict s = γ.val.measure :=
    Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae
  have hs : s.Countable := countable_BKT_carrier (toBKT γ)
  conv_lhs => rw [← hrestrict, lintegral_countable (μ := γ.val.measure) g hs]
  exact tsum_congr fun x => by rw [simple_measure_singleton_of_mem_support γ x.property, mul_one]

private theorem lintegral_erased (γ : SimpleConfiguration) (x : (toBKT γ).val) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂(γ.val.eraseAtom x).measure = ∑' y : (toBKT γ).val, if y = x then 0 else g y := by
  let μ := (γ.val.eraseAtom x).measure
  have hγx := simple_measure_singleton_of_mem_support γ x.property
  have he : μ + Measure.dirac (x : ℝ) = γ.val.measure :=
    γ.val.eraseAtom_measure_add_dirac hγx.ge
  have hle : μ ≤ γ.val.measure := by
    rw [← he]
    exact le_add_of_nonneg_right bot_le
  have hrestrict : μ.restrict γ.val.measure.support = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mono hle Measure.support_mem_ae)
  change (∫⁻ y, g y ∂μ) = _
  have hs : γ.val.measure.support.Countable := countable_BKT_carrier (toBKT γ)
  conv_lhs => rw [← hrestrict, lintegral_countable (μ := μ) g hs]
  apply tsum_congr
  intro y
  have hyMeasure := congrArg (fun ν : Measure ℝ => ν {(y:ℝ)}) he
  rw [Measure.add_apply, simple_measure_singleton_of_mem_support γ y.property] at hyMeasure
  by_cases h : y = x
  · subst y
    simp only [Measure.dirac_apply_of_mem (mem_singleton _)] at hyMeasure
    have h0 : μ {(x:ℝ)} = 0 := (ENNReal.add_left_inj (by simp : (1:ℝ≥0∞) ≠ ⊤)).mp
      (hyMeasure.trans (zero_add 1).symm)
    simp [h0]
  · have hyx : (x : ℝ) ∉ ({(y:ℝ)} : Set ℝ) := fun hmem => h (Subtype.ext hmem.symm)
    rw [Measure.dirac_apply, indicator_of_notMem hyx, add_zero] at hyMeasure
    simp [h, hyMeasure]

private theorem summable_pairTest (γ : Configuration) (f : (ℝ × ℝ) →C_c ℝ) :
    Summable (fun z : {z : γ.val × γ.val // z.1 ≠ z.2} => f (z.val.1,z.val.2)) := by
  let K := tsupport f
  have h₁ : (γ.val ∩ Prod.fst '' K).Finite := γ.property _ (f.hasCompactSupport.image continuous_fst)
  have h₂ : (γ.val ∩ Prod.snd '' K).Finite := γ.property _ (f.hasCompactSupport.image continuous_snd)
  apply summable_of_hasFiniteSupport
  apply ((h₁.prod h₂).preimage (f := fun z : {z : γ.val × γ.val // z.1 ≠ z.2} =>
    ((z.val.1:ℝ), (z.val.2:ℝ))) ?_).subset
  · intro z hz
    have hmem : ((z.val.1:ℝ), (z.val.2:ℝ)) ∈ K := subset_tsupport _ hz
    exact ⟨⟨z.val.1.property,mem_image_of_mem _ hmem⟩,⟨z.val.2.property,mem_image_of_mem _ hmem⟩⟩
  · intro a _ b _ hab
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab)))

/-- The literal BKT ordered factorial test equals the iterated integral
obtained by deleting the root occurrence of a simple DLR configuration. -/
theorem lintegral_erased_pair_eq_pairSum (γ : SimpleConfiguration) (f : (ℝ × ℝ) →C_c ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x,y)) ∂(γ.val.eraseAtom x).measure ∂γ.val.measure) =
      ENNReal.ofReal (pairSum f (toBKT γ)) := by
  rw [lintegral_simple γ]
  simp_rw [lintegral_erased γ]
  rw [← ENNReal.tsum_prod (f := fun x y : (toBKT γ).val =>
    if y = x then 0 else ENNReal.ofReal (f (x,y)))]
  unfold pairSum
  rw [ENNReal.ofReal_tsum_of_nonneg (fun z => hf _) (summable_pairTest _ f)]
  let s : Set ((toBKT γ).val × (toBKT γ).val) := {z | z.1 ≠ z.2}
  let g (z : (toBKT γ).val × (toBKT γ).val) := ENNReal.ofReal (f (z.1,z.2))
  change _ = ∑' z : s, g z
  rw [tsum_subtype s g]
  change _ = ∑' z, s.indicator g z
  apply tsum_congr
  intro z
  by_cases h : z.1 = z.2 <;> simp [s, g, h, eq_comm]


private theorem lag_pair_lintegral {P : SineBetaDLR.PointProcess}
    (hS : SineBetaDLR.IsStationary P) (hI : SineBetaDLR.UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Config), γ.Simple)
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint ((P : Measure Config).map fromDLR) ρ)
    (χ h : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ r, 0 ≤ h r) :
    (∫⁻ x, ENNReal.ofReal (χ x)) *
      (∫⁻ η, ∫⁻ r, ENNReal.ofReal (h r) ∂η.measure ∂SineBetaDLR.reducedPalmMeasure P) =
      ENNReal.ofReal (∫ p, CircularPalm.lagPairTest 1 one_ne_zero χ h p * ρ p
        ∂((volume : Measure ℝ).prod volume)) := by
  let F := CircularPalm.lagPairTest 1 one_ne_zero χ h
  let H (η : Config) := ∫⁻ r, ENNReal.ofReal (h r) ∂η.measure
  have hHm : Measurable H :=
    (Measure.measurable_lintegral h.continuous.measurable.ennreal_ofReal).comp
      SineBetaDLR.Configuration.measurable_measure
  let G (p : ℝ × Config) := ENNReal.ofReal (χ p.1) * H p.2
  have hGm : Measurable G :=
    (χ.continuous.measurable.ennreal_ofReal.comp measurable_fst).mul (hHm.comp measurable_snd)
  have hC := SineBetaDLR.lintegral_campbell_rooted hS hI hGm
  have hGn (γ : Config) (x : ℝ) :
      G (x, SineBetaDLR.Configuration.reducedRoot (γ,x)) =
        ∫⁻ y, ENNReal.ofReal (F (x,y)) ∂(γ.eraseAtom x).measure := by
    change ENNReal.ofReal (χ x) * (∫⁻ r, ENNReal.ofReal (h r) ∂
      ((γ.eraseAtom x).measure.map (fun y => y-x))) = _
    have hm : Measurable (fun y : ℝ => y-x) := measurable_id.sub_const x
    have ht : Measurable (fun r => ENNReal.ofReal (h r)) := h.continuous.measurable.ennreal_ofReal
    rw [lintegral_map (f := fun r => ENNReal.ofReal (h r)) ht hm]
    have hth : Measurable (fun y => ENNReal.ofReal (h (y-x))) := ht.comp hm
    rw [← lintegral_const_mul (ENNReal.ofReal (χ x)) hth]
    refine lintegral_congr fun y => ?_
    simp [F, ENNReal.ofReal_mul (hχ x)]
  have hGN (x : ℝ) : (∫⁻ η, G (x, η) ∂SineBetaDLR.reducedPalmMeasure P) =
      ENNReal.ofReal (χ x) * ∫⁻ η, H η ∂SineBetaDLR.reducedPalmMeasure P :=
    lintegral_const_mul (ENNReal.ofReal (χ x)) hHm
  have hF : ∀ p, 0 ≤ F p := by
    intro p
    simp [F, mul_nonneg (hχ _) (hh _)]
  calc
    _ = ∫⁻ x, ∫⁻ η, G (x, η) ∂SineBetaDLR.reducedPalmMeasure P ∂(volume : Measure ℝ) := by
      simp_rw [hGN]
      exact (lintegral_mul_const _ χ.continuous.measurable.ennreal_ofReal).symm
    _ = ∫⁻ γ, ∫⁻ x, G (x, SineBetaDLR.Configuration.reducedRoot (γ,x)) ∂γ.measure
        ∂(P : Measure Config) := hC.symm
    _ = ∫⁻ γ, ENNReal.ofReal (pairSum F (fromDLR γ)) ∂(P : Measure Config) := by
      apply lintegral_congr_ae
      filter_upwards [hSimple] with γ hγ
      simp_rw [hGn]
      simpa only [fromDLR, simpleVersion, dite_eq_left hγ] using lintegral_erased_pair_eq_pairSum ⟨γ,hγ⟩ F hF
    _ = ∫⁻ c, ENNReal.ofReal (pairSum F c) ∂((P : Measure Config).map fromDLR) :=
      (lintegral_map (continuous_pairSum F).measurable.ennreal_ofReal measurable_fromDLR).symm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hρ.2 F hF).1
        (ae_of_all _ fun _ => tsum_nonneg fun _ => hF _), (hρ.2 F hF).2]


private theorem integral_lagPairTest_unit (χ h : ℝ →C_c ℝ) {ρ : ℝ × ℝ → ℝ}
    (hρ : Continuous ρ) :
    (∫ p, CircularPalm.lagPairTest 1 one_ne_zero χ h p * ρ p
      ∂((volume : Measure ℝ).prod volume)) = ∫ x : ℝ, χ x * (∫ r : ℝ, h r * ρ (x,x+r)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let F := CircularPalm.lagPairTest 1 one_ne_zero χ h
  let T (p : ℝ × ℝ) := (p.1,p.2+p.1)
  have hT : MeasurePreserving T μ μ :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun x r : ℝ => r+x)
      (by fun_prop : Measurable (fun p : ℝ × ℝ => p.2+p.1))
      (ae_of_all _ fun x => (measurePreserving_add_right (volume : Measure ℝ) x).map_eq)
  have hF : Integrable (fun p => F p * ρ p) μ :=
    (F.continuous.mul hρ).integrable_of_hasCompactSupport F.hasCompactSupport.mul_right
  have hEq : (fun p => F (T p) * ρ (T p)) =
      (fun p : ℝ × ℝ => χ p.1 * (h p.2 * ρ (p.1,p.1+p.2))) := by
    funext p
    simp [F,T,mul_assoc, add_comm]
  have hG : Integrable (fun p : ℝ × ℝ => χ p.1 * (h p.2 * ρ (p.1,p.1+p.2))) μ := by
    rw [← hEq]
    exact (hT.integrable_comp (hF.aestronglyMeasurable)).mpr hF
  change (∫ p, F p * ρ p ∂μ) = _
  have he := integral_map hT.measurable.aemeasurable (f := fun p => F p * ρ p)
    (by rw [hT.map_eq]; exact hF.aestronglyMeasurable)
  rw [hT.map_eq] at he
  change (∫ p, F p * ρ p ∂μ) = ∫ p, F (T p) * ρ (T p) ∂μ at he
  rw [hEq] at he
  rw [he]
  change (∫ p : ℝ × ℝ, χ p.1 * (h p.2 * ρ (p.1,p.1+p.2)) ∂(volume.prod volume)) = _
  rw [integral_prod _ hG]
  simp only [integral_const_mul]

/-- The continuous pair-density representative gives the reduced Palm
intensity on compact probes, evaluated at its literal zero anchor. -/
theorem palm_compact_lintegral_eq_factorialDensity {P : SineBetaDLR.PointProcess}
    (hS : SineBetaDLR.IsStationary P) (hI : SineBetaDLR.UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Config), γ.Simple)
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint ((P : Measure Config).map fromDLR) ρ)
    (h : ℝ →C_c ℝ) (hh : ∀ r, 0 ≤ h r) :
    (∫⁻ η, ∫⁻ r, ENNReal.ofReal (h r) ∂η.measure ∂SineBetaDLR.reducedPalmMeasure P) =
      ENNReal.ofReal (∫ r, h r * ρ (0,r)) := by
  let U (x : ℝ) := ∫ r, h r * ρ (x,x+r)
  let A := ∫⁻ η, ∫⁻ r, ENNReal.ofReal (h r) ∂η.measure ∂SineBetaDLR.reducedPalmMeasure P
  have hU : Continuous U := CircularPalm.continuous_lag_marginal h hρ.1
  have hUn (x : ℝ) : 0 ≤ U x := integral_nonneg fun r => mul_nonneg (hh r) (hρ.nonneg _)
  have hId (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x) :
      ENNReal.ofReal (∫ x, χ x) * A = ENNReal.ofReal (∫ x, χ x * U x) := by
    rw [ofReal_integral_eq_lintegral_ofReal χ.integrable (ae_of_all _ hχ)]
    rw [← integral_lagPairTest_unit χ h hρ.1]
    exact lag_pair_lintegral hS hI hSimple hρ χ h hχ hh
  obtain ⟨χ,hχ,hχ1⟩ := SineBetaDLR.exists_normalized_rootWeight
  have hA : A ≠ ⊤ := by
    have hEq := hId χ hχ
    rw [hχ1, ENNReal.ofReal_one, one_mul] at hEq
    rw [hEq]
    exact ENNReal.ofReal_ne_top
  have hconstant : U = fun _ => A.toReal := by
    have hEq (f : ℝ →C_c ℝ) (hf : ∀ x, 0 ≤ f x) :
        (∫ x, f x * U x) = ∫ x, f x * A.toReal := by
      have he := congrArg ENNReal.toReal (hId f hf)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg hf),
        ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hf x) (hUn x))] at he
      rw [integral_mul_const]
      exact he.symm
    exact funext fun x => le_antisymm
      (continuous_le_of_nonneg_compact_integrals_measure volume hU continuous_const
        (fun f hf => (hEq f hf).le) x)
      (continuous_le_of_nonneg_compact_integrals_measure volume continuous_const hU
        (fun f hf => (hEq f hf).ge) x)
  have h0 := congrFun hconstant 0
  change U 0 = A.toReal at h0
  change A = ENNReal.ofReal (∫ r, h r * ρ (0,r))
  have hzero : (∫ r, h r * ρ (0,r)) = U 0 := by simp [U]
  rw [hzero, h0, ENNReal.ofReal_toReal hA]


private theorem finiteOnCompacts_of_lintegral_tests {μ : Measure ℝ}
    (hf : ∀ f : ℝ →C_c ℝ, (∀ x, 0 ≤ f x) → (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤) :
    IsFiniteMeasureOnCompacts μ := by
  constructor
  intro K hK
  obtain ⟨f, hf1, hfc, _, hfr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let χ : ℝ →C_c ℝ := ⟨f, hfc⟩
  have hb : μ K ≤ ∫⁻ x, ENNReal.ofReal (χ x) ∂μ := by
    rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      change 1 ≤ ENNReal.ofReal (f x)
      simp [hf1 hx]
    · rw [indicator_of_notMem hx]
      exact bot_le
  exact hb.trans_lt (hf χ (fun x => (hfr x).1))

/-- The reduced Palm intensity is absolutely continuous with the zero-anchor
slice of the given continuous factorial two-point density. -/
theorem palm_intensityMeasure_eq_factorialDensity {P : SineBetaDLR.PointProcess}
    (hS : SineBetaDLR.IsStationary P) (hI : SineBetaDLR.UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Config), γ.Simple)
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint ((P : Measure Config).map fromDLR) ρ) :
    SineBetaDLR.intensityMeasure (SineBetaDLR.reducedPalm P hI) =
      (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (ρ (0,r))) := by
  let μ := SineBetaDLR.intensityMeasure (SineBetaDLR.reducedPalm P hI)
  let R (r : ℝ) := ρ (0,r)
  let ν := (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (R r))
  have hR : Continuous R := hρ.1.comp (continuous_const.prodMk continuous_id)
  have hRpos (r : ℝ) : 0 ≤ R r := hρ.nonneg _
  have hμ (f : ℝ →C_c ℝ) (hf : ∀ r, 0 ≤ f r) :
      (∫⁻ r, ENNReal.ofReal (f r) ∂μ) = ENNReal.ofReal (∫ r, f r * R r) := by
    unfold μ SineBetaDLR.intensityMeasure
    rw [Measure.lintegral_bind (f := fun r : ℝ => ENNReal.ofReal (f r))
      SineBetaDLR.Configuration.measurable_measure.aemeasurable
      f.continuous.measurable.ennreal_ofReal.aemeasurable]
    exact palm_compact_lintegral_eq_factorialDensity hS hI hSimple hρ f hf
  have hν (f : ℝ →C_c ℝ) (hf : ∀ r, 0 ≤ f r) :
      (∫⁻ r, ENNReal.ofReal (f r) ∂ν) = ENNReal.ofReal (∫ r, f r * R r) := by
    unfold ν
    rw [lintegral_withDensity_eq_lintegral_mul _ (g := fun r : ℝ => ENNReal.ofReal (f r))
      hR.measurable.ennreal_ofReal
      f.continuous.measurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal (f := fun r : ℝ => f r * R r)
        ((f.continuous.mul hR).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right)
        (ae_of_all _ fun x => mul_nonneg (hf x) (hRpos x))]
    apply lintegral_congr
    intro r
    change ENNReal.ofReal (R r) * ENNReal.ofReal (f r) = ENNReal.ofReal (f r * R r)
    rw [mul_comm, ENNReal.ofReal_mul (hf r)]
  let : IsFiniteMeasureOnCompacts μ := finiteOnCompacts_of_lintegral_tests
    (fun f hf => (hμ f hf).trans_lt ENNReal.ofReal_lt_top)
  let : IsFiniteMeasureOnCompacts ν := finiteOnCompacts_of_lintegral_tests
    (fun f hf => (hν f hf).trans_lt ENNReal.ofReal_lt_top)
  change μ = ν
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  let g : ℝ →C_c ℝ := ⟨⟨fun r => (f r : ℝ), NNReal.continuous_coe.comp f.continuous⟩,
    by
      change HasCompactSupport (fun r => ((f r : ℝ≥0) : ℝ))
      exact f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 => (r : ℝ)) (by exact NNReal.coe_zero)⟩
  have hg : ∀ r, 0 ≤ g r := fun r => (f r).coe_nonneg
  have he := (hμ g hg).trans (hν g hg).symm
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := μ) g.integrable (ae_of_all _ hg),
      ← ofReal_integral_eq_lintegral_ofReal (μ := ν) g.integrable (ae_of_all _ hg)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg) (integral_nonneg hg)).mp he

theorem palm_ae_no_atom {P : SineBetaDLR.PointProcess}
    (hS : SineBetaDLR.IsStationary P) (hI : SineBetaDLR.UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Config), γ.Simple)
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint ((P : Measure Config).map fromDLR) ρ)
    (r : ℝ) : ∀ᵐ γ ∂SineBetaDLR.reducedPalmMeasure P, γ.measure {r} = 0 := by
  have he := palm_intensityMeasure_eq_factorialDensity hS hI hSimple hρ
  have hz : SineBetaDLR.intensityMeasure (SineBetaDLR.reducedPalm P hI) {r} = 0 := by
    rw [he]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  rw [SineBetaDLR.intensityMeasure_apply _ (measurableSet_singleton r)] at hz
  exact (lintegral_eq_zero_iff (SineBetaDLR.Configuration.measurable_apply (measurableSet_singleton r))).mp hz


open scoped Interval

private theorem integral_raw_slice_scale {ρ : ℝ × ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) :
    (2*Real.pi) * (∫ r in Ioc u v, rawPairDensity (2*Real.pi) ρ (0,r)) =
      ∫ r in Ioc (u/(2*Real.pi)) (v/(2*Real.pi)), ρ (0,r) := by
  let L := 2 * Real.pi
  have hL : 0 < L := Real.two_pi_pos
  have hF (r : ℝ) : rawPairDensity L ρ (0,r) = (L^2)⁻¹ * ρ (0,r/L) := by
    simp [rawPairDensity, Prod.smul_mk, smul_eq_mul, div_eq_inv_mul, mul_comm]
  change L * (∫ r in Ioc u v, rawPairDensity L ρ (0,r)) = _
  simp_rw [hF]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_comp_div (f := fun r : ℝ => ρ (0,r)) hL.ne',
    intervalIntegral.integral_of_le (div_le_div_of_nonneg_right huv hL.le)]
  change L * ((L^2)⁻¹ * (L * ∫ r in Ioc (u/L) (v/L), ρ (0,r))) = _
  field_simp
  rfl

/-- At raw lags `u,v`, the reduced Palm count on `(u/(2π),v/(2π)]`
has exactly the continuous factorial mean used by the phase receiver. -/
theorem palm_raw_interval_mean {P : SineBetaDLR.PointProcess}
    (hS : SineBetaDLR.IsStationary P) (hI : SineBetaDLR.UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Config), γ.Simple)
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint ((P : Measure Config).map fromDLR) ρ)
    {u v : ℝ} (huv : u ≤ v) :
    (∫⁻ γ, (γ.count (Ioc (u/(2*Real.pi)) (v/(2*Real.pi))) : ℝ≥0∞)
      ∂SineBetaDLR.reducedPalmMeasure P) =
      ENNReal.ofReal ((2*Real.pi)*∫ r in Ioc u v, rawPairDensity (2*Real.pi) ρ (0,r)) := by
  let I := Ioc (u/(2*Real.pi)) (v/(2*Real.pi))
  change (∫⁻ γ, (γ.count I : ℝ≥0∞) ∂SineBetaDLR.reducedPalmMeasure P) = _
  simp_rw [← fun γ : Config => γ.measure_eq_count (s := I) measurableSet_Ioc (Metric.isBounded_Ioc _ _)]
  have he := palm_intensityMeasure_eq_factorialDensity hS hI hSimple hρ
  change (∫⁻ γ : Config, γ.measure I ∂(SineBetaDLR.reducedPalm P hI : Measure Config)) = _
  rw [← SineBetaDLR.intensityMeasure_apply (SineBetaDLR.reducedPalm P hI)
      (s := I) measurableSet_Ioc, he,
    withDensity_apply _ (show MeasurableSet I from measurableSet_Ioc), integral_raw_slice_scale huv]
  exact (ofReal_integral_eq_lintegral_ofReal
      ((hρ.1.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self) (ae_of_all _ fun r => hρ.nonneg (0,r))).symm

end

end SineBetaBKT.DLRReuse
