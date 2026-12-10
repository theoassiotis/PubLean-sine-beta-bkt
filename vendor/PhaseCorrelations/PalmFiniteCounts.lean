module

public import CircularLawAdapter
public import SineBetaBKT.CircularPalmAnchoredCountLimit
public import SineBetaDLR.CircularPalm

/-! Exact finite numerical-count law comparison with the periodic reduced Palm
ensemble. At full circular rank n+1, the BKT anchored ensemble retains n
labels. The endpoint correction is ((n+1)/n)/(2π). The centered periodic cell
contains every fixed interval once the rank is large enough. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators BoundedContinuousFunction

namespace SineBetaBKT.DLRReuse
open CircularPalm

/-- Erasing the root has no effect on a set avoiding the root. -/
theorem eraseAtom_measure_eq_of_not_mem (γ : SineBetaDLR.Configuration) {t : ℝ}
    {B : Set ℝ} (hB : MeasurableSet B) (ht : t ∉ B) :
    (γ.eraseAtom t).measure B = γ.measure B := by
  unfold SineBetaDLR.Configuration.eraseAtom
  split_ifs with h
  · rw [Measure.sub_apply hB (γ.dirac_le_of_one_le_singleton h)]
    simp [Measure.dirac_apply' _ hB,ht]
  · rfl

/-- On positive intervals the reduced root and the ordinary translate have
identical counts, without any simplicity assumption. -/
theorem reducedRoot_measure_Ioc (γ : SineBetaDLR.Configuration) (t u v : ℝ)
    (hu : 0 ≤ u) :
    (SineBetaDLR.Configuration.reducedRoot (γ,t)).measure (Ioc u v) =
      (γ.translate t).measure (Ioc u v) := by
  change ((γ.eraseAtom t).measure.map (fun x => x-t)) (Ioc u v) =
    (γ.measure.map (fun x => x-t)) (Ioc u v)
  have hm : Measurable (fun x : ℝ => x-t) := by fun_prop
  rw [Measure.map_apply hm measurableSet_Ioc,Measure.map_apply hm measurableSet_Ioc]
  exact eraseAtom_measure_eq_of_not_mem γ ((measurable_id.sub_const t) measurableSet_Ioc)
    (by simpa only [mem_preimage,sub_self,mem_Ioc] using
      (show ¬(u < 0 ∧ (0:ℝ) ≤ v) from fun h => (not_lt_of_ge hu) h.1))

/-- Centered periodic coordinates coincide exactly with the tuple in its cell. -/
theorem periodicTorusLift_measure_Ioc (N : ℕ) (p : ℝ) (hp : 0 < p)
    (θ : Fin N → AddCircle p) (u v : ℝ) (hcell : Ioc u v ⊆ SineBetaDLR.periodicCell p) :
    (SineBetaDLR.periodicTorusLift N p hp θ).measure (Ioc u v) =
      (SineBetaDLR.Configuration.ofTuple
        (fun j => SineBetaDLR.centeredCircleRepresentative p hp (θ j))).measure (Ioc u v) := by
  have h := congrArg (fun γ : SineBetaDLR.Configuration => γ.measure (Ioc u v))
    (SineBetaDLR.periodicTorusLift_restrict_cell N p hp θ)
  change ((SineBetaDLR.periodicTorusLift N p hp θ).measure.restrict
    (SineBetaDLR.periodicCell p)) (Ioc u v) = _ at h
  rwa [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hcell] at h

/-- Exact radian-to-unit-density conversion on the quotient circle. -/
theorem rescaleCircularAngle_coe (N : ℕ) (hN : 0 < N) (x : ℝ) :
    SineBetaDLR.rescaleCircularAngle N hN (x : SineBetaDLR.CircularAngle) =
      (((N:ℝ)/(2*Real.pi)*x : ℝ) : AddCircle (N:ℝ)) := by
  change AddCircle.equivAddCircle _ _ _ _ (x : SineBetaDLR.CircularAngle) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  congr 1
  ring

/-- The actual centered relative representative has the exact factor N/(2π). -/
theorem centered_relative_rescale (N : ℕ) (hN : 0 < N) (t x : ℝ) :
    SineBetaDLR.centeredCircleRepresentative (N:ℝ) (Nat.cast_pos.mpr hN)
      (SineBetaDLR.rescaleCircularAngle N hN (x : SineBetaDLR.CircularAngle) -
        (((N:ℝ)/(2*Real.pi)*t : ℝ) : AddCircle (N:ℝ))) =
      (N:ℝ)/(2*Real.pi)*relativeAngle t x := by
  have hr : ((relativeAngle t x : ℝ) : SineBetaDLR.CircularAngle) =
      (x : SineBetaDLR.CircularAngle)-(t : SineBetaDLR.CircularAngle) := AddCircle.coe_equivIco
  have he := congrArg (SineBetaDLR.rescaleCircularAngle N hN) hr
  simp only [map_sub,rescaleCircularAngle_coe] at he
  rw [rescaleCircularAngle_coe,← he]
  apply SineBetaDLR.centeredCircleRepresentative_coe
  exact SineBetaDLR.circular_scaled_tuple_mem_cell
    (fun _ : Fin N => relativeAngle t x) (fun _ => relativeAngle_mem t x) ⟨0,hN⟩

/-- The selected root location for a principal labelled angle. -/
theorem circularPalmLocation_quotient (N : ℕ) (hN : 0 < N)
    (θ : Fin N → ℝ) (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (i : Fin N) :
    SineBetaDLR.circularPalmLocation N hN (SineBetaDLR.circularQuotientTuple N θ) i =
      (N:ℝ)/(2*Real.pi)*θ i := by
  unfold SineBetaDLR.circularPalmLocation
  change SineBetaDLR.centeredCircleRepresentative _ _
    (SineBetaDLR.rescaleCircularAngle N hN (θ i : SineBetaDLR.CircularAngle)) = _
  rw [rescaleCircularAngle_coe]
  exact SineBetaDLR.centeredCircleRepresentative_coe _ _
    (SineBetaDLR.circular_scaled_tuple_mem_cell θ hθ i)

/-- A positive interval inside the centered cell sees precisely the finite
relative labelled tuple, even before simplicity is imposed. -/
theorem circularPalmRoot_measure_Ioc (N : ℕ) (hN : 0 < N)
    (θ : Fin N → ℝ) (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (i : Fin N)
    (u v : ℝ) (hu : 0 ≤ u) (hv : v < (N:ℝ)/2) :
    (SineBetaDLR.circularPalmRoot N hN i (SineBetaDLR.circularQuotientTuple N θ)).measure (Ioc u v) =
      (SineBetaDLR.Configuration.ofTuple
        (fun j => (N:ℝ)/(2*Real.pi)*relativeAngle (θ i) (θ j))).measure (Ioc u v) := by
  unfold SineBetaDLR.circularPalmRoot
  rw [circularPalmLocation_quotient N hN θ hθ i,reducedRoot_measure_Ioc _ _ _ _ hu]
  unfold SineBetaDLR.periodicCircularLift
  rw [SineBetaDLR.periodicTorusLift_translate]
  rw [periodicTorusLift_measure_Ioc]
  · congr 3
    funext j
    exact centered_relative_rescale N hN (θ i) (θ j)
  · intro r hr
    have hNp : (0:ℝ) < N := by exact_mod_cast hN
    exact ⟨by change -(N:ℝ)/2 ≤ r; linarith [hr.1],hr.2.trans_lt hv⟩

/-- Real counts of a finite tuple are literal label counts, including collisions. -/
theorem real_count_ofTuple_sum {N : ℕ} (x : Fin N → ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ((SineBetaDLR.Configuration.ofTuple x).count B : ℝ) =
      ∑ i, B.indicator (fun _ => (1:ℝ)) (x i) := by
  have h := congrArg ENNReal.toReal ((SineBetaDLR.Configuration.ofTuple x).measure_eq_count hB hb)
  simp only [ENNReal.toReal_natCast] at h
  rw [← h]
  change ((∑ i, Measure.dirac (x i)) B).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by finiteness)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ B <;> simp [Measure.dirac_apply' _ hB,hi]

/-- Numerical finite Palm counts in a positive cell interval are exact relative
angle label sums. -/
theorem circularPalmRoot_real_count (N : ℕ) (hN : 0 < N)
    (θ : Fin N → ℝ) (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (i : Fin N)
    (u v : ℝ) (hu : 0 ≤ u) (hv : v < (N:ℝ)/2) :
    ((SineBetaDLR.circularPalmRoot N hN i (SineBetaDLR.circularQuotientTuple N θ)).count (Ioc u v) : ℝ) =
      ∑ j, (Ioc u v).indicator (fun _ => (1:ℝ))
        ((N:ℝ)/(2*Real.pi)*relativeAngle (θ i) (θ j)) := by
  have he := congrArg ENNReal.toReal (circularPalmRoot_measure_Ioc N hN θ hθ i u v hu hv)
  rw [SineBetaDLR.Configuration.measure_eq_count _ measurableSet_Ioc (Metric.isBounded_Ioc _ _),
    SineBetaDLR.Configuration.measure_eq_count _ measurableSet_Ioc (Metric.isBounded_Ioc _ _)] at he
  simpa only [ENNReal.toReal_natCast,real_count_ofTuple_sum _ measurableSet_Ioc (Metric.isBounded_Ioc _ _)] using he

/-- The exact interval rescaling from retained dilation n to full rank n+1. -/
theorem retained_interval_indicator (n : ℕ) (hn : 0 < n) (u v z : ℝ) :
    (Ioc (((n+1:ℕ):ℝ)/(n:ℝ)*(u/(2*Real.pi)))
      (((n+1:ℕ):ℝ)/(n:ℝ)*(v/(2*Real.pi)))).indicator (fun _ => (1:ℝ))
      (((n+1:ℕ):ℝ)/(2*Real.pi)*z) =
      (Ioc u v).indicator (fun _ => (1:ℝ)) ((n:ℝ)*z) := by
  let c := ((n+1:ℕ):ℝ)/((n:ℝ)*(2*Real.pi))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := by dsimp [c]; positivity
  have he (w : ℝ) : ((n+1:ℕ):ℝ)/(n:ℝ)*(w/(2*Real.pi)) = c*w := by dsimp [c]; ring
  have hz : ((n+1:ℕ):ℝ)/(2*Real.pi)*z = c*((n:ℝ)*z) := by
    dsimp [c]
    field_simp [hn'.ne',Real.two_pi_pos.ne']
  rw [he,he,hz]
  have hmem : c*((n:ℝ)*z) ∈ Ioc (c*u) (c*v) ↔ (n:ℝ)*z ∈ Ioc u v := by
    simp only [mem_Ioc,mul_lt_mul_iff_right₀ hc,mul_le_mul_iff_right₀ hc]
  by_cases h : (n:ℝ)*z ∈ Ioc u v
  · rw [indicator_of_mem h,indicator_of_mem (hmem.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (hmem.not.mpr h)]

/-- The root's own label contributes zero to every strictly positive interval. -/
theorem relativeAngle_self (x : ℝ) : relativeAngle x x = 0 := by
  have h : x-x ∈ Ico (-Real.pi) Real.pi := by constructor <;> linarith [Real.pi_pos]
  simpa only [sub_self] using relativeAngle_eq_sub_of_mem h

/-- Exact numerical count identity for each root, in retained-rank coordinates. -/
theorem circularPalmRoot_retained_count (n : ℕ) (hn : 0 < n)
    (θ : Fin (n+1) → ℝ) (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (i : Fin (n+1))
    (u v : ℝ) (hu : 0 < u) (hv : 2*v < (n:ℝ)*(2*Real.pi)) :
    ((SineBetaDLR.circularPalmRoot (n+1) (by omega) i
      (SineBetaDLR.circularQuotientTuple (n+1) θ)).count
      (Ioc (((n+1:ℕ):ℝ)/(n:ℝ)*(u/(2*Real.pi)))
        (((n+1:ℕ):ℝ)/(n:ℝ)*(v/(2*Real.pi)))) : ℝ) =
      ∑ j : Fin (n+1), (Ioc u v).indicator (fun _ => (1:ℝ))
        ((n:ℝ)*relativeAngle (θ i) (θ j)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlo : 0 ≤ ((n+1:ℕ):ℝ)/(n:ℝ)*(u/(2*Real.pi)) := by positivity
  have hhi : ((n+1:ℕ):ℝ)/(n:ℝ)*(v/(2*Real.pi)) < ((n+1:ℕ):ℝ)/2 := by
    apply (lt_div_iff₀ (show (0:ℝ)<2 by norm_num)).2
    have hscaled := (mul_lt_mul_of_pos_left hv
      (show 0 < ((n+1:ℕ):ℝ)/(n:ℝ)/(2*Real.pi) by positivity))
    convert hscaled using 1 <;> field_simp [hn'.ne',Real.two_pi_pos.ne']
  rw [circularPalmRoot_real_count (n+1) (by omega) θ hθ i _ _ hlo hhi]
  exact Finset.sum_congr rfl fun j _ => retained_interval_indicator n hn u v _

/-- Tagging label zero transports its retained relative count to the anchored law. -/
theorem integral_tagged_retained_count (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (u v : ℝ) (F : ℝ →ᵇ ℝ) :
    (∫ θ, F (∑ j : Fin n, (Ioc u v).indicator (fun _ => (1:ℝ))
      ((n:ℝ)*relativeAngle (θ 0) (θ j.succ))) ∂circularAngleMeasure (n+1) β) =
      ∫ ψ, F (∑ j : Fin n, (Ioc u v).indicator (fun _ => (1:ℝ))
        ((n:ℝ)*ψ j)) ∂anchoredMeasure n β := by
  let _ : IsFiniteMeasure (anchoredMeasure n β) := anchoredMeasure_isFinite n hβ
  let G : (Fin n → ℝ) → ℝ := fun ψ => F (∑ j : Fin n,
    (Ioc u v).indicator (fun _ => (1:ℝ)) ((n:ℝ)*ψ j))
  have hG : Measurable G := F.continuous.measurable.comp
    (Finset.measurable_sum _ fun j _ => (measurable_const.indicator measurableSet_Ioc).comp
      (measurable_const.mul (measurable_pi_apply j)))
  have hm := (measurePreserving_snd (μ := uniformPrincipalMeasure) (ν := anchoredMeasure n β)).comp
    (measurePreserving_taggedCircular n hβ)
  have he := integral_map (μ := circularAngleMeasure (n+1) β) hm.measurable.aemeasurable hG.aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.symm

private def relativeCount (n : ℕ) (u v : ℝ) (i : Fin (n+1)) (θ : Fin (n+1) → ℝ) : ℝ :=
  ∑ j, (Ioc u v).indicator (fun _ => (1:ℝ)) ((n:ℝ)*relativeAngle (θ i) (θ j))

private theorem measurable_relativeCount (n : ℕ) (u v : ℝ) (i : Fin (n+1)) :
    Measurable (relativeCount n u v i) := by
  apply Finset.measurable_sum
  intro j _
  have hp : Measurable (fun θ : Fin (n+1) → ℝ => (θ i,θ j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hr : Measurable (fun θ : Fin (n+1) → ℝ => relativeAngle (θ i) (θ j)) := by
    convert measurable_relativeAngle.comp hp using 1
    funext θ
    rfl
  exact (measurable_const.indicator measurableSet_Ioc).comp (measurable_const.mul hr)

private theorem relativeCount_reindex (n : ℕ) (u v : ℝ) (e : Equiv.Perm (Fin (n+1)))
    (i : Fin (n+1)) (θ : Fin (n+1) → ℝ) :
    relativeCount n u v i (θ ∘ e) = relativeCount n u v (e i) θ := by
  unfold relativeCount
  exact Equiv.sum_comp e (fun j => (Ioc u v).indicator (fun _ => (1:ℝ))
    ((n:ℝ)*relativeAngle (θ (e i)) (θ j)))

private theorem integral_relativeCount_same (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (u v : ℝ) (F : ℝ →ᵇ ℝ) (i : Fin (n+1)) :
    (∫ θ, F (relativeCount n u v i θ) ∂circularAngleMeasure (n+1) β) =
      ∫ θ, F (relativeCount n u v 0 θ) ∂circularAngleMeasure (n+1) β := by
  let e := Equiv.swap (0 : Fin (n+1)) i
  have hm := measurePreserving_circularPerm (n+1) hβ e
  have hG : Measurable (fun θ => F (relativeCount n u v 0 θ)) :=
    F.continuous.measurable.comp (measurable_relativeCount n u v 0)
  have he := integral_map (μ := circularAngleMeasure (n+1) β) hm.measurable.aemeasurable hG.aestronglyMeasurable
  rw [hm.map_eq] at he
  rw [he]
  congr 1
  funext θ
  rw [relativeCount_reindex]
  simp only [e,Equiv.swap_apply_left]

private theorem integrable_relativeCount_test (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (u v : ℝ) (F : ℝ →ᵇ ℝ) (i : Fin (n+1)) :
    Integrable (fun θ => F (relativeCount n u v i θ)) (circularAngleMeasure (n+1) β) := by
  let _ := isProbabilityMeasure_circularAngleMeasure (n+1) hβ
  exact (integrable_const ‖F‖).mono'
    (F.continuous.measurable.comp (measurable_relativeCount n u v i)).aestronglyMeasurable
    (ae_of_all _ fun θ => F.norm_coe_le_norm _)

/-- Exact finite count law: the full-rank periodic reduced Palm process,
with the retained-rank endpoint correction, equals the actual anchored ensemble. -/
theorem integral_periodicPalm_retained_count_eq (n : ℕ) (hn : 0 < n)
    {β : ℝ} (hβ : 0 < β) (u v : ℝ) (hu : 0 < u)
    (hv : 2*v < (n:ℝ)*(2*Real.pi)) (F : ℝ →ᵇ ℝ) :
    (∫ γ, F ((γ.count
      (Ioc (((n+1:ℕ):ℝ)/(n:ℝ)*(u/(2*Real.pi)))
        (((n+1:ℕ):ℝ)/(n:ℝ)*(v/(2*Real.pi)))) : ℝ))
      ∂SineBetaDLR.reducedPalmMeasure
        (SineBetaDLR.periodicCircularProcess β hβ (n+1) (by omega))) =
      ∫ ψ, F (realCount u v (anchoredRawConfiguration n ψ)) ∂anchoredMeasure n β := by
  let B := Ioc (((n+1:ℕ):ℝ)/(n:ℝ)*(u/(2*Real.pi)))
    (((n+1:ℕ):ℝ)/(n:ℝ)*(v/(2*Real.pi)))
  let T : SineBetaDLR.Configuration → ℝ := fun γ => F ((γ.count B : ℕ):ℝ)
  have hT : Measurable T := F.continuous.measurable.comp
    (measurable_from_nat.comp (SineBetaDLR.Configuration.measurable_count measurableSet_Ioc))
  have hTb : Bornology.IsBounded (range T) := F.isBounded_range.subset (range_comp_subset_range _ _)
  rw [SineBetaDLR.integral_periodicCircular_reducedPalm hβ (n+1) (by omega) hT hTb]
  have hS : Measurable (fun θ => ∑ i : Fin (n+1), T (SineBetaDLR.circularPalmRoot (n+1) (by omega) i θ)) :=
    Finset.measurable_sum _ fun i _ => hT.comp (SineBetaDLR.measurable_circularPalmRoot _ _ i)
  rw [SineBetaDLR.circularAngleLaw,integral_map
    (SineBetaDLR.measurable_circularQuotientTuple (n+1)).aemeasurable hS.aestronglyMeasurable,
    ← circularAngleMeasure_eq_labelledCircularLaw]
  have hEq : (∫ θ, ∑ i : Fin (n+1), T (SineBetaDLR.circularPalmRoot (n+1) (by omega) i
        (SineBetaDLR.circularQuotientTuple (n+1) θ)) ∂circularAngleMeasure (n+1) β) =
      ∫ θ, ∑ i : Fin (n+1), F (relativeCount n u v i θ) ∂circularAngleMeasure (n+1) β := by
    apply integral_congr_ae
    have hmem : ∀ᵐ θ ∂circularAngleMeasure (n+1) β, ∀ j, θ j ∈ Ico (-Real.pi) Real.pi := by
      rw [circularAngleMeasure_eq_labelledCircularLaw]
      exact SineBetaDLR.ae_labelledCircularLaw_mem β (n+1)
    filter_upwards [hmem] with θ hθ
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg F
    exact circularPalmRoot_retained_count n hn θ hθ i u v hu hv
  rw [hEq,integral_finsetSum _ (fun i _ => integrable_relativeCount_test n hβ u v F i)]
  simp only [integral_relativeCount_same n hβ u v F,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity),one_mul]
  have hz (θ : Fin (n+1) → ℝ) : relativeCount n u v 0 θ =
      ∑ j : Fin n, (Ioc u v).indicator (fun _ => (1:ℝ))
        ((n:ℝ)*relativeAngle (θ 0) (θ j.succ)) := by
    unfold relativeCount
    rw [Fin.sum_univ_succ,relativeAngle_self,mul_zero,
      indicator_of_notMem (show (0:ℝ) ∉ Ioc u v from fun h => (not_lt_of_gt hu) h.1),zero_add]
  simp_rw [hz]
  rw [integral_tagged_retained_count n hβ u v F]
  apply integral_congr_ae
  exact (anchoredMeasure_ae_injective n hβ).mono fun ψ hψ =>
    congrArg F (realCount_anchoredRawConfiguration hψ u v).symm

/-- The finite law equality applies eventually to every fixed positive interval,
with one common rank threshold for all bounded continuous numerical tests. -/
theorem eventually_anchored_count_eq_periodicPalm
    {β : ℝ} (hβ : 0 < β) (u v : ℝ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ F : ℝ →ᵇ ℝ,
      (∫ ψ, F (realCount u v (anchoredRawConfiguration n ψ)) ∂anchoredMeasure n β) =
      ∫ γ, F ((γ.count
        (Ioc (((n+1:ℕ):ℝ)/(n:ℝ)*(u/(2*Real.pi)))
          (((n+1:ℕ):ℝ)/(n:ℝ)*(v/(2*Real.pi)))) : ℝ))
        ∂SineBetaDLR.reducedPalmMeasure
          (SineBetaDLR.periodicCircularProcess β hβ (n+1) (by omega)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*(2*Real.pi)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const Real.two_pi_pos
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_gt_atTop (2*v))] with n hn hv
  intro F
  exact (integral_periodicPalm_retained_count_eq n (by omega) hβ u v hu hv F).symm

end SineBetaBKT.DLRReuse
