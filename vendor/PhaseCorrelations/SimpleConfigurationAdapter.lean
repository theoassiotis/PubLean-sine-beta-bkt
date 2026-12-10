module

public import SineBetaBKT.Statements
public import SineBetaDLR.ConfigurationBorel
public import SineBetaDLR.ConfigurationSimple
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure



 

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped BigOperators CompactlySupported ENNReal Topology
namespace SineBetaBKT.DLRReuse

abbrev SimpleConfiguration := {γ : SineBetaDLR.Configuration // γ.Simple}

local instance dlrTopology : TopologicalSpace SineBetaDLR.Configuration :=
  SineBetaDLR.Configuration.vagueTopology

/-- Natural local mass bounds imply local finiteness of the atom support,
including configurations with multiplicities. -/
lemma finite_support_inter_compact (γ : SineBetaDLR.Configuration) (K : Set ℝ)
    (hK : IsCompact K) : (γ.measure.support ∩ K).Finite := by
  classical
  obtain ⟨n,hn⟩ := γ.naturalMass K hK.isClosed.measurableSet hK.isBounded
  by_contra hf
  obtain ⟨X,hX,hcard⟩ := Set.Infinite.exists_subset_card_eq hf (n+1)
  have hle : (X.card : ℝ≥0∞) ≤ γ.measure (X : Set ℝ) := by
    rw [← sum_measure_singleton]
    simpa using Finset.sum_le_sum (fun x hx =>
      γ.one_le_measure_singleton_of_mem_support (hX hx).1)
  have hbound := hle.trans (measure_mono (fun x hx => (hX hx).2))
  rw [hn,hcard] at hbound
  have : n+1 ≤ n := by exact_mod_cast hbound
  omega

/-- Forget multiplicities on the simple subtype, preserving exactly the
support of its locally finite counting measure. -/
def toBKT (γ : SimpleConfiguration) : SineBetaBKT.Configuration :=
  ⟨γ.val.measure.support,finite_support_inter_compact γ.val⟩

lemma countable_BKT_carrier (c : SineBetaBKT.Configuration) : c.val.Countable := by
  have he : c.val=⋃ n : ℕ, c.val ∩ Icc (-(n : ℝ)) (n : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨n,hx,abs_le.mp hn.le⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact hn.1
  rw [he]
  exact countable_iUnion (fun n => (c.property _ isCompact_Icc).countable)

lemma simple_measure_singleton_of_mem_support (γ : SimpleConfiguration) {x : ℝ}
    (hx : x ∈ γ.val.measure.support) : γ.val.measure {x}=1 :=
  le_antisymm (γ.property x) (γ.val.one_le_measure_singleton_of_mem_support hx)

/-- The actual DLR measure integral equals the actual BKT compact point sum.
Simplicity supplies singleton masses one; no tuple/generic-position premise
is retained. -/
theorem integral_eq_pointSum_toBKT (γ : SimpleConfiguration) (f : ℝ →C_c ℝ) :
    (∫ x, f x ∂γ.val.measure)=SineBetaBKT.pointSum f (toBKT γ) := by
  have hCount : γ.val.measure.support.Countable := countable_BKT_carrier (toBKT γ)
  have hI : Integrable f γ.val.measure :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hrestrict : γ.val.measure.restrict γ.val.measure.support=γ.val.measure :=
    Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae
  calc
    _ = ∫ x in γ.val.measure.support, f x ∂γ.val.measure := by rw [hrestrict]
    _ = ∑' x : γ.val.measure.support, γ.val.measure.real {(x : ℝ)} • f x :=
      setIntegral_countable f hCount hI.integrableOn
    _ = _ := by
      unfold SineBetaBKT.pointSum
      apply tsum_congr
      intro x
      rw [measureReal_def,simple_measure_singleton_of_mem_support γ x.property,
        ENNReal.toReal_one,one_smul]

/-- Continuity from the inherited DLR vague topology to the exact BKT vague
topology. In particular it applies to coupled simple configurations. -/
theorem continuous_toBKT : Continuous toBKT := by
  change @Continuous SimpleConfiguration SineBetaBKT.Configuration _
    (⨅ f : ℝ →C_c ℝ, TopologicalSpace.induced (SineBetaBKT.pointSum f) inferInstance) toBKT
  rw [continuous_iInf_rng]
  intro f
  apply continuous_induced_rng.mpr
  have he : SineBetaBKT.pointSum f ∘ toBKT = fun γ : SimpleConfiguration => ∫ x, f x ∂γ.val.measure := by
    funext γ
    exact (integral_eq_pointSum_toBKT γ f).symm
  rw [he]
  exact (SineBetaDLR.Configuration.continuous_integral_test f f.continuous f.hasCompactSupport).comp
    continuous_subtype_val

/-- The evaluation sigma-field on DLR configurations is the Borel sigma-field
of its vague topology, so the continuous simple-subtype map is measurable. -/
theorem measurable_toBKT : Measurable toBKT :=
  continuous_toBKT.measurable

/-- At distinct finite labels, the adapter returns precisely their set. -/
theorem toBKT_ofTuple {n : ℕ} (u : Fin n → ℝ) (hu : Function.Injective u) :
    (toBKT ⟨SineBetaDLR.Configuration.ofTuple u,SineBetaDLR.ofTuple_simple_of_injective u hu⟩).val=
      Set.range u := by
  classical
  ext x
  change x ∈ (SineBetaDLR.Configuration.ofTuple u).measure.support ↔ x ∈ Set.range u
  constructor
  · intro hx
    by_contra hn
    have hne : ∀ i, u i ≠ x := by
      intro i hi
      exact hn ⟨i,hi⟩
    have hz : (SineBetaDLR.Configuration.ofTuple u).measure {x}=0 := by
      simp [SineBetaDLR.Configuration.ofTuple,Measure.finsetSum_apply,hne]
    have hh := (SineBetaDLR.Configuration.ofTuple u).one_le_measure_singleton_of_mem_support hx
    simp [hz] at hh
  · rintro ⟨i,rfl⟩
    apply (Measure.mem_support_iff_forall (u i)).mpr
    intro U hU
    have hm : (SineBetaDLR.Configuration.ofTuple u).measure {u i}=1 := by
      simp [SineBetaDLR.Configuration.ofTuple,Measure.finsetSum_apply,Pi.single_apply,hu.eq_iff]
    have hs : {u i} ⊆ U := singleton_subset_iff.mpr (mem_of_mem_nhds hU)
    have hp : 0 < (SineBetaDLR.Configuration.ofTuple u).measure {u i} := by
      rw [hm]
      exact zero_lt_one
    exact hp.trans_le (measure_mono hs)

end SineBetaBKT.DLRReuse
