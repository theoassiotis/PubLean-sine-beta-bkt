module

public import CircularLawAdapter
public import SimpleConfigurationAdapter
public import SineBetaBKT.ConfigurationFactorialTests
public import SineBetaDLR.ConfigurationVague

/-! An actual almost-sure circular coupling transfers to the BKT
simple configuration space. The original weak convergence is used on
the full event where every row and the limit are simple. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported Topology

namespace SineBetaBKT.DLRReuse

local instance : TopologicalSpace SineBetaDLR.Configuration :=
  SineBetaDLR.Configuration.vagueTopology

def emptySimple : SimpleConfiguration :=
  ⟨SineBetaDLR.Configuration.ofTuple (n := 0) Fin.elim0,
    SineBetaDLR.ofTuple_simple_of_injective _ (Function.injective_of_subsingleton _)⟩

def simpleVersion (γ : SineBetaDLR.Configuration) : SimpleConfiguration := by
  classical
  exact if h : γ.Simple then ⟨γ,h⟩ else emptySimple

private theorem simpleVersion_val {γ : SineBetaDLR.Configuration} (hγ : γ.Simple) :
    (simpleVersion γ).val = γ := by simp [simpleVersion,hγ]

private theorem measurable_simpleVersion : Measurable simpleVersion := by
  classical
  exact Measurable.dite measurable_id measurable_const SineBetaDLR.Configuration.measurableSet_simple


 
def fromDLR (γ : SineBetaDLR.Configuration) : Configuration :=
  toBKT (simpleVersion γ)

theorem measurable_fromDLR : Measurable fromDLR := measurable_toBKT.comp measurable_simpleVersion

private theorem fromDLR_ofTuple {N : ℕ} (t : Fin N → ℝ) (ht : Function.Injective t) :
    (fromDLR (SineBetaDLR.Configuration.ofTuple t)).val = Set.range t := by
  rw [fromDLR, simpleVersion, dite_eq_left (SineBetaDLR.ofTuple_simple_of_injective t ht)]
  exact toBKT_ofTuple t ht

private theorem fromDLR_circularConfiguration_ae (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    (fun θ : Fin N → ℝ => fromDLR (SineBetaDLR.Configuration.ofTuple
      (fun j => ((N:ℝ)/(2*Real.pi))*θ j))) =ᵐ[circularAngleMeasure N β] circularConfiguration N := by
  filter_upwards [circularAngleMeasure_ae_injective N hβ] with θ hθ
  let x : Fin N → ℝ := fun j => ((N:ℝ)/(2*Real.pi))*θ j
  have hx : Function.Injective x := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Function.injective_of_subsingleton _
    · intro i j hij
      exact hθ (mul_left_cancel₀ (div_ne_zero (Nat.cast_ne_zero.mpr hN.ne') Real.two_pi_pos.ne') hij)
  apply Subtype.ext
  rw [fromDLR_ofTuple x hx]
  change Set.range x = Set.range (fun j : Fin N => (N:ℝ)*θ j/(2*Real.pi))
  congr 1
  funext j
  dsimp [x]
  ring

private theorem integral_coupled_row_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N : ℕ) {β : ℝ} (hβ : 0 < β) (row : Ω → SineBetaDLR.Configuration)
    (hm : Measurable row) (hLaw : μ.map row = SineBetaDLR.circularConfigurationLaw β N)
    (F : Configuration →ᵇ ℝ) :
    (∫ θ, F (circularConfiguration N θ) ∂circularAngleMeasure N β) =
      ∫ a, F (fromDLR (row a)) ∂μ := by
  let G := F ∘ fromDLR
  have hG : Measurable G := F.continuous.measurable.comp measurable_fromDLR
  let T := fun θ : Fin N → ℝ =>
    SineBetaDLR.Configuration.ofTuple (fun j => ((N:ℝ)/(2*Real.pi))*θ j)
  have hT : Measurable T := (SineBetaDLR.Configuration.measurable_ofTuple N).comp
    (Measurable.of_eval fun _ => (measurable_pi_apply _).const_mul _)
  change _ = ∫ a, G (row a) ∂μ
  rw [← integral_map hm.aemeasurable hG.aestronglyMeasurable, hLaw]
  change (∫ θ, F (circularConfiguration N θ) ∂circularAngleMeasure N β) =
    ∫ γ, G γ ∂(SineBetaDLR.labelledCircularLaw β N).map T
  rw [← circularAngleMeasure_eq_labelledCircularLaw N β,
    integral_map hT.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  exact (fromDLR_circularConfiguration_ae N hβ).symm.mono
    (fun _ h => congrArg F h)


 
theorem isSineBeta_of_coupled_simple_source {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 < β)
    (row : ℕ → Ω → SineBetaDLR.Configuration) (bulk : Ω → SineBetaDLR.Configuration)
    (hm : ∀ N, Measurable (row N)) (hb : Measurable bulk)
    (hLaw : ∀ N, μ.map (row N) = SineBetaDLR.circularConfigurationLaw β N)
    (hSimple : ∀ᵐ a ∂μ, (bulk a).Simple)
    (hLimit : ∀ᵐ a ∂μ, Tendsto (fun N => row N a) atTop (𝓝 (bulk a))) :
    IsSineBeta β (μ.map (fromDLR ∘ bulk)) := by
  let X := fromDLR ∘ bulk
  have hX := measurable_fromDLR.comp hb
  have hP : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr
    inferInstance
  have hfiniteSimple (N : ℕ) :
      ∀ᵐ a ∂μ, (row N a).Simple := by
    apply ae_of_ae_map (hm N).aemeasurable
    rw [hLaw]
    exact SineBetaDLR.ae_circularConfigurationLaw_simple β N
  have hConverge : ∀ᵐ a ∂μ, Tendsto (fun N => fromDLR (row N a))
      atTop (𝓝 (X a)) := by
    filter_upwards [hSimple,ae_all_iff.mpr hfiniteSimple,hLimit] with a hbulk hrow h
    have ht : Tendsto (fun N => simpleVersion (row N a))
        atTop (𝓝 (simpleVersion (bulk a))) := by
      apply tendsto_subtype_rng.mpr
      simpa only [simpleVersion_val hbulk, simpleVersion_val (hrow _)] using h
    exact continuous_toBKT.continuousAt.tendsto.comp ht
  refine ⟨hP,fun F => ⟨fun N => integrable_boundedContinuous_circularConfiguration N hβ F,?_⟩⟩
  simp_rw [fun N => integral_coupled_row_eq N hβ (row N) (hm N) (hLaw N) F]
  rw [integral_map hX.aemeasurable F.continuous.aestronglyMeasurable]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
  · exact Eventually.of_forall (fun N =>
      (F.continuous.measurable.comp (measurable_fromDLR.comp (hm N))).aestronglyMeasurable)
  · exact Eventually.of_forall (fun N => ae_of_all _ (fun _ => F.norm_coe_le_norm _))
  · exact integrable_const _
  · exact hConverge.mono (fun _ h => F.continuous.continuousAt.tendsto.comp h)


 
theorem hasUnitIntensity_of_dlr_probes {Q : Measure SineBetaDLR.Configuration}
    (hSimple : ∀ᵐ γ ∂Q, γ.Simple)
    (hProbe : ∀ f : ℝ →C_c ℝ, Integrable (fun γ => ∫ x, f x ∂γ.measure) Q ∧
      (∫ γ, ∫ x, f x ∂γ.measure ∂Q) = ∫ x : ℝ, f x) :
    HasUnitIntensity (Q.map fromDLR) := by
  intro f _
  have he : pointSum f ∘ fromDLR =ᵐ[Q] fun γ => ∫ x, f x ∂γ.measure := by
    filter_upwards [hSimple] with γ hγ
    change pointSum f (fromDLR γ) = _
    rw [fromDLR, simpleVersion, dite_eq_left hγ]
    exact (integral_eq_pointSum_toBKT ⟨γ,hγ⟩ f).symm
  have hm := (continuous_pointSum f).aestronglyMeasurable (μ := Q.map fromDLR)
  refine ⟨(integrable_map_measure hm measurable_fromDLR.aemeasurable).mpr
    ((hProbe f).1.congr he.symm),?_⟩
  rw [integral_map measurable_fromDLR.aemeasurable hm]
  exact (integral_congr_ae he).trans (hProbe f).2

end SineBetaBKT.DLRReuse
