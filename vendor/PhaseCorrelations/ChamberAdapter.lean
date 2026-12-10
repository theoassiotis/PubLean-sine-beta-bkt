module
public import CBetaE.SelbergIntegral
public import SineBetaBKT.SelbergCornerNormalization
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WellFounded

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SelbergReceiving

lemma exists_sorted_perm {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), StrictAnti (fun i => x (σ i)) := by
  classical
  let s : Finset (OrderDual ℝ) := Finset.univ.image x
  have hs : s.card=n := by simpa [s] using Finset.card_image_of_injective Finset.univ hx
  let e : Fin n ≃ s := Equiv.ofBijective (fun i => ⟨x i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩) (by
    constructor
    · intro i j hij
      exact hx (congrArg Subtype.val hij)
    · intro y
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i,Subtype.ext hi⟩)
  let σ : Equiv.Perm (Fin n) := (s.orderIsoOfFin hs).toEquiv.trans e.symm
  refine ⟨σ,?_⟩
  have he (i : Fin n) : x (σ i) = ((s.orderIsoOfFin hs i : s) : OrderDual ℝ) := by
    exact congrArg Subtype.val (e.apply_symm_apply (s.orderIsoOfFin hs i))
  intro i j hij
  change x (σ j)<x (σ i)
  rw [he i,he j]
  exact (s.orderIsoOfFin hs).strictMono hij

lemma sorted_perm_unique {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (σ τ : Equiv.Perm (Fin n)) (hσ : StrictAnti (fun i => x (σ i)))
    (hτ : StrictAnti (fun i => x (τ i))) : σ=τ := by
  have he : (fun i => x (σ i)) = fun i => x (τ i) :=
    (hσ.range_inj_of_wellFoundedLT hτ).mp (by
      ext y
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨τ.symm (σ i),by simpa using hi⟩
      · rintro ⟨i,hi⟩
        exact ⟨σ.symm (τ i),by simpa using hi⟩)
  apply Equiv.ext
  intro i
  exact hx (congrFun he i)

def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

lemma perm_chamber_sum {n : ℕ} (w : (Fin n → ℝ) → ℝ≥0∞)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, w (fun i => x (σ i))=w x)
    (hcollision : ∀ x, ¬Function.Injective x → w x=0) (x : Fin n → ℝ) :
    (cube n).indicator w x =
      ∑ σ : Equiv.Perm (Fin n), (CBetaE.orderedUnitRegion n).indicator w (fun i => x (σ i)) := by
  classical
  by_cases hc : x ∈ cube n
  · by_cases hx : Function.Injective x
    · obtain ⟨σ,hσ⟩ := exists_sorted_perm x hx
      rw [indicator_of_mem hc]
      symm
      calc
        _ = (CBetaE.orderedUnitRegion n).indicator w (fun i => x (σ i)) := by
          apply Finset.sum_eq_single σ
          · intro τ _ hτσ
            apply indicator_of_notMem
            intro ht
            exact hτσ (sorted_perm_unique x hx τ σ ht.1 hσ)
          · simp
        _ = w x := by
          rw [indicator_of_mem (show (fun i => x (σ i)) ∈ CBetaE.orderedUnitRegion n from
            ⟨hσ,fun i => hc (σ i)⟩)]
          exact hsym σ x
    · rw [indicator_of_mem hc,hcollision x hx]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      apply indicator_of_notMem
      intro ht
      apply hx
      intro i j hij
      have hh : σ.symm i=σ.symm j := ht.1.injective (by simpa using hij)
      exact σ.symm.injective hh
  · rw [indicator_of_notMem hc]
    symm
    apply Finset.sum_eq_zero
    intro σ _
    apply indicator_of_notMem
    intro ht
    apply hc
    intro i
    simpa using ht.2 (σ.symm i)

lemma cube_measurableSet (n : ℕ) : MeasurableSet (cube n) := by
  have he : cube n = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp [cube]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_Ioo.preimage (measurable_pi_apply i))

lemma lintegral_permute {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (σ : Equiv.Perm (Fin n)) :
    (∫⁻ x : Fin n → ℝ, f (fun i => x (σ i))) = ∫⁻ x : Fin n → ℝ, f x := by
  have hh := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm).lintegral_comp hf
  refine (lintegral_congr (fun x => ?_)).trans hh
  congr 1
  funext i
  change x (σ i) = Equiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm x i
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ.symm x (σ i)).symm

/-- Permutation decomposition of a symmetric collision-vanishing integrand.
There is no null-diagonal premise. -/
lemma cube_lintegral_eq_factorial {n : ℕ} (w : (Fin n → ℝ) → ℝ≥0∞) (hw : Measurable w)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, w (fun i => x (σ i))=w x)
    (hcollision : ∀ x, ¬Function.Injective x → w x=0) :
    (∫⁻ x in cube n, w x) = (n.factorial : ℝ≥0∞)*
      ∫⁻ x in CBetaE.orderedUnitRegion n, w x := by
  classical
  have hm := hw.indicator (CBetaE.isOpen_orderedUnitRegion n).measurableSet
  rw [← lintegral_indicator (cube_measurableSet n)]
  simp_rw [perm_chamber_sum w hsym hcollision]
  rw [lintegral_finsetSum Finset.univ (f := fun (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) =>
    (CBetaE.orderedUnitRegion n).indicator w (fun i => x (σ i)))
    (fun σ _ => hm.comp (show Measurable (fun x : Fin n → ℝ => fun i => x (σ i)) by fun_prop))]
  simp_rw [lintegral_permute _ hm]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [lintegral_indicator (CBetaE.isOpen_orderedUnitRegion n).measurableSet]

lemma absoluteVandermonde_permute {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    CBetaE.absoluteVandermonde (fun i => x (σ i)) = CBetaE.absoluteVandermonde x := by
  rw [← CBetaE.abs_det_vandermonde,← CBetaE.abs_det_vandermonde]
  exact Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) (Matrix.vandermonde x)

lemma selbergKernel_permute {n : ℕ} (a b c : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    CBetaE.selbergKernel a b c (fun i => x (σ i)) = CBetaE.selbergKernel a b c x := by
  unfold CBetaE.selbergKernel CBetaE.selbergEndpointProduct
  rw [absoluteVandermonde_permute]
  congr 2
  exact Fintype.prod_equiv σ _ _ (fun i => rfl)

lemma absoluteVandermonde_zero_of_collision {n : ℕ} (x : Fin n → ℝ)
    (hx : ¬Function.Injective x) : CBetaE.absoluteVandermonde x=0 := by
  classical
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hx
  unfold CBetaE.absoluteVandermonde
  rcases lt_or_gt_of_ne hne with h | h
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [h,hij]
  · apply Finset.prod_eq_zero (Finset.mem_univ j)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [h,hij.symm]

lemma selbergKernel_zero_of_collision {n : ℕ} (a b : ℝ) {c : ℝ} (hc : 0 < c)
    (x : Fin n → ℝ) (hx : ¬Function.Injective x) : CBetaE.selbergKernel a b c x=0 := by
  unfold CBetaE.selbergKernel
  rw [absoluteVandermonde_zero_of_collision x hx,Real.zero_rpow (by positivity : 2*c ≠ 0),zero_mul,ENNReal.ofReal_zero]

/-- The actual classical Selberg integral on the full unit cube, deduced
from the imported ordered theorem and the checked permutation decomposition. -/
theorem cube_selberg_integral (n : ℕ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫⁻ x in cube n, CBetaE.selbergKernel a b c x) =
      (n.factorial : ℝ≥0∞)*ENNReal.ofReal (CBetaE.selbergConstant n a b c) := by
  rw [cube_lintegral_eq_factorial _ (by unfold CBetaE.selbergKernel CBetaE.absoluteVandermonde CBetaE.selbergEndpointProduct; fun_prop)
    (fun σ x => selbergKernel_permute a b c x σ) (selbergKernel_zero_of_collision a b hc)]
  change (n.factorial : ℝ≥0∞)*CBetaE.orderedSelbergIntegral n a b c = _
  rw [CBetaE.orderedSelbergIntegral_eq n a b c ha hb hc]

end SelbergReceiving
