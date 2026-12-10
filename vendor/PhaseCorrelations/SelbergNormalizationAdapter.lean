module
public import ChamberAdapter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
open SineBetaBKT.Selberg SineBetaBKT.Selberg.Corners
namespace SelbergReceiving

lemma selbergConstant_as_product {m : ℕ} (hm : 0 < m) :
    CBetaE.selbergConstant (2*m) (1/(m : ℝ)) (1/(m : ℝ)) (1/(m : ℝ)) =
      ∏ j ∈ Finset.range (2*m),
        Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))^3 /
          (Real.Gamma (1/(m : ℝ))*Real.Gamma (2+((j+1 : ℕ) : ℝ)/(m : ℝ))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he₁ (j : ℕ) : 1/(m : ℝ)+(j : ℝ)*(1/(m : ℝ))=((j+1 : ℕ) : ℝ)/(m : ℝ) := by
    push_cast
    ring
  have he₂ (j : ℕ) : ((j : ℝ)+1)*(1/(m : ℝ))=((j+1 : ℕ) : ℝ)/(m : ℝ) := by
    push_cast
    ring
  have he₃ (j : ℕ) : 1/(m : ℝ)+1/(m : ℝ)+(((2*m : ℕ) : ℝ)+(j : ℝ)-1)*(1/(m : ℝ)) =
      2+((j+1 : ℕ) : ℝ)/(m : ℝ) := by
    push_cast
    field_simp
    ring
  unfold CBetaE.selbergConstant
  simp_rw [he₁,he₂,he₃]
  rw [Fin.prod_univ_eq_prod_range (fun j => Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))*
      Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))) (2*m),
    Fin.prod_univ_eq_prod_range (fun j => Real.Gamma (((j+1 : ℕ) : ℝ)/(m : ℝ))) (2*m),
    Fin.prod_univ_eq_prod_range (fun j => Real.Gamma (2+((j+1 : ℕ) : ℝ)/(m : ℝ))) (2*m)]
  simp_rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_range,Finset.prod_pow]
  ring

/-- The imported ordered constant uses Gamma(c), while the ordinary Selberg
product uses Gamma(1+c); the conversion contributes exactly (2m)!. -/
lemma gammaProduct_eq_factorial_selbergConstant {m : ℕ} (hm : 0 < m) :
    selbergGammaProduct m = ((2*m).factorial : ℝ)*
      CBetaE.selbergConstant (2*m) (1/(m : ℝ)) (1/(m : ℝ)) (1/(m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc : 0 < 1/(m : ℝ) := by positivity
  have hG : Real.Gamma (1/(m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  rw [selbergConstant_as_product hm]
  have hfact : ((2*m).factorial : ℝ) = ∏ j ∈ Finset.range (2*m), ((j+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_eq_prod_range_add_one (2*m)
  rw [hfact,← Finset.prod_mul_distrib]
  unfold selbergGammaProduct
  apply Finset.prod_congr rfl
  intro j _
  have hq : 0 < ((j+1 : ℕ) : ℝ)/(m : ℝ) := by positivity
  have he : 1+((j+1 : ℕ) : ℝ)/(m : ℝ) = ((j+1 : ℕ) : ℝ)/(m : ℝ)+1 := by ring
  have hec : 1+1/(m : ℝ) = 1/(m : ℝ)+1 := by ring
  rw [he,hec,Real.Gamma_add_one hq.ne',Real.Gamma_add_one hc.ne']
  field_simp

lemma cube_eq_openUnitCube (m : ℕ) : cube (2*m)=openUnitCube m := by
  ext u
  simp only [cube,Set.mem_ofPred_eq,mem_openUnitCube,Set.mem_Ioo]

lemma differenceProduct_eq_vandermonde (m : ℕ) (u : EvenCoordinates m) :
    differenceProduct m u=(CBetaE.absoluteVandermonde u)^differenceExponent m := by
  rw [CBetaE.absoluteVandermonde_rpow]
  unfold differenceProduct
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.prod_filter _ _

lemma selbergKernel_eq_evenWeight {m : ℕ} (u : EvenCoordinates m)
    (hu : u ∈ openUnitCube m) :
    CBetaE.selbergKernel (1/(m : ℝ)) (1/(m : ℝ)) (1/(m : ℝ)) u = ENNReal.ofReal (evenWeight m u) := by
  have hb : CBetaE.selbergEndpointProduct (1/(m : ℝ)) (1/(m : ℝ)) u=betaProduct m u := by
    unfold CBetaE.selbergEndpointProduct betaProduct betaFactor betaExponent
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.mul_rpow (mem_openUnitCube.mp hu i).1.le (sub_nonneg.mpr (mem_openUnitCube.mp hu i).2.le)]
  unfold CBetaE.selbergKernel evenWeight
  rw [Set.indicator_of_mem hu,hb]
  have he : 2*(1/(m : ℝ))=differenceExponent m := by unfold differenceExponent; ring
  rw [he,← differenceProduct_eq_vandermonde]
  congr 1
  ring

lemma indicator_kernel_eq_evenWeight (m : ℕ) :
    (cube (2*m)).indicator (CBetaE.selbergKernel (1/(m : ℝ)) (1/(m : ℝ)) (1/(m : ℝ))) =
      fun u => ENNReal.ofReal (evenWeight m u) := by
  rw [cube_eq_openUnitCube]
  funext u
  by_cases hu : u ∈ openUnitCube m
  · rw [Set.indicator_of_mem hu]
    exact selbergKernel_eq_evenWeight u hu
  · rw [Set.indicator_of_notMem hu]
    simp only [evenWeight,Set.indicator_of_notMem hu,ENNReal.ofReal_zero]

/-- Exact ordinary-cube Selberg evaluation for the actual BKT weight. -/
theorem normalization_eq_selbergGammaProduct {m : ℕ} (hm : 0 < m) :
    normalization m=selbergGammaProduct m := by
  have hi := ofReal_integral_eq_lintegral_ofReal (integrable_evenWeight hm)
    (Filter.Eventually.of_forall (evenWeight_nonneg m))
  have hμ : productVolume m=(volume : Measure (EvenCoordinates m)) := by
    simp only [productVolume,volume_pi]
  change ENNReal.ofReal (normalization m)=_ at hi
  rw [hμ,← indicator_kernel_eq_evenWeight,lintegral_indicator (cube_measurableSet (2*m)),
    cube_selberg_integral (2*m) (1/(m : ℝ)) (1/(m : ℝ)) (1/(m : ℝ))
      (by positivity) (by positivity) (by positivity)] at hi
  have hf : ((2*m).factorial : ℝ≥0∞)*ENNReal.ofReal
      (CBetaE.selbergConstant (2*m) (1/(m : ℝ)) (1/(m : ℝ)) (1/(m : ℝ))) =
      ENNReal.ofReal (selbergGammaProduct m) := by
    rw [gammaProduct_eq_factorial_selbergConstant hm,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  rw [hf] at hi
  have hh := congrArg ENNReal.toReal hi
  simpa only [ENNReal.toReal_ofReal (normalization_pos hm).le,
    ENNReal.toReal_ofReal (selbergGammaProduct_pos hm).le] using hh

/-- The previously explicit classical evaluation input is discharged by the
actual reused Dixon-Anderson/Selberg proof and the receiving cube adapter. -/
theorem hasClassicalSelbergEvaluation : HasClassicalSelbergEvaluation := by
  intro m hm
  exact normalization_eq_selbergGammaProduct (by omega)

theorem forresterLeadingTerm_of_corners (hcorners : HasEndpointCornerExpansion) :
    SineBetaBKT.HasForresterEvenLeadingTerm evenProfile :=
  forresterLeadingTerm_of_selberg_and_corners hasClassicalSelbergEvaluation hcorners

end SelbergReceiving
