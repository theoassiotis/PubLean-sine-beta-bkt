module

public import SelbergNormalizationAdapter
public import SineBetaBKT.ForresterEndpointReduction
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Intervals

/-! Derive the endpoint Laguerre mass from the checked ordinary Selberg
integral by rescaling a large second beta parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
open SineBetaBKT.Selberg.Corners

namespace SelbergReceiving

private def differences {n : ℕ} (γ : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^γ

private def unitBetaWeight {n : ℕ} (α b c : ℝ) : (Fin n → ℝ) → ℝ :=
  (cube n).indicator (fun u => (∏ i, (u i)^(α-1)*(1-u i)^(b-1)) * differences (2*c) u)

private theorem cube_eq_pi (n : ℕ) : cube n = Set.univ.pi (fun _ => Ioo (0:ℝ) 1) := by
  ext u
  simp [cube]

private theorem differences_eq_vandermonde {n : ℕ} (γ : ℝ) (u : Fin n → ℝ) :
    differences γ u = CBetaE.absoluteVandermonde u ^ γ := by
  unfold differences CBetaE.absoluteVandermonde
  have hp (i j : Fin n) : 0 ≤ if i < j then |u i-u j| else 1 := by
    split_ifs <;> positivity
  rw [← Real.finsetProd_rpow _ _ (fun i _ => Finset.prod_nonneg fun j _ => hp i j)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.finsetProd_rpow _ _ (fun j _ => hp i j), Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

private theorem cubeWeight_integral (n : ℕ) {α b c : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) :
    (∫ u, unitBetaWeight (n := n) α b c u) = (n.factorial : ℝ) * CBetaE.selbergConstant n α b c := by
  have hM : MeasurableSet (cube n) := by rw [cube_eq_pi]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  rw [unitBetaWeight, integral_indicator hM, integral_eq_lintegral_of_nonneg_ae]
  · have hker : (∫⁻ u in cube n, ENNReal.ofReal ((∏ i, (u i)^(α-1)*(1-u i)^(b-1)) * differences (2*c) u)) =
        ∫⁻ u in cube n, CBetaE.selbergKernel α b c u := by
      apply setLIntegral_congr_fun hM
      intro u _
      dsimp only
      rw [CBetaE.selbergKernel, CBetaE.selbergEndpointProduct, differences_eq_vandermonde, mul_comm]
    rw [hker, cube_selberg_integral n α b c hα hb hc, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (CBetaE.selbergConstant_pos n hα hb hc).le]
  · filter_upwards [ae_restrict_mem hM] with u hu
    have hp (i : Fin n) : 0 < u i ∧ u i < 1 := hu i
    exact mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hp i).1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr (hp i).2.le) _))
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
  · unfold differences
    fun_prop

private theorem upperCard_sum {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, ((Finset.univ.filter (i < ·)).card : ℝ))*2 = (n:ℝ)*((n:ℝ)-1) := by
  have hcard (i : Fin n) : (Finset.univ.filter (i < ·)).card = n-1-(i:ℕ) := by
    convert Fin.card_Ioi i using 1
    congr 1
    ext j
    simp
  have hsum (i : Fin n) : ((n-1-(i:ℕ) : ℕ):ℝ) = (n:ℝ)-1-(i:ℝ) := by
    have hi := i.isLt
    rw [Nat.cast_sub (by omega : (i:ℕ) ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  simp_rw [hcard, hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hh := Finset.sum_range_id_mul_two n
  have hh' := congrArg (fun t : ℕ => (t:ℝ)) hh
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hh'
  rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ)) n]
  linarith

private theorem differences_scale {n : ℕ} (hn : 0 < n) (c : ℝ) {R : ℝ} (hR : 0 < R)
    (u : Fin n → ℝ) :
    differences (2*c) u = R^((n:ℝ)*((n:ℝ)-1)*c) * differences (2*c) (R⁻¹ • u) := by
  have hp (i j : Fin n) : |u i-u j|^(2*c) =
      R^(2*c) * |(R⁻¹ • u) i-(R⁻¹ • u) j|^(2*c) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos hR]
    rw [Real.mul_rpow (inv_nonneg.mpr hR.le) (abs_nonneg _), Real.inv_rpow hR.le]
    have hne := (Real.rpow_pos_of_pos hR (2*c)).ne'
    field_simp
  calc
    _ = (∏ i : Fin n, (R^(2*c))^((Finset.univ.filter (i < ·)).card)) * differences (2*c) (R⁻¹ • u) := by
      have hrow (i : Fin n) : (∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^(2*c)) =
          (R^(2*c))^((Finset.univ.filter (i < ·)).card) *
            ∏ j ∈ Finset.univ.filter (i < ·), |(R⁻¹ • u) i-(R⁻¹ • u) j|^(2*c) := by
        simp_rw [hp, Finset.prod_mul_distrib, Finset.prod_const]
      exact (Finset.prod_congr rfl (fun i _ => hrow i)).trans Finset.prod_mul_distrib
    _ = _ := by
      congr 1
      simp_rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_comm (2*c), ← Real.rpow_sum_of_pos hR]
      congr 1
      rw [← Finset.sum_mul, show (∑ i : Fin n, ((Finset.univ.filter (i < ·)).card:ℝ))*(2*c) =
          ((∑ i : Fin n, ((Finset.univ.filter (i < ·)).card:ℝ))*2)*c by ring, upperCard_sum hn]

private theorem integral_scaled_eq {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (α c : ℝ) :
    (∫ u in positiveOrthant n,
      scaledBetaWeight α (2*c) (fun _ => 0) N u ∂laguerreProductVolume n) =
      (N:ℝ)^((n:ℝ)*(α+((n:ℝ)-1)*c)) * (∫ u, unitBetaWeight (n := n) α ((N:ℝ)+1) c u) := by
  have hR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let R : ℝ := N
  have hR' : 0 < R := hR
  let e : ℝ := (n:ℝ)*(α-1)+(n:ℝ)*((n:ℝ)-1)*c
  let G := unitBetaWeight (n := n) α (R+1) c
  have hs : (positiveOrthant n).indicator (scaledBetaWeight α (2*c) (fun _ => 0) N) =
      fun u => R^e * G (R⁻¹ • u) := by
    funext u
    have hpos : u ∈ positiveOrthant n ↔ ∀ i, 0 < u i := by simp [positiveOrthant]
    have hcube : R⁻¹ • u ∈ cube n ↔ (∀ i, 0 < u i ∧ u i < R) := by
      simp only [cube, mem_ofPred_eq, mem_Ioo, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul,
        div_pos_iff_of_pos_right hR', div_lt_one hR']
    by_cases hh : R⁻¹ • u ∈ cube n
    · have hu := hcube.mp hh
      rw [indicator_of_mem (hpos.mpr fun i => (hu i).1)]
      unfold G unitBetaWeight
      rw [indicator_of_mem hh, scaledBetaWeight]
      have hB (i : Fin n) : betaCutoff N 0 (u i) * (u i)^(α-1) =
          R^(α-1) * (((R⁻¹ • u) i)^(α-1)*(1-(R⁻¹ • u) i)^(R+1-1)) := by
        have hi : u i < (N:ℝ) := (hu i).2
        rw [betaCutoff, ite_eq_left hi, Real.rpow_zero, mul_one]
        simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, add_sub_cancel_right]
        rw [Real.rpow_natCast, Real.div_rpow (hu i).1.le hR.le]
        change (1-u i/R)^N * (u i)^(α-1) =
          R^(α-1) * ((u i)^(α-1)/R^(α-1) * (1-u i/R)^N)
        have hr := (Real.rpow_pos_of_pos hR' (α-1)).ne'
        field_simp [hr]
      simp_rw [hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |u i-u j|^(2*c)) = differences (2*c) u from rfl,
        differences_scale hn c hR, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_comm (α-1),
        Real.rpow_add hR]
      ring
    · unfold G unitBetaWeight
      rw [indicator_of_notMem hh, mul_zero]
      by_cases hu : u ∈ positiveOrthant n
      · rw [indicator_of_mem hu, scaledBetaWeight]
        obtain ⟨i, hi⟩ := not_forall.mp (mt hcube.mpr hh)
        have hni : ¬u i < (N:ℝ) := fun h => hi ⟨hpos.mp hu i, h⟩
        have hz : (∏ j, betaCutoff N 0 (u j)*(u j)^(α-1)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [betaCutoff, ite_eq_right hni, zero_mul]
        rw [hz, zero_mul]
      · rw [indicator_of_notMem hu]
  have hm : MeasurableSet (positiveOrthant n) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  rw [← integral_indicator hm, hs, integral_const_mul]
  change R^e * (∫ u, G (R⁻¹ • u)) = _
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hpower : R^e * R^n = R^((n:ℝ)*(α+((n:ℝ)-1)*c)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR']
    congr 1
    dsimp only [e]
    ring
  rw [Measure.integral_comp_inv_smul volume G R, hdim, abs_of_nonneg (pow_nonneg hR'.le _),
    smul_eq_mul, ← mul_assoc, hpower]

/-- Product arising as the rescaled Selberg mass at the Laguerre limit. -/
def laguerreGammaMass (n : ℕ) (α c : ℝ) : ℝ :=
  (n.factorial : ℝ) * ((∏ i : Fin n, Real.Gamma (α+(i:ℝ)*c)) *
    (∏ i : Fin n, Real.Gamma (((i:ℝ)+1)*c))) / Real.Gamma c^n

/-- The real Laguerre mass on the full positive orthant. -/
theorem laguerre_mass_eq {n : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ u in positiveOrthant n, laguerreWeight (n := n) α (2*c) u ∂laguerreProductVolume n) =
      laguerreGammaMass n α c := by
  by_cases hn : n = 0
  · subst n
    have he : positiveOrthant 0 = Set.univ := by ext u; simp [positiveOrthant]
    simp [he, laguerreWeight, laguerreProductVolume, measureReal_def, laguerreGammaMass]
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  let s : ℝ := α+((n:ℝ)-1)*c
  have hs : 0 < s := add_pos_of_pos_of_nonneg hα
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn0)) hc.le)
  let ratio (i : Fin n) (N : ℕ) := (N:ℝ)^s *
    (Real.Gamma ((N:ℝ)+(i:ℝ)*c+1) / Real.Gamma (s+((N:ℝ)+(i:ℝ)*c+1)))
  have hR : Tendsto (fun N : ℕ => ∏ i : Fin n, ratio i N) atTop (𝓝 (1:ℝ)) := by
    simpa using tendsto_finsetProd Finset.univ (fun i _ =>
      tendsto_scaled_gamma_ratio hs (mul_nonneg (Nat.cast_nonneg i.val) hc.le))
  apply tendsto_nhds_unique (integral_scaledBetaWeight_tendsto hα (by positivity : 0 ≤ 2*c)
    (by linarith : 2*c ≤ 2) (fun _ => 0) (by simp))
  have h := hR.const_mul (laguerreGammaMass n α c)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [integral_scaled_eq hn0 hN, cubeWeight_integral n hα (by positivity) hc]
  simp only [ratio, CBetaE.selbergConstant, laguerreGammaMass, Finset.prod_mul_distrib,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp : ((N:ℝ)^s)^n = (N:ℝ)^((n:ℝ)*(α+((n:ℝ)-1)*c)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNR.le, mul_comm]
  rw [hp]
  have hnum (i : Fin n) : (N:ℝ)+(i:ℝ)*c+1 = (N:ℝ)+1+(i:ℝ)*c := by ring
  have hden (i : Fin n) : s+((N:ℝ)+(i:ℝ)*c+1) = α+((N:ℝ)+1)+((n:ℝ)+(i:ℝ)-1)*c := by
    dsimp only [s]
    ring
  simp_rw [hden, hnum]
  ring

/-- At the even-coupling parameter, the full orthant mass is exactly the
Laguerre Gamma product used in the endpoint coefficients. -/
theorem laguerre_mass_even {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∫ u in positiveOrthant n,
      laguerreWeight (n := n) (1/(m:ℝ)) (2/(m:ℝ)) u ∂laguerreProductVolume n) =
      laguerreProduct m n := by
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hq : 0 < 1/(m:ℝ) := one_div_pos.mpr hmR
  have hq1 : 1/(m:ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hmR.le
  rw [show 2/(m:ℝ) = 2*(1/(m:ℝ)) by ring, laguerre_mass_eq hq hq hq1]
  let G (j : ℕ) := Real.Gamma (((j+1:ℕ):ℝ)/(m:ℝ))
  have hE (j : ℕ) : 1/(m:ℝ)+(j:ℝ)*(1/(m:ℝ)) = ((j+1:ℕ):ℝ)/(m:ℝ) := by
    push_cast
    ring
  have hJ (j : ℕ) : ((j:ℝ)+1)*(1/(m:ℝ)) = ((j+1:ℕ):ℝ)/(m:ℝ) := by
    push_cast
    ring
  have hterm (j : ℕ) : Real.Gamma (1+((j+1:ℕ):ℝ)/(m:ℝ))*G j/Real.Gamma (1+1/(m:ℝ)) =
      ((j+1:ℕ):ℝ)*(G j*G j/Real.Gamma (1/(m:ℝ))) := by
    have hj : 0 < ((j+1:ℕ):ℝ)/(m:ℝ) := by positivity
    have hΓ : Real.Gamma (1/(m:ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
    rw [add_comm 1, add_comm 1, Real.Gamma_add_one hj.ne', Real.Gamma_add_one hq.ne']
    dsimp only [G]
    field_simp [hΓ, hmR.ne']
  unfold laguerreGammaMass laguerreProduct
  simp_rw [hE, hJ]
  rw [Fin.prod_univ_eq_prod_range (fun j => G j) n]
  change (n.factorial:ℝ)*((∏ j ∈ Finset.range n, G j)*(∏ j ∈ Finset.range n, G j))/
      Real.Gamma (1/(m:ℝ))^n = ∏ j ∈ Finset.range n,
        Real.Gamma (1+((j+1:ℕ):ℝ)/(m:ℝ))*G j/Real.Gamma (1+1/(m:ℝ))
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hfact : (∏ j ∈ Finset.range n, ((j+1:ℕ):ℝ)) = (n.factorial:ℝ) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  rw [hfact]
  simp_rw [← pow_two, ← Finset.prod_pow]
  ring

theorem hasLaguerreEndpointMasses : HasLaguerreEndpointMasses := fun _ hm => laguerre_mass_even hm

/-- The even-coupling leading term reduces to the stated contour deformation. -/
theorem forresterLeadingTerm_of_rotated_decomposition (hRot : HasRotatedCornerDecomposition) :
    SineBetaBKT.HasForresterEvenLeadingTerm SineBetaBKT.Selberg.evenProfile :=
  forresterLeadingTerm_of_corners (endpoint_expansion_of_rotated_corners hRot hasLaguerreEndpointMasses)

end SelbergReceiving
