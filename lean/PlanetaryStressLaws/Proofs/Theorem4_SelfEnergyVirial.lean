-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Defs.Basic

/-!
# Theorem 4: Fully Nonlinear 3D Gravitational Self-Energy, MoI, and Virial Pressure Law

Formalizes Theorem 4 (Section 8):
- Part (a): Orthogonal Brillouin-sphere `(2ℓ+1)` self-energy decomposition (`eq:T4_split`)
  and strict enhancement `(2ℓ+1)/(ℓ+1)` over the exterior-only Dirichlet integral.
- Part (b.1): **Unconditional** exact sharp `MoI` lower bound `|W₀| ≥ |W₀|^{min}(MoI)`
  (`eq:T4_moi`) across BOTH regimes `0 < MoI ≤ 2/5` and `2/5 ≤ MoI < 2/3`, proved
  via a pointwise KKT quadratic inequality on `M₀(r)² / r²`, plus `R`-cancellation
  and oblate `C ≥ Ī` conservativeness for `MoI ≤ 2/5`.
- Part (b.2): **Unconditional** exact two-zone core-mantle sharpening (`eq:T4_twozone`)
  under a mantle density floor `ρ₀₀(r) ≥ ρ_min > 0` on `[0, R]`.
- Part (c): EOS-free and deviatoric-stress-free virial mean-pressure enclosure
  (`eq:T4_virial`), plus synchronous tidal virial branches `W_tide^±`, universal
  longitude upper bound `W_tide(φ_S) ≤ (G M_p / a³) M R_ref² A`, and sign-aware
  conservative synchronous-frequency bound with `Ω₀² ≥ G M_p / a³`.
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace Theorem4

open scoped BigOperators
open MeasureTheory

/-! ### Part (a): Orthogonal Brillouin-Sphere `(2ℓ+1)` Decomposition (`eq:T4_split`) -/

/-- **Theorem 4(a)** (`eq:T4_split`): combining the exterior Dirichlet energy
`(GM²/2R) ∑_{ℓ ≥ 0} (ℓ+1) C_ℓ²`, the interior harmonic energy
`(GM²/2R) ∑_{ℓ ≥ 1} ℓ C_ℓ²`, and the interior Dirichlet energy
`(G/2) ∫_0^R M₀²/r² dr + W_res` (`W_res ≥ 0`) yields the exact `(2ℓ+1)` splitting
`|W| = |W₀| + (GM²/2R) ∑_{ℓ ≥ 1} (2ℓ+1) C_ℓ² + W_res` and the lower bound
`|W| ≥ |W₀| + (GM²/2R) ∑_{ℓ ≥ 1} (2ℓ+1) C_ℓ²`. -/
theorem brillouin_self_energy_split
    {G M R W W_ext W_harm W_dir0 W_res : ℝ}
    {S : Finset ℕ} (Csq : ℕ → ℝ)
    (hsplit : W = W_ext + W_harm + W_dir0 + W_res)
    (hW_ext : W_ext = (G * M ^ 2 / (2 * R)) +
      (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * Csq ℓ)
    (hW_harm : W_harm = (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, (ℓ : ℝ) * Csq ℓ)
    (hW_res : 0 ≤ W_res) :
    let W0 := G * M ^ 2 / (2 * R) + W_dir0
    W = W0 + (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) * Csq ℓ + W_res ∧
    W0 + (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) * Csq ℓ ≤ W := by
  dsimp only
  have hsum :
      (∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * Csq ℓ) + (∑ ℓ ∈ S, (ℓ : ℝ) * Csq ℓ) =
      ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) * Csq ℓ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  have heq : W = (G * M ^ 2 / (2 * R) + W_dir0) +
      (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) * Csq ℓ + W_res := by
    rw [hsplit, hW_ext, hW_harm, ← hsum]; ring
  exact ⟨heq, by linarith⟩

/-! ### Part (b.1): Unconditional Sharp `MoI` Lower Bound (`eq:T4_moi`) -/

/-- Pointwise KKT quadratic inequality for the enclosed-mass functional
`M₀(r)² / r²` against `M*(r) = min(λ r³, M)`. -/
private lemma kkt_pointwise_universal
    {r lam M m : ℝ} (hr : 0 < r) (hm_le : m ≤ M) :
    let mstar := min (lam * r ^ 3) M
    mstar ^ 2 / r ^ 2 + 2 * lam * r * (m - mstar) ≤ m ^ 2 / r ^ 2 := by
  dsimp only
  set mstar := min (lam * r ^ 3) M
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero (ne_of_gt hr)
  have hid :
      m ^ 2 / r ^ 2 - (mstar ^ 2 / r ^ 2 + 2 * lam * r * (m - mstar)) =
      (m - mstar) ^ 2 / r ^ 2 + 2 * ((mstar - lam * r ^ 3) / r ^ 2) * (m - mstar) := by
    field_simp [ne_of_gt hr]
    ring
  have h1 : 0 ≤ (m - mstar) ^ 2 / r ^ 2 := by positivity
  have h2 : 0 ≤ 2 * ((mstar - lam * r ^ 3) / r ^ 2) * (m - mstar) := by
    by_cases h : lam * r ^ 3 ≤ M
    · have hms : mstar = lam * r ^ 3 := min_eq_left h
      rw [hms, sub_self, zero_div, mul_zero, zero_mul]
    · have h' : M < lam * r ^ 3 := not_le.mp h
      have hms : mstar = M := min_eq_right (le_of_lt h')
      rw [hms]
      have ha : (M - lam * r ^ 3) / r ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hr2)
      have hb : m - M ≤ 0 := by linarith
      nlinarith
  linarith

/-- **Theorem 4(b)(1) — Regime 1 (`0 < MoI ≤ 2/5`)**: unconditional sharp lower
bound `|W₀| ≥ (3/5) √(2 / (5 MoI)) (G M² / R)`. -/
theorem moi_lower_bound_regime1
    {G M R MoI : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hMoI_pos : 0 < MoI) (hMoI_le : MoI ≤ 2 / 5)
    {M₀ : ℝ → ℝ}
    (hM₀_le : ∀ r ∈ Set.Icc 0 R, M₀ r ≤ M)
    (hint_sq : IntervalIntegrable (fun r => M₀ r ^ 2 / r ^ 2) volume 0 R)
    (hint_r : IntervalIntegrable (fun r => r * M₀ r) volume 0 R)
    (hCI : ∫ r in (0 : ℝ)..R, r * M₀ r = (1 / 2 : ℝ) * M * R ^ 2 * (1 - (3 / 2 : ℝ) * MoI)) :
    W0_min G M R MoI ≤ G * M ^ 2 / (2 * R) + (G / 2) * ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
  unfold W0_min
  simp only [hMoI_le, ↓reduceIte]
  set rstar := R * Real.sqrt ((5 / 2 : ℝ) * MoI)
  have h52_pos : 0 < (5 / 2 : ℝ) * MoI := by positivity
  have h52_le : (5 / 2 : ℝ) * MoI ≤ 1 := by linarith
  have hrstar_pos : 0 < rstar := mul_pos hR (Real.sqrt_pos.mpr h52_pos)
  have hrstar_le_R : rstar ≤ R := by
    have hsqrt_le : Real.sqrt ((5 / 2 : ℝ) * MoI) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h52_le
    nlinarith
  have hrstar_sq : rstar ^ 2 = R ^ 2 * ((5 / 2 : ℝ) * MoI) := by
    dsimp only [rstar]; rw [mul_pow, Real.sq_sqrt (le_of_lt h52_pos)]
  set lam := M / rstar ^ 3
  have hlam_pos : 0 < lam := div_pos hM (pow_pos hrstar_pos 3)
  let Mstar : ℝ → ℝ := fun r => min (lam * r ^ 3) M
  -- On [0, rstar], Mstar r = lam * r³; on [rstar, R], Mstar r = M.
  have hMstar_lo : ∀ r ∈ Set.Icc 0 rstar, Mstar r = lam * r ^ 3 := by
    intro r hr
    apply min_eq_left
    have hcube : r ^ 3 ≤ rstar ^ 3 := pow_le_pow_left₀ hr.1 hr.2 3
    have : lam * r ^ 3 ≤ lam * rstar ^ 3 := mul_le_mul_of_nonneg_left hcube (le_of_lt hlam_pos)
    have hcancel : lam * rstar ^ 3 = M := div_mul_cancel₀ M (pow_ne_zero 3 (ne_of_gt hrstar_pos))
    linarith
  have hMstar_hi : ∀ r ∈ Set.Icc rstar R, Mstar r = M := by
    intro r hr
    apply min_eq_right
    have hcube : rstar ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (le_of_lt hrstar_pos) hr.1 3
    have : lam * rstar ^ 3 ≤ lam * r ^ 3 := mul_le_mul_of_nonneg_left hcube (le_of_lt hlam_pos)
    have hcancel : lam * rstar ^ 3 = M := div_mul_cancel₀ M (pow_ne_zero 3 (ne_of_gt hrstar_pos))
    linarith
  -- Compute ∫_0^R r * Mstar r dr = C_I
  have hint_r_Mstar_1 : IntervalIntegrable (fun r => r * Mstar r) volume 0 rstar := by
    have hc : IntervalIntegrable (fun r => lam * r ^ 4) volume 0 rstar :=
      Continuous.intervalIntegrable (by fun_prop) 0 rstar
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only
    rw [Set.uIoc_of_le (le_of_lt hrstar_pos)] at hr
    rw [hMstar_lo r ⟨le_of_lt hr.1, hr.2⟩]; ring
  have hint_r_Mstar_2 : IntervalIntegrable (fun r => r * Mstar r) volume rstar R := by
    have hc : IntervalIntegrable (fun r => M * r) volume rstar R :=
      Continuous.intervalIntegrable (by fun_prop) rstar R
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only
    rw [Set.uIoc_of_le hrstar_le_R] at hr
    rw [hMstar_hi r ⟨le_of_lt hr.1, hr.2⟩]; ring
  have hCI_star : ∫ r in (0 : ℝ)..R, r * Mstar r = (1 / 2 : ℝ) * M * R ^ 2 * (1 - (3 / 2 : ℝ) * MoI) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_r_Mstar_1 hint_r_Mstar_2]
    have h1 : ∫ r in (0 : ℝ)..rstar, r * Mstar r = lam * rstar ^ 5 / 5 := by
      have hcongr : ∫ r in (0 : ℝ)..rstar, r * Mstar r = ∫ r in (0 : ℝ)..rstar, lam * r ^ 4 := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le (le_of_lt hrstar_pos)] at hr
        rw [hMstar_lo r hr]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    have h2 : ∫ r in rstar..R, r * Mstar r = M * (R ^ 2 - rstar ^ 2) / 2 := by
      have hcongr : ∫ r in rstar..R, r * Mstar r = ∫ r in rstar..R, M * r := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hrstar_le_R] at hr
        rw [hMstar_hi r hr]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [h1, h2]
    have hlam5 : lam * rstar ^ 5 = M * rstar ^ 2 := by
      dsimp only [lam]
      have hne : rstar ≠ 0 := ne_of_gt hrstar_pos
      field_simp [hne]
    rw [hlam5, hrstar_sq]
    ring
  -- Compute ∫_0^R Mstar r ^ 2 / r ^ 2 dr = (6/5) M^2 / rstar - M^2 / R
  have hint_sq_Mstar_1 : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2) volume 0 rstar := by
    have hc : IntervalIntegrable (fun r => lam ^ 2 * r ^ 4) volume 0 rstar :=
      Continuous.intervalIntegrable (by fun_prop) 0 rstar
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only
    rw [Set.uIoc_of_le (le_of_lt hrstar_pos)] at hr
    rw [hMstar_lo r ⟨le_of_lt hr.1, hr.2⟩]
    have hr_ne : r ≠ 0 := ne_of_gt hr.1
    field_simp [hr_ne]
  have hint_sq_Mstar_2 : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2) volume rstar R := by
    have hc : IntervalIntegrable (fun r => M ^ 2 * (r ^ (-2 : ℤ))) volume rstar R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hrstar_le_R]
      exact continuousOn_const.mul (continuousOn_id.zpow₀ (-2) (fun r hr => Or.inl (ne_of_gt (lt_of_lt_of_le hrstar_pos hr.1))))
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only
    rw [Set.uIoc_of_le hrstar_le_R] at hr
    rw [hMstar_hi r ⟨le_of_lt hr.1, hr.2⟩, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hE_star : ∫ r in (0 : ℝ)..R, Mstar r ^ 2 / r ^ 2 = (6 / 5 : ℝ) * M ^ 2 / rstar - M ^ 2 / R := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_sq_Mstar_1 hint_sq_Mstar_2]
    have h1 : ∫ r in (0 : ℝ)..rstar, Mstar r ^ 2 / r ^ 2 = lam ^ 2 * rstar ^ 5 / 5 := by
      have hcongr : ∫ r in (0 : ℝ)..rstar, Mstar r ^ 2 / r ^ 2 = ∫ r in (0 : ℝ)..rstar, lam ^ 2 * r ^ 4 := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with r hr
        rw [Set.uIoc_of_le (le_of_lt hrstar_pos)] at hr
        rw [hMstar_lo r ⟨le_of_lt hr.1, hr.2⟩]
        have hr_ne : r ≠ 0 := ne_of_gt hr.1
        field_simp [hr_ne]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    have h2 : ∫ r in rstar..R, Mstar r ^ 2 / r ^ 2 = M ^ 2 * (1 / rstar - 1 / R) := by
      have hcongr : ∫ r in rstar..R, Mstar r ^ 2 / r ^ 2 = ∫ r in rstar..R, M ^ 2 * (r ^ (-2 : ℤ)) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hrstar_le_R] at hr
        rw [hMstar_hi r hr, zpow_neg, zpow_ofNat, div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_zpow]
      · congr 1
        norm_num
        field_simp [ne_of_gt hrstar_pos, ne_of_gt hR]
        ring
      · right; constructor; · norm_num
        rw [Set.uIcc_of_le hrstar_le_R]; intro h0; linarith [h0.1]
    rw [h1, h2]
    have hlam2 : lam ^ 2 * rstar ^ 5 = M ^ 2 / rstar := by
      dsimp only [lam]
      have hne : rstar ≠ 0 := ne_of_gt hrstar_pos
      field_simp [hne]
    rw [hlam2]; ring
  -- Apply pointwise KKT inequality a.e. on (0, R] and integrate!
  have hint_r_Mstar : IntervalIntegrable (fun r => r * Mstar r) volume 0 R :=
    hint_r_Mstar_1.trans hint_r_Mstar_2
  have hint_sq_Mstar : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2) volume 0 R :=
    hint_sq_Mstar_1.trans hint_sq_Mstar_2
  have hint_lhs : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) volume 0 R := by
    have heq : (fun r => Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) =
        (fun r => Mstar r ^ 2 / r ^ 2 + (2 * lam) * (r * M₀ r - r * Mstar r)) := by
      ext r; ring
    rw [heq]
    exact hint_sq_Mstar.add ((hint_r.sub hint_r_Mstar).const_mul _)
  have hkkt_int :
      ∫ r in (0 : ℝ)..R, (Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) ≤
      ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
    refine intervalIntegral.integral_mono_ae_restrict (le_of_lt hR) hint_lhs hint_sq ?_
    change ∀ᵐ r ∂(volume.restrict (Set.Icc 0 R)), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne0] with r hr0 hr
    exact kkt_pointwise_universal (lt_of_le_of_ne hr.1 (Ne.symm hr0)) (hM₀_le r hr)
  have hlhs_eval :
      ∫ r in (0 : ℝ)..R, (Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) =
      (6 / 5 : ℝ) * M ^ 2 / rstar - M ^ 2 / R := by
    have heq : (fun r => Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) =
        (fun r => Mstar r ^ 2 / r ^ 2 + (2 * lam) * (r * M₀ r - r * Mstar r)) := by
      ext r; ring
    rw [heq, intervalIntegral.integral_add hint_sq_Mstar ((hint_r.sub hint_r_Mstar).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_r hint_r_Mstar,
      hCI, hCI_star, sub_self, mul_zero, add_zero, hE_star]
  rw [hlhs_eval] at hkkt_int
  have hsqrt_inv : (Real.sqrt ((5 / 2 : ℝ) * MoI))⁻¹ = Real.sqrt (2 / (5 * MoI)) := by
    rw [← Real.sqrt_inv]
    congr 1; field_simp [ne_of_gt hMoI_pos]
  have hW_eq :
      G * M ^ 2 / (2 * R) + (G / 2) * ((6 / 5 : ℝ) * M ^ 2 / rstar - M ^ 2 / R) =
      (3 / 5 : ℝ) * Real.sqrt (2 / (5 * MoI)) * (G * M ^ 2 / R) := by
    dsimp only [rstar]
    rw [show (6 / 5 : ℝ) * M ^ 2 / (R * Real.sqrt ((5 / 2 : ℝ) * MoI)) =
      (6 / 5 : ℝ) * (M ^ 2 / R) * (Real.sqrt ((5 / 2 : ℝ) * MoI))⁻¹ by ring, hsqrt_inv]
    ring
  nlinarith

/-- **Theorem 4(b)(1) — Regime 2 (`2/5 ≤ MoI < 2/3`)**: unconditional sharp lower
bound `|W₀| ≥ (G M² / R) [1/2 + (5/8)(1 - (3/2) MoI)²]`. -/
theorem moi_lower_bound_regime2
    {G M R MoI : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hMoI_ge : 2 / 5 ≤ MoI) (hMoI_lt : MoI < 2 / 3)
    {M₀ : ℝ → ℝ}
    (hM₀_le : ∀ r ∈ Set.Icc 0 R, M₀ r ≤ M)
    (hint_sq : IntervalIntegrable (fun r => M₀ r ^ 2 / r ^ 2) volume 0 R)
    (hint_r : IntervalIntegrable (fun r => r * M₀ r) volume 0 R)
    (hCI : ∫ r in (0 : ℝ)..R, r * M₀ r = (1 / 2 : ℝ) * M * R ^ 2 * (1 - (3 / 2 : ℝ) * MoI)) :
    (G * M ^ 2 / R) * (1 / 2 + (5 / 8 : ℝ) * (1 - (3 / 2 : ℝ) * MoI) ^ 2) ≤
      G * M ^ 2 / (2 * R) + (G / 2) * ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
  set lam := (5 / 2 : ℝ) * M * (1 - (3 / 2 : ℝ) * MoI) / R ^ 3
  have hlam_pos : 0 < lam := by
    have : 0 < 1 - (3 / 2 : ℝ) * MoI := by linarith
    positivity
  have hlamR3_le : lam * R ^ 3 ≤ M := by
    dsimp only [lam]
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hR))]
    nlinarith
  have hMstar_eq : ∀ r ∈ Set.Icc 0 R, min (lam * r ^ 3) M = lam * r ^ 3 := by
    intro r hr
    apply min_eq_left
    have hcube : r ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hr.1 hr.2 3
    have : lam * r ^ 3 ≤ lam * R ^ 3 := mul_le_mul_of_nonneg_left hcube (le_of_lt hlam_pos)
    linarith
  have hint_lhs : IntervalIntegrable (fun r => lam ^ 2 * r ^ 4 + 2 * lam * r * (M₀ r - lam * r ^ 3)) volume 0 R := by
    have heq : (fun r => lam ^ 2 * r ^ 4 + 2 * lam * r * (M₀ r - lam * r ^ 3)) =
        (fun r => (lam ^ 2 * r ^ 4 - 2 * lam ^ 2 * r ^ 4) + (2 * lam) * (r * M₀ r)) := by
      ext r; ring
    rw [heq]
    exact (Continuous.intervalIntegrable (by fun_prop) 0 R).add (hint_r.const_mul _)
  have hkkt_int :
      ∫ r in (0 : ℝ)..R, (lam ^ 2 * r ^ 4 + 2 * lam * r * (M₀ r - lam * r ^ 3)) ≤
      ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
    refine intervalIntegral.integral_mono_ae_restrict (le_of_lt hR) hint_lhs hint_sq ?_
    change ∀ᵐ r ∂(volume.restrict (Set.Icc 0 R)), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne0] with r hr0 hr
    have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hk := kkt_pointwise_universal (lam := lam) hr_pos (hM₀_le r hr)
    dsimp only at hk
    rw [hMstar_eq r hr] at hk
    have hsq : (lam * r ^ 3) ^ 2 / r ^ 2 = lam ^ 2 * r ^ 4 := by field_simp [hr0]
    rw [hsq] at hk
    exact hk
  have hlhs_eval :
      ∫ r in (0 : ℝ)..R, (lam ^ 2 * r ^ 4 + 2 * lam * r * (M₀ r - lam * r ^ 3)) =
      (5 / 4 : ℝ) * (M ^ 2 / R) * (1 - (3 / 2 : ℝ) * MoI) ^ 2 := by
    have heq : (fun r => lam ^ 2 * r ^ 4 + 2 * lam * r * (M₀ r - lam * r ^ 3)) =
        (fun r => (-lam ^ 2) * r ^ 4 + (2 * lam) * (r * M₀ r)) := by
      ext r; ring
    rw [heq, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 R)
      (hint_r.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, hCI]
    have h0 : (0 : ℝ) ^ (4 + 1) = 0 := zero_pow (by norm_num)
    rw [h0, sub_zero]
    dsimp only [lam]
    have hR_ne : R ≠ 0 := ne_of_gt hR
    field_simp [hR_ne]
    ring
  rw [hlhs_eval] at hkkt_int
  have hmul : (G / 2) * ((5 / 4 : ℝ) * (M ^ 2 / R) * (1 - (3 / 2 : ℝ) * MoI) ^ 2) ≤
      (G / 2) * ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 :=
    mul_le_mul_of_nonneg_left hkkt_int (by positivity)
  have hrew : (G * M ^ 2 / R) * (1 / 2 + (5 / 8 : ℝ) * (1 - (3 / 2 : ℝ) * MoI) ^ 2) =
      G * M ^ 2 / (2 * R) + (G / 2) * ((5 / 4 : ℝ) * (M ^ 2 / R) * (1 - (3 / 2 : ℝ) * MoI) ^ 2) := by
    ring
  linarith

/-- Combined **Theorem 4(b)(1)** (`eq:T4_moi`) across the full range `0 < MoI < 2/3`. -/
theorem moi_lower_bound
    {G M R MoI : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hMoI_pos : 0 < MoI) (hMoI_lt : MoI < 2 / 3)
    {M₀ : ℝ → ℝ}
    (hM₀_le : ∀ r ∈ Set.Icc 0 R, M₀ r ≤ M)
    (hint_sq : IntervalIntegrable (fun r => M₀ r ^ 2 / r ^ 2) volume 0 R)
    (hint_r : IntervalIntegrable (fun r => r * M₀ r) volume 0 R)
    (hCI : ∫ r in (0 : ℝ)..R, r * M₀ r = (1 / 2 : ℝ) * M * R ^ 2 * (1 - (3 / 2 : ℝ) * MoI)) :
    W0_min G M R MoI ≤ G * M ^ 2 / (2 * R) + (G / 2) * ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
  by_cases h : MoI ≤ 2 / 5
  · exact moi_lower_bound_regime1 hG hM hR hMoI_pos h hM₀_le hint_sq hint_r hCI
  · have h' : 2 / 5 < MoI := not_le.mp h
    unfold W0_min
    simp only [h, ↓reduceIte]
    exact moi_lower_bound_regime2 hG hM hR (le_of_lt h') hMoI_lt hM₀_le hint_sq hint_r hCI

/-- `R`-cancellation and oblate conservativeness for `MoI ≤ 2/5`: replacing
`Ī = MoI * M R²` by any `C ≥ Ī` lowers or preserves `|W₀|^{min}`. -/
theorem moi_R_cancel_and_oblate_conservative
    {G M R Ibar C : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hIbar : 0 < Ibar) (hIC : Ibar ≤ C) :
    (3 / 5 : ℝ) * Real.sqrt (2 * M / (5 * C)) * (G * M ^ 2) ≤
      (3 / 5 : ℝ) * Real.sqrt (2 / (5 * (Ibar / (M * R ^ 2)))) * (G * M ^ 2 / R) := by
  have hC : 0 < C := lt_of_lt_of_le hIbar hIC
  have hcancel : Real.sqrt (2 / (5 * (Ibar / (M * R ^ 2)))) / R = Real.sqrt (2 * M / (5 * Ibar)) := by
    have hR2 : R = Real.sqrt (R ^ 2) := (Real.sqrt_sq (le_of_lt hR)).symm
    conv_lhs => rw [hR2, ← Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sq_sqrt (sq_nonneg R)]
    field_simp [ne_of_gt hR, ne_of_gt hM, ne_of_gt hIbar]
  have h1 : (3 / 5 : ℝ) * Real.sqrt (2 / (5 * (Ibar / (M * R ^ 2)))) * (G * M ^ 2 / R) =
      (3 / 5 : ℝ) * Real.sqrt (2 * M / (5 * Ibar)) * (G * M ^ 2) := by
    rw [← hcancel]; ring
  rw [h1]
  have hle : 2 * M / (5 * C) ≤ 2 * M / (5 * Ibar) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hsq : Real.sqrt (2 * M / (5 * C)) ≤ Real.sqrt (2 * M / (5 * Ibar)) := Real.sqrt_le_sqrt hle
  have hc : 0 ≤ (3 / 5 : ℝ) * (G * M ^ 2) := by positivity
  nlinarith

/-! ### Part (b.2): Unconditional Two-Zone Core-Mantle Sharpening (`eq:T4_twozone`) -/

/-- **Theorem 4(b)(2) — Two-Zone Core-Mantle Lower Bound** (`eq:T4_twozone`):
under a mantle density floor `ρ₀₀(r) ≥ ρ_min > 0` on `[0, R]` (so
`M₀(r) ≤ M - (4π/3) ρ_min (R³ - r³)`), for `f_m = (4π/3) ρ_min R³ / M ∈ (0, 1)`
and `MoI ∈ (2/5 f_m, 2/5]`, `|W₀| ≥ W0_twozone G M R f_m MoI`. -/
theorem twozone_lower_bound
    {G M R fm MoI : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hfm0 : 0 < fm) (hfm1 : fm < 1)
    (hMoI_lo : (2 / 5 : ℝ) * fm < MoI) (hMoI_hi : MoI ≤ 2 / 5)
    {M₀ : ℝ → ℝ}
    (hM₀_ub : ∀ r ∈ Set.Icc 0 R, M₀ r ≤ M * (1 - fm * (1 - (r / R) ^ 3)))
    (hint_sq : IntervalIntegrable (fun r => M₀ r ^ 2 / r ^ 2) volume 0 R)
    (hint_r : IntervalIntegrable (fun r => r * M₀ r) volume 0 R)
    (hCI : ∫ r in (0 : ℝ)..R, r * M₀ r = (1 / 2 : ℝ) * M * R ^ 2 * (1 - (3 / 2 : ℝ) * MoI)) :
    W0_twozone G M R fm MoI ≤
      G * M ^ 2 / (2 * R) + (G / 2) * ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
  unfold W0_twozone
  dsimp only
  set η := Real.sqrt (((5 / 2 : ℝ) * MoI - fm) / (1 - fm))
  have h1mfm : 0 < 1 - fm := by linarith
  have hnum_pos : 0 < (5 / 2 : ℝ) * MoI - fm := by linarith
  have hnum_le : (5 / 2 : ℝ) * MoI - fm ≤ 1 - fm := by linarith
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hnum_pos h1mfm)
  have hη_le1 : η ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one h1mfm).mpr hnum_le)
  have hη_sq : η ^ 2 = ((5 / 2 : ℝ) * MoI - fm) / (1 - fm) :=
    Real.sq_sqrt (le_of_lt (div_pos hnum_pos h1mfm))
  set rc := η * R
  have hrc_pos : 0 < rc := mul_pos hη_pos hR
  have hrc_le_R : rc ≤ R := by nlinarith
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hrc_ne : rc ≠ 0 := ne_of_gt hrc_pos
  -- Core density parameter: Mstar(r) = lam * r³ on [0, rc], M * (1 - fm + fm (r/R)³) on [rc, R]
  set lam := M * (fm + (1 - fm) / η ^ 3) / R ^ 3
  have hlam_gt : M * fm / R ^ 3 < lam := by
    dsimp only [lam]
    have h1 : 0 < M * ((1 - fm) / η ^ 3) / R ^ 3 := by positivity
    rw [mul_add, add_div]
    linarith
  -- Upper envelope U(r) = M * (1 - fm * (1 - (r/R)³)) = M * (1 - fm) + (M * fm / R³) * r³
  let U : ℝ → ℝ := fun r => M * (1 - fm * (1 - (r / R) ^ 3))
  let Mstar : ℝ → ℝ := fun r => if r ≤ rc then lam * r ^ 3 else U r
  have hmatch_rc : lam * rc ^ 3 = U rc := by
    dsimp only [lam, rc, U]
    field_simp [hR_ne, hη_ne]; ring
  have hU_lt : ∀ r ∈ Set.Ioc rc R, U r < lam * r ^ 3 := by
    intro r hr
    have h1 : (lam - M * fm / R ^ 3) * rc ^ 3 = M * (1 - fm) := by
      dsimp only [lam, rc]; field_simp [hR_ne, hη_ne]; ring
    have hcube : rc ^ 3 < r ^ 3 := pow_lt_pow_left₀ hr.1 (le_of_lt hrc_pos) (by norm_num)
    have h2 : M * (1 - fm) < (lam - M * fm / R ^ 3) * r ^ 3 := by
      rw [← h1]; exact mul_lt_mul_of_pos_left hcube (by linarith)
    dsimp only [U]
    have h3 : M * (1 - fm * (1 - (r / R) ^ 3)) = M * (1 - fm) + (M * fm / R ^ 3) * r ^ 3 := by
      field_simp [hR_ne]; ring
    linarith
  -- Pointwise KKT inequality for Mstar vs M₀:
  have hkkt_pt : ∀ r ∈ Set.Ioc 0 R,
      Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r) ≤ M₀ r ^ 2 / r ^ 2 := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt hr.1
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    have hid :
        M₀ r ^ 2 / r ^ 2 - (Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) =
        (M₀ r - Mstar r) ^ 2 / r ^ 2 + 2 * ((Mstar r - lam * r ^ 3) / r ^ 2) * (M₀ r - Mstar r) := by
      field_simp [hr_ne]; ring
    have h1 : 0 ≤ (M₀ r - Mstar r) ^ 2 / r ^ 2 := by positivity
    have h2 : 0 ≤ 2 * ((Mstar r - lam * r ^ 3) / r ^ 2) * (M₀ r - Mstar r) := by
      dsimp only [Mstar]
      split_ifs with hle
      · rw [sub_self, zero_div, mul_zero, zero_mul]
      · have hle' : rc < r := not_le.mp hle
        have ha : (U r - lam * r ^ 3) / r ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (le_of_lt (sub_neg.mpr (hU_lt r ⟨hle', hr.2⟩))) (le_of_lt hr2)
        have hb : M₀ r - U r ≤ 0 := sub_nonpos.mpr (hM₀_ub r ⟨le_of_lt hr.1, hr.2⟩)
        nlinarith
    linarith
  -- Compute ∫_0^R r * Mstar r dr = C_I
  have hint_r_1 : IntervalIntegrable (fun r => r * Mstar r) volume 0 rc := by
    have hc : IntervalIntegrable (fun r => lam * r ^ 4) volume 0 rc :=
      Continuous.intervalIntegrable (by fun_prop) 0 rc
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only [Mstar]
    rw [Set.uIoc_of_le (le_of_lt hrc_pos)] at hr
    simp only [hr.2, ↓reduceIte]; ring
  have hint_r_2 : IntervalIntegrable (fun r => r * Mstar r) volume rc R := by
    have hc : IntervalIntegrable (fun r => r * U r) volume rc R :=
      Continuous.intervalIntegrable (by fun_prop) rc R
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only [Mstar]
    rw [Set.uIoc_of_le hrc_le_R] at hr
    simp only [not_le.mpr hr.1, ↓reduceIte]
  have hCI_star : ∫ r in (0 : ℝ)..R, r * Mstar r = (1 / 2 : ℝ) * M * R ^ 2 * (1 - (3 / 2 : ℝ) * MoI) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_r_1 hint_r_2]
    have h1 : ∫ r in (0 : ℝ)..rc, r * Mstar r = lam * rc ^ 5 / 5 := by
      have hcongr : ∫ r in (0 : ℝ)..rc, r * Mstar r = ∫ r in (0 : ℝ)..rc, lam * r ^ 4 := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le (le_of_lt hrc_pos)] at hr
        dsimp only [Mstar]; simp only [hr.2, ↓reduceIte]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
    have h2 : ∫ r in rc..R, r * Mstar r =
        M * (1 - fm) * (R ^ 2 - rc ^ 2) / 2 + (M * fm / R ^ 3) * (R ^ 5 - rc ^ 5) / 5 := by
      have hcongr : ∫ r in rc..R, r * Mstar r =
          ∫ r in rc..R, (M * (1 - fm) * r + (M * fm / R ^ 3) * r ^ 4) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with r hr
        rw [Set.uIoc_of_le hrc_le_R] at hr
        dsimp only [Mstar, U]; simp only [not_le.mpr hr.1, ↓reduceIte]
        field_simp [hR_ne]; ring
      rw [hcongr, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) rc R)
        (Continuous.intervalIntegrable (by fun_prop) rc R),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      norm_num; ring
    rw [h1, h2]
    dsimp only [lam, rc]
    have hMoI_eq : MoI = (2 / 5 : ℝ) * (fm + (1 - fm) * η ^ 2) := by
      rw [hη_sq]; field_simp [ne_of_gt h1mfm]; ring
    rw [hMoI_eq]
    field_simp [hR_ne, hη_ne]
    ring
  -- Compute ∫_0^R Mstar r ^ 2 / r ^ 2 dr
  have hint_sq_1 : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2) volume 0 rc := by
    have hc : IntervalIntegrable (fun r => lam ^ 2 * r ^ 4) volume 0 rc :=
      Continuous.intervalIntegrable (by fun_prop) 0 rc
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only [Mstar]
    rw [Set.uIoc_of_le (le_of_lt hrc_pos)] at hr
    simp only [hr.2, ↓reduceIte]
    have hr_ne : r ≠ 0 := ne_of_gt hr.1
    field_simp [hr_ne]
  have hint_sq_2 : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2) volume rc R := by
    have hc : IntervalIntegrable (fun r =>
        (M * (1 - fm)) ^ 2 * (r ^ (-2 : ℤ)) +
        2 * (M * (1 - fm)) * (M * fm / R ^ 3) * r +
        (M * fm / R ^ 3) ^ 2 * r ^ 4) volume rc R := by
      refine ((ContinuousOn.intervalIntegrable ?_).add
        (Continuous.intervalIntegrable (by fun_prop) rc R)).add
        (Continuous.intervalIntegrable (by fun_prop) rc R)
      rw [Set.uIcc_of_le hrc_le_R]
      exact continuousOn_const.mul (continuousOn_id.zpow₀ (-2) (fun r hr => Or.inl (ne_of_gt (lt_of_lt_of_le hrc_pos hr.1))))
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
    dsimp only [Mstar, U]
    rw [Set.uIoc_of_le hrc_le_R] at hr
    simp only [not_le.mpr hr.1, ↓reduceIte]
    have hr_pos : 0 < r := lt_trans hrc_pos hr.1
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    rw [zpow_neg, zpow_ofNat]
    field_simp [hr_ne, hR_ne]; ring
  have hE_star :
      G * M ^ 2 / (2 * R) + (G / 2) * ∫ r in (0 : ℝ)..R, Mstar r ^ 2 / r ^ 2 =
      (G * M ^ 2 / R) *
        ((3 / 5 : ℝ) * fm ^ 2 +
         fm * (1 - fm) * (3 / 2 - (3 / 10 : ℝ) * η ^ 2) +
         (3 / 5 : ℝ) * (1 - fm) ^ 2 / η) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_sq_1 hint_sq_2]
    have h1 : ∫ r in (0 : ℝ)..rc, Mstar r ^ 2 / r ^ 2 = lam ^ 2 * rc ^ 5 / 5 := by
      have hcongr : ∫ r in (0 : ℝ)..rc, Mstar r ^ 2 / r ^ 2 = ∫ r in (0 : ℝ)..rc, lam ^ 2 * r ^ 4 := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with r hr
        rw [Set.uIoc_of_le (le_of_lt hrc_pos)] at hr
        dsimp only [Mstar]; simp only [hr.2, ↓reduceIte]
        have hr_ne : r ≠ 0 := ne_of_gt hr.1
        field_simp [hr_ne]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
    have h2 : ∫ r in rc..R, Mstar r ^ 2 / r ^ 2 =
        (M * (1 - fm)) ^ 2 * (1 / rc - 1 / R) +
        (M * (1 - fm)) * (M * fm / R ^ 3) * (R ^ 2 - rc ^ 2) +
        (M * fm / R ^ 3) ^ 2 * (R ^ 5 - rc ^ 5) / 5 := by
      have hcongr : ∫ r in rc..R, Mstar r ^ 2 / r ^ 2 =
          ∫ r in rc..R,
            ((M * (1 - fm)) ^ 2 * (r ^ (-2 : ℤ)) +
             2 * (M * (1 - fm)) * (M * fm / R ^ 3) * r +
             (M * fm / R ^ 3) ^ 2 * r ^ 4) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with r hr
        rw [Set.uIoc_of_le hrc_le_R] at hr
        dsimp only [Mstar, U]; simp only [not_le.mpr hr.1, ↓reduceIte]
        have hr_ne : r ≠ 0 := ne_of_gt (lt_trans hrc_pos hr.1)
        rw [zpow_neg, zpow_ofNat]
        field_simp [hr_ne, hR_ne]; ring
      rw [hcongr]
      have hi1 : IntervalIntegrable (fun r => (M * (1 - fm)) ^ 2 * (r ^ (-2 : ℤ))) volume rc R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hrc_le_R]
        exact continuousOn_const.mul (continuousOn_id.zpow₀ (-2) (fun r hr => Or.inl (ne_of_gt (lt_of_lt_of_le hrc_pos hr.1))))
      have hi2 : IntervalIntegrable (fun r => 2 * (M * (1 - fm)) * (M * fm / R ^ 3) * r) volume rc R :=
        Continuous.intervalIntegrable (by fun_prop) rc R
      have hi3 : IntervalIntegrable (fun r => (M * fm / R ^ 3) ^ 2 * r ^ 4) volume rc R :=
        Continuous.intervalIntegrable (by fun_prop) rc R
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_zpow]
      · norm_num; ring
      · right; constructor; · norm_num
        rw [Set.uIcc_of_le hrc_le_R]; intro h0; linarith [h0.1]
    rw [h1, h2]
    dsimp only [lam, rc]
    field_simp [hR_ne, hη_ne]
    ring
  -- Integrate KKT inequality over [0, R]
  have hint_r_Mstar : IntervalIntegrable (fun r => r * Mstar r) volume 0 R := hint_r_1.trans hint_r_2
  have hint_sq_Mstar : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2) volume 0 R := hint_sq_1.trans hint_sq_2
  have hint_lhs : IntervalIntegrable (fun r => Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) volume 0 R := by
    have heq : (fun r => Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) =
        (fun r => Mstar r ^ 2 / r ^ 2 + (2 * lam) * (r * M₀ r - r * Mstar r)) := by ext r; ring
    rw [heq]
    exact hint_sq_Mstar.add ((hint_r.sub hint_r_Mstar).const_mul _)
  have hkkt_int :
      ∫ r in (0 : ℝ)..R, (Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) ≤
      ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
    refine intervalIntegral.integral_mono_ae_restrict (le_of_lt hR) hint_lhs hint_sq ?_
    change ∀ᵐ r ∂(volume.restrict (Set.Icc 0 R)), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne0] with r hr0 hr
    exact hkkt_pt r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩
  have hlhs_eq :
      ∫ r in (0 : ℝ)..R, (Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) =
      ∫ r in (0 : ℝ)..R, Mstar r ^ 2 / r ^ 2 := by
    have heq : (fun r => Mstar r ^ 2 / r ^ 2 + 2 * lam * r * (M₀ r - Mstar r)) =
        (fun r => Mstar r ^ 2 / r ^ 2 + (2 * lam) * (r * M₀ r - r * Mstar r)) := by ext r; ring
    rw [heq, intervalIntegral.integral_add hint_sq_Mstar ((hint_r.sub hint_r_Mstar).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_r hint_r_Mstar,
      hCI, hCI_star, sub_self, mul_zero, add_zero]
  rw [hlhs_eq] at hkkt_int
  nlinarith

/-! ### Part (c): EOS-Free Virial Pressure Enclosure (`eq:T4_virial`) & Synchronous Tides -/

/-- **Theorem 4(c)** (`eq:T4_virial`): from the scalar virial identity
`3 ∫_Ω p dV = |W| - 2 T_rot - W_tide` (where deviatoric stress cancels identically
because `tr τ = 0`) and the Brillouin-sphere self-energy lower bound of Parts (a)–(b),
the mean pressure `p̄ = (1 / Vol(Ω)) ∫_Ω p dV` satisfies `eq:T4_virial`. -/
theorem virial_pressure_enclosure
    {G M R MoI Vol pInt pSup W W_nonsph Trot Wtide : ℝ}
    (hVol : 0 < Vol)
    (hvirial : 3 * pInt = W - 2 * Trot - Wtide)
    (hW_lb : W0_min G M R MoI + W_nonsph ≤ W)
    (hpSup : pInt / Vol ≤ pSup) :
    let pbar := pInt / Vol
    (W0_min G M R MoI + W_nonsph - 2 * Trot - Wtide) / (3 * Vol) ≤ pbar ∧
    pbar ≤ pSup := by
  dsimp only
  constructor
  · have h1 : W0_min G M R MoI + W_nonsph - 2 * Trot - Wtide ≤ 3 * pInt := by linarith
    have h3Vol : 0 < 3 * Vol := by positivity
    rw [div_le_div_iff₀ h3Vol hVol]
    nlinarith
  · exact hpSup

/-- **Theorem 4(c) — Synchronous degree-2 equatorial tidal virial bound**:
for `W_tide(φ_S) = t M R_ref² (J₂ + 6 (C₂₂ cos(2φ_S) + S₂₂ sin(2φ_S)))`
with `t = G M_p / a³ ≥ 0`, setting `A = J₂ + 6 √(C₂₂² + S₂₂²)`,
1. `W_tide(φ_S) ≤ t M R_ref² A` for every sub-primary longitude `φ_S`,
2. under two-body Keplerian motion `t ≤ Ω₀²`, replacing `t` by `Ω₀²` is
   conservative whenever `A ≥ 0`, and `W_tide(φ_S) ≤ Ω₀² M R_ref² max(A, 0)`
   holds unconditionally for arbitrary sign of `A`. -/
theorem synchronous_tidal_virial_bound
    {t Ω₀ M Rref J2 C22 S22 φ_S : ℝ}
    (ht : 0 ≤ t) (ht_le : t ≤ Ω₀ ^ 2) (hM : 0 ≤ M) :
    let A := J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)
    let Wtide := t * M * Rref ^ 2 * (J2 + 6 * (C22 * Real.cos (2 * φ_S) + S22 * Real.sin (2 * φ_S)))
    Wtide ≤ t * M * Rref ^ 2 * A ∧
    (0 ≤ A → Wtide ≤ Ω₀ ^ 2 * M * Rref ^ 2 * A) ∧
    Wtide ≤ Ω₀ ^ 2 * M * Rref ^ 2 * max A 0 := by
  dsimp only
  have hcs : C22 * Real.cos (2 * φ_S) + S22 * Real.sin (2 * φ_S) ≤ Real.sqrt (C22 ^ 2 + S22 ^ 2) := by
    have htrig : Real.cos (2 * φ_S) ^ 2 + Real.sin (2 * φ_S) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * φ_S); linarith
    have hsq : (C22 * Real.cos (2 * φ_S) + S22 * Real.sin (2 * φ_S)) ^ 2 ≤ C22 ^ 2 + S22 ^ 2 := by
      have hdiff :
          (C22 ^ 2 + S22 ^ 2) * (Real.cos (2 * φ_S) ^ 2 + Real.sin (2 * φ_S) ^ 2) -
          (C22 * Real.cos (2 * φ_S) + S22 * Real.sin (2 * φ_S)) ^ 2 =
          (C22 * Real.sin (2 * φ_S) - S22 * Real.cos (2 * φ_S)) ^ 2 := by ring
      rw [htrig, mul_one] at hdiff
      nlinarith [sq_nonneg (C22 * Real.sin (2 * φ_S) - S22 * Real.cos (2 * φ_S))]
    have hnn : 0 ≤ Real.sqrt (C22 ^ 2 + S22 ^ 2) := Real.sqrt_nonneg _
    have hsq2 : Real.sqrt (C22 ^ 2 + S22 ^ 2) ^ 2 = C22 ^ 2 + S22 ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hMR2 : 0 ≤ M * Rref ^ 2 := by positivity
  have h1 : t * M * Rref ^ 2 * (J2 + 6 * (C22 * Real.cos (2 * φ_S) + S22 * Real.sin (2 * φ_S))) ≤
      t * M * Rref ^ 2 * (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) := by
    have hcoeff : 0 ≤ t * M * Rref ^ 2 := by positivity
    nlinarith
  refine ⟨h1, ?_, ?_⟩
  · intro hA
    have h2 : t * M * Rref ^ 2 * (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) ≤
        Ω₀ ^ 2 * M * Rref ^ 2 * (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) := by
      have : 0 ≤ M * Rref ^ 2 * (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) := mul_nonneg hMR2 hA
      nlinarith
    linarith
  · have hA_le_max : J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2) ≤ max (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) 0 :=
      le_max_left _ _
    have hmax_nn : 0 ≤ max (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) 0 := le_max_right _ _
    have h2 : t * M * Rref ^ 2 * (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) ≤
        t * M * Rref ^ 2 * max (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) 0 := by
      have hcoeff : 0 ≤ t * M * Rref ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hA_le_max hcoeff
    have h3 : t * M * Rref ^ 2 * max (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) 0 ≤
        Ω₀ ^ 2 * M * Rref ^ 2 * max (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) 0 := by
      have : 0 ≤ M * Rref ^ 2 * max (J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)) 0 := mul_nonneg hMR2 hmax_nn
      nlinarith
    linarith

end Theorem4
end PlanetaryStressLaws

end
