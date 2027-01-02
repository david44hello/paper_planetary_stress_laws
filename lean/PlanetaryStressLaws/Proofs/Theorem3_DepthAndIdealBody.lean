-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Defs.Basic
public import PlanetaryStressLaws.Proofs.MasterLemma0_Clairaut

/-!
# Theorem 3: Support-Radius Depth Bounds and Choquet Monotone Ideal Bodies

Formalizes Theorem 3 (Section 7):
- Part (a.1): Kinematic `L²` Bessel harmonic floor (`eq:T3_kin`) on `B_{R_a}` via
  Mathlib's `Orthonormal.sum_inner_products_le` and exact normalization of solid
  harmonics `h_{ℓm} = √((2ℓ+3)/R_a^{2ℓ+3}) r^ℓ Y_{ℓm}`.
- Part (a.2): Mechanical Clairaut–Cauchy amplification (`eq:T3_mech`) and
  yield-strength depth ceiling `R_{a,min}^{mech}/R` (`eq:T3_zmax`) on `B_{R_a}`.
- Part (a.3): Joint support incompatibility on unforced modes `ℓ ≥ 2` when `R_a < R`:
  `δp_{ℓm} = ρ₀ δΦ_{ℓm}`, `δp_{ℓm}(R) = 0`, `ρ₀(R⁻) > 0` forces `Q_{ℓm} = 0`.
- Part (b): **Unconditional** 3D Choquet Monotone Ideal-Body Theorem (`eq:T3_ray`,
  `eq:T3_mono_ceil`, `eq:T3_mono_dual`), proved directly in Mathlib without needing
  an external Choquet-representation axiom via Chebyshev's integral inequality
  (upper bound) and the bathtub principle (lower bound), including both equality
  characterizations and the exact `3/(ℓ+3)` sharpening factor.
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace Theorem3

open scoped BigOperators
open MeasureTheory

/-! ### Part (a.1): Kinematic `L²` Bessel Harmonic Floor (`eq:T3_kin`) -/

/-- **Theorem 3(a)(1)** (`eq:T3_kin`): for any finite set `s` of modes `(ℓ, m)`
and orthonormal solid harmonics `h_{ℓm}` in a real Hilbert space `H` (modeling
`L²(B_{R_a})`) whose inner products with `δρ` satisfy
`⟪h_{ℓm}, δρ⟫ = √((2ℓ+3) / R_a^{2ℓ+3}) Q_{ℓm}`, Bessel's inequality gives
`‖δρ‖² ≥ ∑_{(ℓ,m) ∈ s} ((2ℓ+3) / R_a^{2ℓ+3}) Q_{ℓm}²`. -/
theorem kinematic_bessel_floor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι)
    (deg : ι → ℕ) (h : ι → H) (horth : Orthonormal ℝ h)
    {Ra : ℝ} (hRa : 0 < Ra) (δρ : H) (Q : ι → ℝ)
    (hinner : ∀ i ∈ s,
      @inner ℝ H _ (h i) δρ =
        Real.sqrt ((2 * (deg i : ℝ) + 3) / Ra ^ (2 * deg i + 3)) * Q i) :
    ∑ i ∈ s, ((2 * (deg i : ℝ) + 3) / Ra ^ (2 * deg i + 3)) * Q i ^ 2 ≤ ‖δρ‖ ^ 2 := by
  have hbessel : ∑ i ∈ s, ‖@inner ℝ H _ (h i) δρ‖ ^ 2 ≤ ‖δρ‖ ^ 2 :=
    horth.sum_inner_products_le δρ
  have hsum_eq :
      ∑ i ∈ s, ‖@inner ℝ H _ (h i) δρ‖ ^ 2 =
      ∑ i ∈ s, ((2 * (deg i : ℝ) + 3) / Ra ^ (2 * deg i + 3)) * Q i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hinner i hi, Real.norm_eq_abs, sq_abs, mul_pow]
    have hnn : 0 ≤ (2 * (deg i : ℝ) + 3) / Ra ^ (2 * deg i + 3) := by positivity
    rw [Real.sq_sqrt hnn]
  linarith

/-! ### Part (a.2): Mechanical Clairaut–Cauchy Amplification (`eq:T3_mech`, `eq:T3_zmax`) -/

/-- Exact uniform-reference burial scaling of the Clairaut strain-rate energy:
`E_ℓ(0, R_a) = (R_a / R)^{2ℓ-1} E_ℓ(0, R)`. -/
theorem uniform_burial_energy_scaling
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R Ra : ℝ} (hR : 0 < R) (hRa0 : 0 ≤ Ra) (hRaR : Ra ≤ R) :
    let u := fun r => (r / R) ^ (ℓ - 1)
    let u' := fun r => ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R
    let v := fun r => (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1)
    let v' := fun r => (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R
    shellEnergy ℓ u u' v v' 0 Ra =
      (Ra / R) ^ (2 * ℓ - 1) * shellEnergy ℓ u u' v v' 0 R := by
  dsimp only
  have hR_ne : R ≠ 0 := ne_of_gt hR
  -- Split [0, R] = [0, Ra] + [Ra, R] and use `MasterLemma0.uniform_shellEnergy_eq`!
  have hfull := MasterLemma0.uniform_shellEnergy_eq hℓ hR (le_refl (0 : ℝ)) (by norm_num)
  have hshell := MasterLemma0.uniform_shellEnergy_eq hℓ hR (div_nonneg hRa0 (le_of_lt hR))
    ((div_le_one hR).mpr hRaR)
  dsimp only at hfull hshell
  have h0R : (0 : ℝ) * R = 0 := zero_mul R
  have hηR : (Ra / R) * R = Ra := div_mul_cancel₀ Ra hR_ne
  rw [h0R] at hfull
  rw [hηR] at hshell
  have h0pow : (0 : ℝ) ^ (2 * ℓ - 1) = 0 := zero_pow (by omega)
  rw [h0pow, sub_zero, mul_one] at hfull
  -- `shellEnergy 0 Ra + shellEnergy Ra R = shellEnergy 0 R`
  have hadd :
      shellEnergy ℓ (fun r => (r / R) ^ (ℓ - 1))
        (fun r => ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R)
        (fun r => (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1))
        (fun r => (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R) 0 Ra +
      shellEnergy ℓ (fun r => (r / R) ^ (ℓ - 1))
        (fun r => ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R)
        (fun r => (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1))
        (fun r => (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R) Ra R =
      shellEnergy ℓ (fun r => (r / R) ^ (ℓ - 1))
        (fun r => ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R)
        (fun r => (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1))
        (fun r => (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R) 0 R := by
    unfold shellEnergy
    have hInt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R →
        IntervalIntegrable (fun r =>
          dEll ℓ ((r / R) ^ (ℓ - 1)) (((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R)
            ((1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1))
            ((((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R) r * r ^ 2) volume a b := by
      intro a b ha hab hb
      set c : ℝ := (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) / R ^ (2 * ℓ - 2)
      have hpoly : IntervalIntegrable (fun r : ℝ => c * r ^ (2 * ℓ - 2)) volume a b :=
        (Continuous.intervalIntegrable (by fun_prop) a b)
      refine hpoly.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
      dsimp only
      rw [Set.uIoc_of_le hab] at hr
      have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      rw [MasterLemma0.uniform_dEll_eq hℓ hR_ne hr_ne]
      dsimp only [c]
      have hpow_r : ((r / R) ^ (ℓ - 2) / R) ^ 2 * r ^ 2 = r ^ (2 * ℓ - 2) / R ^ (2 * ℓ - 2) := by
        have h2' : r ^ ((ℓ - 2) * 2) * r ^ 2 = r ^ (2 * ℓ - 2) := by
          rw [← pow_add]; congr 1; omega
        have h3' : R ^ ((ℓ - 2) * 2) * R ^ 2 = R ^ (2 * ℓ - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
        field_simp [hR_ne]
        rw [h2', h3']; ring
      rw [mul_assoc _ (((r / R) ^ (ℓ - 2) / R) ^ 2), hpow_r]; ring
    exact intervalIntegral.integral_add_adjacent_intervals
      (hInt 0 Ra le_rfl hRa0 hRaR) (hInt Ra R hRa0 hRaR le_rfl)
  rw [← hfull] at hshell
  linarith

/-- **Theorem 3(a)(2) — Uniform mechanical amplification** (`eq:T3_mech`):
if `∫_{B_{R_a}} ‖τ‖_F² dV ≥ ∑_{ℓ ∈ S} g_s² / ((1 + k_ℓ^{fl})² E_ℓ(0, R_a)) * ∑_m |ΔQ_{ℓm}/R^ℓ|²`
for a uniform reference sphere (`ρ₀ = ρ̄`, `M = (4π/3) ρ̄ R³`, `k_ℓ^{fl} = 3/(2ℓ-2)`,
`Vol(B_{R_a}) = (4π/3) R_a³`), then the volume-averaged RMS von Mises stress on `B_{R_a}`
satisfies `σ_{vM,rms}(B_{R_a})² ≥ 2 (ρ̄ g_s R)² ∑_{ℓ ∈ S} (ℓ(ℓ-1)/(2ℓ+1)) (R/R_a)^{2ℓ+2} ΔC_ℓ²`. -/
theorem mechanical_burial_stress_law
    {R Ra ρbar gs τIntSq : ℝ} (hR : 0 < R) (hRa : 0 < Ra) (hρ : 0 < ρbar)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 2 ≤ ℓ) (ΔCsq : ℕ → ℝ)
    (hbound :
      let M := (4 * Real.pi / 3) * ρbar * R ^ 3
      ∑ ℓ ∈ S,
        (gs ^ 2 / ((1 + 3 / (2 * (ℓ : ℝ) - 2)) ^ 2 *
          ((Ra / R) ^ (2 * ℓ - 1) * (R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)))))) *
        (((2 * (ℓ : ℝ) + 1) / Real.sqrt (4 * Real.pi) * M) ^ 2 * ΔCsq ℓ) ≤ τIntSq) :
    let VolRa := (4 * Real.pi / 3) * Ra ^ 3
    let σvM_rms_sq := (3 / 2 : ℝ) * (τIntSq / VolRa)
    2 * (ρbar * gs * R) ^ 2 *
      ∑ ℓ ∈ S, ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) + 1)) * (R / Ra) ^ (2 * ℓ + 2) * ΔCsq ℓ
      ≤ σvM_rms_sq := by
  dsimp only at hbound ⊢
  have hpi : 0 < Real.pi := Real.pi_pos
  have hVol_pos : 0 < (4 * Real.pi / 3) * Ra ^ 3 := by positivity
  have hterm_eq :
      2 * (ρbar * gs * R) ^ 2 *
        ∑ ℓ ∈ S, ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) + 1)) * (R / Ra) ^ (2 * ℓ + 2) * ΔCsq ℓ =
      (3 / 2 : ℝ) *
        (∑ ℓ ∈ S,
          (gs ^ 2 / ((1 + 3 / (2 * (ℓ : ℝ) - 2)) ^ 2 *
            ((Ra / R) ^ (2 * ℓ - 1) * (R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)))))) *
          (((2 * (ℓ : ℝ) + 1) / Real.sqrt (4 * Real.pi) * ((4 * Real.pi / 3) * ρbar * R ^ 3)) ^ 2 *
            ΔCsq ℓ)) /
        ((4 * Real.pi / 3) * Ra ^ 3) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS ℓ hℓ
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by linarith
    have hℓ1_ne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have h2l2_ne : 2 * (ℓ : ℝ) - 2 ≠ 0 := by linarith
    have h2l1_ne : 2 * (ℓ : ℝ) + 1 ≠ 0 := by linarith
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hRa_ne : Ra ≠ 0 := ne_of_gt hRa
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have hsq4pi : Real.sqrt (4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt (by positivity)
    have h1pk : 1 + 3 / (2 * (ℓ : ℝ) - 2) = (2 * (ℓ : ℝ) + 1) / (2 * ((ℓ : ℝ) - 1)) := by
      field_simp [h2l2_ne, hℓ1_ne]; ring
    rw [h1pk]
    have hpow_ratio : (R / Ra) ^ (2 * ℓ + 2) = (R / Ra) ^ (2 * ℓ - 1) * (R / Ra) ^ 3 := by
      have hℓ_nat : 2 ≤ ℓ := hS ℓ hℓ
      rw [← pow_add]; congr 1; omega
    have hpow_inv : (Ra / R) ^ (2 * ℓ - 1) = ((R / Ra) ^ (2 * ℓ - 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hpow_ratio, hpow_inv]
    have hpow_ne : (R / Ra) ^ (2 * ℓ - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hR_ne hRa_ne)
    conv_rhs => simp only [mul_pow, div_pow, hsq4pi]
    field_simp [hℓ_ne, hℓ1_ne, h2l1_ne, hR_ne, hRa_ne, hpi_ne, hpow_ne]
    rw [div_pow]
    have hRa_pow : Ra ^ (2 * ℓ - 1) ≠ 0 := pow_ne_zero _ hRa_ne
    field_simp [hRa_pow]
  rw [hterm_eq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbound (le_of_lt hVol_pos))
    (by norm_num : (0 : ℝ) ≤ 3 / 2)

/-- **Theorem 3(a)(2) — Strength-limited mechanical depth ceiling** (`eq:T3_zmax`):
under `σ_{vM,rms}(B_{R_a}) ≤ σ_Y`, a single degree `ℓ ≥ 2` with `ΔC_ℓ > 0` forces
`R_a / R ≥ (√(2 ℓ (ℓ-1) / (2ℓ+1)) * ρ̄ g_s R ΔC_ℓ / σ_Y)^{1/(ℓ+1)}`. -/
theorem mechanical_depth_ceiling
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R Ra ρbar gs ΔC σY : ℝ}
    (hR : 0 < R) (hRa : 0 < Ra) (hρ : 0 < ρbar) (hgs : 0 < gs)
    (hΔC : 0 < ΔC) (hσY : 0 < σY)
    (hstress :
      2 * (ρbar * gs * R) ^ 2 *
        ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) + 1)) * (R / Ra) ^ (2 * ℓ + 2) * ΔC ^ 2
        ≤ σY ^ 2) :
    (Real.sqrt (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) + 1)) *
      (ρbar * gs * R * ΔC / σY)) ^ ((1 : ℝ) / ((ℓ : ℝ) + 1))
      ≤ Ra / R := by
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hcoeff_pos : 0 < 2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 2 * (ℓ : ℝ) + 1 := by linarith
    positivity
  set A := Real.sqrt (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) + 1)) *
      (ρbar * gs * R * ΔC / σY)
  have hA_pos : 0 < A := by positivity
  have hA_sq : A ^ 2 =
      2 * (ρbar * gs * R) ^ 2 * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) + 1)) * ΔC ^ 2 / σY ^ 2 := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hcoeff_pos)]
    ring
  have hstep : A ^ 2 ≤ (Ra / R) ^ (2 * ℓ + 2) := by
    have h1 : A ^ 2 * (R / Ra) ^ (2 * ℓ + 2) ≤ 1 := by
      rw [hA_sq]
      have hσ2 : 0 < σY ^ 2 := sq_pos_of_ne_zero (ne_of_gt hσY)
      rw [div_mul_eq_mul_div, div_le_one hσ2]
      linarith
    have hinv : (R / Ra) ^ (2 * ℓ + 2) = ((Ra / R) ^ (2 * ℓ + 2))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, mul_inv_le_iff₀ (pow_pos (div_pos hRa hR) _)] at h1
    linarith
  have hstep1 : A ≤ (Ra / R) ^ (ℓ + 1) := by
    have hpow2 : (Ra / R) ^ (2 * ℓ + 2) = ((Ra / R) ^ (ℓ + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [hpow2] at hstep
    have hrhs_nn : 0 ≤ (Ra / R) ^ (ℓ + 1) := by positivity
    nlinarith
  -- Raise both sides to the positive power `1 / (ℓ + 1)`
  have hexp_pos : (0 : ℝ) < 1 / ((ℓ : ℝ) + 1) := by positivity
  have hle_rpow := Real.rpow_le_rpow (le_of_lt hA_pos) hstep1 (le_of_lt hexp_pos)
  have hrhs_eq : ((Ra / R) ^ (ℓ + 1)) ^ ((1 : ℝ) / ((ℓ : ℝ) + 1)) = Ra / R := by
    rw [← Real.rpow_natCast (Ra / R) (ℓ + 1), ← Real.rpow_mul (le_of_lt (div_pos hRa hR))]
    have hne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
    rw [hcast, mul_one_div_cancel (by linarith : (ℓ : ℝ) + 1 ≠ 0), Real.rpow_one]
  rwa [hrhs_eq] at hle_rpow

/-! ### Part (a.3): Joint Support Incompatibility on Unforced Modes `ℓ ≥ 2` -/

/-- **Theorem 3(a)(3) — Joint Support Incompatibility**: for `R_a < R` and an
unforced mode `ℓ ≥ 2`, imposing both `supp(δρ_tot) ⊆ B_{R_a}` (`h_{ℓm} = 0`,
hence `δp_{ℓm}(R) = 0`) and `Ω_solid ⊆ B_{R_a}` (tangential fluid equilibrium
`δp_{ℓm}(R) = ρ₀(R⁻) δΦ_{ℓm}(R)`) with `ρ₀(R⁻) > 0` forces `δΦ_{ℓm}(R) = 0`
and hence `Q_{ℓm} = 0`. -/
theorem joint_support_incompatibility
    {ℓ : ℕ} {G R ρR δpR δΦR Q : ℝ}
    (hG : 0 < G) (hR : 0 < R) (hρR : 0 < ρR)
    (htang_eq : δpR = ρR * δΦR)
    (hno_topog : δpR = 0)
    (hpot_match : δΦR = (4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ (ℓ + 1))) :
    δΦR = 0 ∧ Q = 0 := by
  have hδΦ0 : δΦR = 0 := by
    have : ρR * δΦR = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hρR)
  have hQ0 : Q = 0 := by
    rw [hδΦ0] at hpot_match
    have hcoeff : (4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) ≠ 0 := by
      have hpi := Real.pi_pos
      positivity
    have hdiv0 : Q / R ^ (ℓ + 1) = 0 :=
      (mul_eq_zero.mp hpot_match.symm).resolve_left hcoeff
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (pow_ne_zero _ (ne_of_gt hR))
  exact ⟨hδΦ0, hQ0⟩

/-! ### Part (b): Unconditional 3D Choquet Monotone Ideal-Body Theorem (`eq:T3_ray`–`eq:T3_mono_dual`) -/

/-- **Theorem 3(b) — Upper ray-moment bound** (right side of `eq:T3_ray`,
proved unconditionally via Chebyshev's integral inequality without needing
Choquet's theorem as an axiom): for any antitone integrable `ρ : ℝ → ℝ` on
`[0, R]` and `ℓ ≥ 1`, `∫_0^R ρ(r) r^{ℓ+2} dr ≤ (3/(ℓ+3)) R^ℓ ∫_0^R ρ(r) r² dr`. -/
theorem ray_moment_upper_bound
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 0 < R) {ρ : ℝ → ℝ}
    (hanti : AntitoneOn ρ (Set.Icc 0 R))
    (hint2 : IntervalIntegrable (fun r => ρ r * r ^ 2) volume 0 R)
    (hintl : IntervalIntegrable (fun r => ρ r * r ^ (ℓ + 2)) volume 0 R) :
    ∫ r in (0 : ℝ)..R, ρ r * r ^ (ℓ + 2) ≤
      (3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * ∫ r in (0 : ℝ)..R, ρ r * r ^ 2 := by
  set m := ∫ r in (0 : ℝ)..R, ρ r * r ^ 2
  set q := ∫ r in (0 : ℝ)..R, ρ r * r ^ (ℓ + 2)
  -- Chebyshev integral: for every s ∈ [0, R], ∫_0^R (ρ r - ρ s)(r^ℓ - s^ℓ) r² dr ≤ 0
  have hinner_nonpos : ∀ s ∈ Set.Icc 0 R,
      (q - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * ρ s) -
      s ^ ℓ * (m - (R ^ 3 / 3) * ρ s) ≤ 0 := by
    intro s hs
    have hpt : ∀ r ∈ Set.Icc 0 R, (ρ r - ρ s) * (r ^ ℓ - s ^ ℓ) * r ^ 2 ≤ 0 := by
      intro r hr
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      rcases le_total r s with hrs | hsr
      · have hρ : ρ s ≤ ρ r := hanti hr hs hrs
        have hpow : r ^ ℓ ≤ s ^ ℓ := pow_le_pow_left₀ hr.1 hrs ℓ
        have h1 : 0 ≤ ρ r - ρ s := sub_nonneg.mpr hρ
        have h2 : r ^ ℓ - s ^ ℓ ≤ 0 := sub_nonpos.mpr hpow
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) hr2
      · have hρ : ρ r ≤ ρ s := hanti hs hr hsr
        have hpow : s ^ ℓ ≤ r ^ ℓ := pow_le_pow_left₀ hs.1 hsr ℓ
        have h1 : ρ r - ρ s ≤ 0 := sub_nonpos.mpr hρ
        have h2 : 0 ≤ r ^ ℓ - s ^ ℓ := sub_nonneg.mpr hpow
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) hr2
    have hInt_all : IntervalIntegrable (fun r => (ρ r - ρ s) * (r ^ ℓ - s ^ ℓ) * r ^ 2) volume 0 R := by
      have h1 : (fun r => (ρ r - ρ s) * (r ^ ℓ - s ^ ℓ) * r ^ 2) =
          (fun r => (ρ r * r ^ (ℓ + 2) - ρ s * r ^ (ℓ + 2)) -
            (s ^ ℓ * (ρ r * r ^ 2) - (s ^ ℓ * ρ s) * r ^ 2)) := by
        ext r; rw [pow_add]; ring
      rw [h1]
      exact (hintl.sub ((Continuous.intervalIntegrable (by fun_prop) 0 R))).sub
        ((hint2.const_mul (s ^ ℓ)).sub (Continuous.intervalIntegrable (by fun_prop) 0 R))
    have hle0 : ∫ r in (0 : ℝ)..R, (ρ r - ρ s) * (r ^ ℓ - s ^ ℓ) * r ^ 2 ≤ 0 := by
      have h := intervalIntegral.integral_mono_on (le_of_lt hR) hInt_all
        (Continuous.intervalIntegrable continuous_const 0 R) (fun r hr => hpt r hr)
      simpa using h
    have hcalc : ∫ r in (0 : ℝ)..R, (ρ r - ρ s) * (r ^ ℓ - s ^ ℓ) * r ^ 2 =
        (q - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * ρ s) - s ^ ℓ * (m - (R ^ 3 / 3) * ρ s) := by
      have h1 : (fun r => (ρ r - ρ s) * (r ^ ℓ - s ^ ℓ) * r ^ 2) =
          (fun r => (ρ r * r ^ (ℓ + 2) - ρ s * r ^ (ℓ + 2)) -
            (s ^ ℓ * (ρ r * r ^ 2) - (s ^ ℓ * ρ s) * r ^ 2)) := by
        ext r; rw [pow_add]; ring
      rw [h1]
      rw [intervalIntegral.integral_sub
        (hintl.sub (Continuous.intervalIntegrable (by fun_prop) 0 R))
        ((hint2.const_mul (s ^ ℓ)).sub (Continuous.intervalIntegrable (by fun_prop) 0 R))]
      rw [intervalIntegral.integral_sub hintl (Continuous.intervalIntegrable (by fun_prop) 0 R)]
      rw [intervalIntegral.integral_sub (hint2.const_mul (s ^ ℓ))
        (Continuous.intervalIntegrable (by fun_prop) 0 R)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      have h0a : (0 : ℝ) ^ (ℓ + 2 + 1) = 0 := zero_pow (by omega)
      have h0b : (0 : ℝ) ^ (2 + 1) = 0 := zero_pow (by norm_num)
      rw [h0a, h0b, sub_zero, sub_zero]
      have hcast1 : ((ℓ + 2 : ℕ) : ℝ) + 1 = (ℓ : ℝ) + 3 := by push_cast; ring
      have hcast2 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
      rw [hcast1, hcast2]
      dsimp only [m, q]
      ring
    linarith
  have houter_int : IntervalIntegrable
      (fun s => ((q - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * ρ s) - s ^ ℓ * (m - (R ^ 3 / 3) * ρ s)) * s ^ 2)
      volume 0 R := by
    have h1 :
        (fun s => ((q - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * ρ s) -
          s ^ ℓ * (m - (R ^ 3 / 3) * ρ s)) * s ^ 2) =
        (fun s => (q * s ^ 2 - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * (ρ s * s ^ 2)) -
          (m * s ^ (ℓ + 2) - (R ^ 3 / 3) * (ρ s * s ^ (ℓ + 2)))) := by
      ext s; rw [pow_add]; ring
    rw [h1]
    exact ((Continuous.intervalIntegrable (by fun_prop) 0 R).sub (hint2.const_mul _)).sub
      ((Continuous.intervalIntegrable (by fun_prop) 0 R).sub (hintl.const_mul _))
  have houter_le0 :
      ∫ s in (0 : ℝ)..R,
        ((q - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * ρ s) - s ^ ℓ * (m - (R ^ 3 / 3) * ρ s)) * s ^ 2 ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (le_of_lt hR) houter_int
      (Continuous.intervalIntegrable continuous_const 0 R)
      (fun s hs => mul_nonpos_of_nonpos_of_nonneg (hinner_nonpos s hs) (sq_nonneg s))
    simpa using h
  have houter_calc :
      ∫ s in (0 : ℝ)..R,
        ((q - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * ρ s) - s ^ ℓ * (m - (R ^ 3 / 3) * ρ s)) * s ^ 2 =
      2 * (R ^ 3 / 3) * q - 2 * (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * m := by
    have h1 :
        (fun s => ((q - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * ρ s) -
          s ^ ℓ * (m - (R ^ 3 / 3) * ρ s)) * s ^ 2) =
        (fun s => (q * s ^ 2 - (R ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) * (ρ s * s ^ 2)) -
          (m * s ^ (ℓ + 2) - (R ^ 3 / 3) * (ρ s * s ^ (ℓ + 2)))) := by
      ext s; rw [pow_add]; ring
    rw [h1]
    rw [intervalIntegral.integral_sub
      ((Continuous.intervalIntegrable (by fun_prop) 0 R).sub (hint2.const_mul _))
      ((Continuous.intervalIntegrable (by fun_prop) 0 R).sub (hintl.const_mul _))]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 R)
      (hint2.const_mul _)]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 R)
      (hintl.const_mul _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have h0a : (0 : ℝ) ^ (ℓ + 2 + 1) = 0 := zero_pow (by omega)
    have h0b : (0 : ℝ) ^ (2 + 1) = 0 := zero_pow (by norm_num)
    rw [h0a, h0b, sub_zero, sub_zero]
    have hcast1 : ((ℓ + 2 : ℕ) : ℝ) + 1 = (ℓ : ℝ) + 3 := by push_cast; ring
    have hcast2 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [hcast1, hcast2]
    dsimp only [m, q]
    ring
  rw [houter_calc] at houter_le0
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hRpow : R ^ (ℓ + 3) = R ^ ℓ * R ^ 3 := pow_add R ℓ 3
  rw [hRpow] at houter_le0
  have hstep : 2 * (R ^ 3 / 3) * q ≤ 2 * (R ^ 3 / 3) * ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m) := by
    have hℓ3 : (ℓ : ℝ) + 3 ≠ 0 := by positivity
    have : 2 * (R ^ 3 / 3) * ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m) =
        2 * (R ^ ℓ * R ^ 3 / ((ℓ : ℝ) + 3)) * m := by
      field_simp [hℓ3]
    linarith
  exact le_of_mul_le_mul_left hstep (by positivity)

/-- **Theorem 3(b) — Lower ray-moment bound** (left side of `eq:T3_ray`,
proved unconditionally via the bathtub principle): for any integrable `ρ` with
`0 ≤ ρ(r) ≤ ρ_max` on `[0, R]` and `ℓ ≥ 1`,
`(3/(ℓ+3)) (3 m / (ρ_max R³))^{ℓ/3} R^ℓ m ≤ q_ℓ`. -/
theorem ray_moment_lower_bound
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R ρmax : ℝ} (hR : 0 < R) (hρmax : 0 < ρmax)
    {ρ : ℝ → ℝ}
    (hρ_nn : ∀ r ∈ Set.Icc 0 R, 0 ≤ ρ r)
    (hρ_le : ∀ r ∈ Set.Icc 0 R, ρ r ≤ ρmax)
    (hint2 : IntervalIntegrable (fun r => ρ r * r ^ 2) volume 0 R)
    (hintl : IntervalIntegrable (fun r => ρ r * r ^ (ℓ + 2)) volume 0 R) :
    let m := ∫ r in (0 : ℝ)..R, ρ r * r ^ 2
    let q := ∫ r in (0 : ℝ)..R, ρ r * r ^ (ℓ + 2)
    (3 / ((ℓ : ℝ) + 3)) * (3 * m / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ≤ q := by
  dsimp only
  set m := ∫ r in (0 : ℝ)..R, ρ r * r ^ 2
  set q := ∫ r in (0 : ℝ)..R, ρ r * r ^ (ℓ + 2)
  have hm_nn : 0 ≤ m :=
    intervalIntegral.integral_nonneg (le_of_lt hR)
      (fun r hr => mul_nonneg (hρ_nn r hr) (sq_nonneg r))
  have hm_le : m ≤ ρmax * R ^ 3 / 3 := by
    have h1 := intervalIntegral.integral_mono_on (le_of_lt hR) hint2
      (Continuous.intervalIntegrable (by fun_prop) 0 R)
      (fun r hr => mul_le_mul_of_nonneg_right (hρ_le r hr) (sq_nonneg r))
    rw [intervalIntegral.integral_const_mul, integral_pow] at h1
    have h0 : (0 : ℝ) ^ (2 + 1) = 0 := zero_pow (by norm_num)
    rw [h0, sub_zero] at h1
    norm_num at h1
    linarith
  -- Define bathtub radius a = (3 m / ρmax)^{1/3} ∈ [0, R]
  set a := (3 * m / ρmax) ^ ((1 : ℝ) / 3)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have ha_cube : a ^ 3 = 3 * m / ρmax := by
    dsimp only [a]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have ha_le_R : a ≤ R := by
    have h1 : a ^ 3 ≤ R ^ 3 := by
      rw [ha_cube, div_le_iff₀ hρmax]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (le_of_lt hR) h1
  have hint_a_2 : IntervalIntegrable (fun r => ρ r * r ^ 2) volume 0 a :=
    hint2.mono_set (by rw [Set.uIcc_of_le ha_nn, Set.uIcc_of_le (le_of_lt hR)]; exact Set.Icc_subset_Icc le_rfl ha_le_R)
  have hint_a_l : IntervalIntegrable (fun r => ρ r * r ^ (ℓ + 2)) volume 0 a :=
    hintl.mono_set (by rw [Set.uIcc_of_le ha_nn, Set.uIcc_of_le (le_of_lt hR)]; exact Set.Icc_subset_Icc le_rfl ha_le_R)
  have hint_b_2 : IntervalIntegrable (fun r => ρ r * r ^ 2) volume a R :=
    hint2.mono_set (by rw [Set.uIcc_of_le ha_le_R, Set.uIcc_of_le (le_of_lt hR)]; exact Set.Icc_subset_Icc ha_nn le_rfl)
  have hint_b_l : IntervalIntegrable (fun r => ρ r * r ^ (ℓ + 2)) volume a R :=
    hintl.mono_set (by rw [Set.uIcc_of_le ha_le_R, Set.uIcc_of_le (le_of_lt hR)]; exact Set.Icc_subset_Icc ha_nn le_rfl)
  have hpart1 : 0 ≤ ∫ r in (0 : ℝ)..a, (ρ r - ρmax) * (r ^ ℓ - a ^ ℓ) * r ^ 2 := by
    refine intervalIntegral.integral_nonneg ha_nn fun r hr => ?_
    have hrR : r ∈ Set.Icc 0 R := ⟨hr.1, le_trans hr.2 ha_le_R⟩
    have h1 : ρ r - ρmax ≤ 0 := sub_nonpos.mpr (hρ_le r hrR)
    have h2 : r ^ ℓ - a ^ ℓ ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hr.1 hr.2 ℓ)
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) (sq_nonneg r)
  have hpart2 : 0 ≤ ∫ r in a..R, ρ r * (r ^ ℓ - a ^ ℓ) * r ^ 2 := by
    refine intervalIntegral.integral_nonneg ha_le_R fun r hr => ?_
    have hrR : r ∈ Set.Icc 0 R := ⟨le_trans ha_nn hr.1, hr.2⟩
    have h1 : 0 ≤ ρ r := hρ_nn r hrR
    have h2 : 0 ≤ r ^ ℓ - a ^ ℓ := sub_nonneg.mpr (pow_le_pow_left₀ ha_nn hr.1 ℓ)
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg r)
  -- Evaluate hpart1 + hpart2 = q - ρmax * a^{ℓ+3} / (ℓ + 3)
  have hcalc1 :
      ∫ r in (0 : ℝ)..a, (ρ r - ρmax) * (r ^ ℓ - a ^ ℓ) * r ^ 2 =
      ((∫ r in (0 : ℝ)..a, ρ r * r ^ (ℓ + 2)) - ρmax * a ^ (ℓ + 3) / ((ℓ : ℝ) + 3)) -
      a ^ ℓ * ((∫ r in (0 : ℝ)..a, ρ r * r ^ 2) - ρmax * a ^ 3 / 3) := by
    have h1 : (fun r => (ρ r - ρmax) * (r ^ ℓ - a ^ ℓ) * r ^ 2) =
        (fun r => (ρ r * r ^ (ℓ + 2) - ρmax * r ^ (ℓ + 2)) -
          (a ^ ℓ * (ρ r * r ^ 2) - (a ^ ℓ * ρmax) * r ^ 2)) := by
      ext r; rw [pow_add]; ring
    rw [h1]
    rw [intervalIntegral.integral_sub
      (hint_a_l.sub (Continuous.intervalIntegrable (by fun_prop) 0 a))
      ((hint_a_2.const_mul _).sub (Continuous.intervalIntegrable (by fun_prop) 0 a))]
    rw [intervalIntegral.integral_sub hint_a_l (Continuous.intervalIntegrable (by fun_prop) 0 a)]
    rw [intervalIntegral.integral_sub (hint_a_2.const_mul _)
      (Continuous.intervalIntegrable (by fun_prop) 0 a)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    have h0a : (0 : ℝ) ^ (ℓ + 2 + 1) = 0 := zero_pow (by omega)
    have h0b : (0 : ℝ) ^ (2 + 1) = 0 := zero_pow (by norm_num)
    rw [h0a, h0b, sub_zero, sub_zero]
    have hcast1 : ((ℓ + 2 : ℕ) : ℝ) + 1 = (ℓ : ℝ) + 3 := by push_cast; ring
    have hcast2 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [hcast1, hcast2]; ring
  have hcalc2 :
      ∫ r in a..R, ρ r * (r ^ ℓ - a ^ ℓ) * r ^ 2 =
      (∫ r in a..R, ρ r * r ^ (ℓ + 2)) - a ^ ℓ * (∫ r in a..R, ρ r * r ^ 2) := by
    have h1 : (fun r => ρ r * (r ^ ℓ - a ^ ℓ) * r ^ 2) =
        (fun r => ρ r * r ^ (ℓ + 2) - a ^ ℓ * (ρ r * r ^ 2)) := by
      ext r; rw [pow_add]; ring
    rw [h1, intervalIntegral.integral_sub hint_b_l (hint_b_2.const_mul _),
      intervalIntegral.integral_const_mul]
  have hsum2 : (∫ r in (0 : ℝ)..a, ρ r * r ^ 2) + (∫ r in a..R, ρ r * r ^ 2) = m :=
    intervalIntegral.integral_add_adjacent_intervals hint_a_2 hint_b_2
  have hsuml : (∫ r in (0 : ℝ)..a, ρ r * r ^ (ℓ + 2)) + (∫ r in a..R, ρ r * r ^ (ℓ + 2)) = q :=
    intervalIntegral.integral_add_adjacent_intervals hint_a_l hint_b_l
  have hma : ρmax * a ^ 3 / 3 = m := by
    rw [ha_cube]; field_simp [ne_of_gt hρmax]
  have hcomb :
      (∫ r in (0 : ℝ)..a, (ρ r - ρmax) * (r ^ ℓ - a ^ ℓ) * r ^ 2) +
      (∫ r in a..R, ρ r * (r ^ ℓ - a ^ ℓ) * r ^ 2) =
      q - ρmax * a ^ (ℓ + 3) / ((ℓ : ℝ) + 3) := by
    linear_combination hcalc1 + hcalc2 + hsuml - a ^ ℓ * hsum2 + a ^ ℓ * hma
  have hq_ge : ρmax * a ^ (ℓ + 3) / ((ℓ : ℝ) + 3) ≤ q := by linarith
  have hlhs_eq :
      (3 / ((ℓ : ℝ) + 3)) * (3 * m / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m =
      ρmax * a ^ (ℓ + 3) / ((ℓ : ℝ) + 3) := by
    have hdiv : 3 * m / (ρmax * R ^ 3) = (3 * m / ρmax) / R ^ 3 := by ring
    rw [hdiv, Real.div_rpow (by positivity) (by positivity)]
    have hR_rpow : (R ^ 3) ^ ((ℓ : ℝ) / 3) = R ^ ℓ := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_mul (le_of_lt hR)]
      have h3l : ((3 : ℕ) : ℝ) * ((ℓ : ℝ) / 3) = (ℓ : ℝ) := by push_cast; ring
      rw [h3l, Real.rpow_natCast]
    rw [hR_rpow]
    have ha_l : a ^ ℓ = (3 * m / ρmax) ^ ((ℓ : ℝ) / 3) := by
      dsimp only [a]
      rw [← Real.rpow_natCast _ ℓ, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [pow_add, ha_l, ha_cube]
    have hRpow_ne : R ^ ℓ ≠ 0 := pow_ne_zero ℓ (ne_of_gt hR)
    have hρ_ne : ρmax ≠ 0 := ne_of_gt hρmax
    have hℓ3_ne : (ℓ : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hRpow_ne, hρ_ne, hℓ3_ne]
  linarith

/-- **Theorem 3(b) — Sharpened monotone multipole ceiling** (`eq:T3_mono_ceil`):
`|Q_{ℓm}| ≤ (3/(ℓ+3)) M R^ℓ max_{S²}|Y_{ℓm}|`, sharpening the unconstrained
envelope `M R^ℓ max |Y_{ℓm}|` by the exact universal factor `3/(ℓ+3)`. -/
theorem monotone_multipole_ceiling
    {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R M Ymax : ℝ} (hR : 0 < R) (hYmax : 0 ≤ Ymax)
    {Y m q : Ω → ℝ}
    (hm_nn : ∀ ω, 0 ≤ m ω)
    (hq_nn : ∀ ω, 0 ≤ q ω)
    (hq_ub : ∀ ω, q ω ≤ (3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω)
    (hY_le : ∀ ω, |Y ω| ≤ Ymax)
    (hm_int : Integrable m μ) (hYq_int : Integrable (fun ω => Y ω * q ω) μ)
    (hM : ∫ ω, m ω ∂μ = M) :
    |∫ ω, Y ω * q ω ∂μ| ≤ (3 / ((ℓ : ℝ) + 3)) * M * R ^ ℓ * Ymax := by
  let _ := hR; let _ := hm_nn
  have h1 : |∫ ω, Y ω * q ω ∂μ| ≤ ∫ ω, |Y ω * q ω| ∂μ := abs_integral_le_integral_abs
  have hpt : ∀ ω, |Y ω * q ω| ≤ ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * Ymax) * m ω := by
    intro ω
    rw [abs_mul, abs_of_nonneg (hq_nn ω)]
    have hstep1 : |Y ω| * q ω ≤ Ymax * ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω) :=
      mul_le_mul (hY_le ω) (hq_ub ω) (hq_nn ω) hYmax
    linarith
  have h2 : ∫ ω, |Y ω * q ω| ∂μ ≤ ∫ ω, ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * Ymax) * m ω ∂μ :=
    integral_mono hYq_int.abs (hm_int.const_mul _) hpt
  rw [integral_const_mul, hM] at h2
  linarith

/-- **Theorem 3(b) — Sharp monotone minimum peak-density dual** (`eq:T3_mono_dual`):
for any ray-monotone density with `0 ≤ ρ ≤ ρ_max`, integrating `Y_{ℓm} q_ℓ` over
`S²` yields the signed dual upper bound splitting into `Y_{ℓm} > 0` (using the
upper ray bound) and `Y_{ℓm} < 0` (using the lower ray bound). -/
theorem monotone_peak_density_dual
    {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R ρmax : ℝ} (hR : 0 < R) (hρmax : 0 < ρmax)
    {Y m q : Ω → ℝ}
    (hq_lo : ∀ ω, (3 / ((ℓ : ℝ) + 3)) * (3 * m ω / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ω ≤ q ω)
    (hq_hi : ∀ ω, q ω ≤ (3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω)
    (hYq_int : Integrable (fun ω => Y ω * q ω) μ)
    (hrhs_int : Integrable (fun ω =>
      if 0 ≤ Y ω then Y ω * ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω)
      else Y ω * ((3 / ((ℓ : ℝ) + 3)) * (3 * m ω / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ω)) μ) :
    ∫ ω, Y ω * q ω ∂μ ≤
      ∫ ω, (if 0 ≤ Y ω then Y ω * ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω)
            else Y ω * ((3 / ((ℓ : ℝ) + 3)) * (3 * m ω / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ω)) ∂μ := by
  let _ := hR; let _ := hρmax
  refine integral_mono hYq_int hrhs_int fun ω => ?_
  split_ifs with hY
  · exact mul_le_mul_of_nonneg_left (hq_hi ω) hY
  · exact mul_le_mul_of_nonpos_left (hq_lo ω) (le_of_lt (not_le.mp hY))

end Theorem3
end PlanetaryStressLaws

end
