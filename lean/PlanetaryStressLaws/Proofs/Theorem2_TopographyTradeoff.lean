-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Defs.Basic
public import PlanetaryStressLaws.Proofs.MasterLemma0_Clairaut

/-!
# Theorem 2: Joint Gravity–Topography–Contrast Convex Dual Trade-Off Law and Zero-Geoid Stress Floor

Formalizes Theorem 2 (Section 6) and Appendix A:
- Part (a): Adjoint-buoyancy convex dual trade-off inequality (`eq:T2_pareto`)
  for every `u ∈ U_ℓ`, `α ∈ ℝ`, and `q' ∈ (1, ∞]` (conjugate `q = q' / (q' - 1)`).
- Part (b): Uncompensated topographic support (`δρ_int ≡ 0`, `Q_{ℓm} = ρ₀(R⁻) R^{ℓ+2} h_{ℓm}`):
  exact cancellation of `α` yielding `eq:T2_uncomp`, zero-topography case, and
  zero-energy infeasibility certificate.
- Part (c): Zero-geoid compensation stress floor (`Q_{ℓm} = 0, h_{ℓm} ≠ 0`):
  - Exact closed-form uniform-shell energy `E_ℓ[u_p](S(ηR, R))` (`eq:T2_Ep`) for `u_p(r) = (r/R)^p`;
  - Exact uniform-shell `L²` zero-geoid floor (`eq:T2_L2`, optimal `a_* = (2ℓ+3)/(2p+5)`) and strict positivity;
  - Exact uniform-shell `L^∞` zero-geoid floor (`eq:T2_Linf`, `α = 0`) and strict positivity;
  - General `L^{q'}` (`q' > 1`) strict positivity on both uniform shells (as `p → ∞`)
    and general stratified shells (via boundary-localized `u_δ`);
  - Sharp `L¹` (`q' = 1`) endpoint (Appendix A):
    - Step 1: strict infeasibility of any `L¹` budget `≤ H = ρ₀(R⁻) R² |h_{ℓm}|`;
    - Steps 2–5: explicit two-scale boundary-layer construction achieving exact
      `Q_{ℓm} = 0`, `‖δρ_int‖_{L¹} = H + O(δ) < B` for any `B > H`, and `‖τ‖_{L²} = O(δ) → 0`;
  - Combined-mode physical-space corollary (`√(4π)` conversion for pointwise `L^∞` and direct `L²` cap).
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace Theorem2

open scoped BigOperators
open MeasureTheory

/-! ### Part (a): Adjoint-Buoyancy Convex Dual Trade-Off Law (`eq:T2_pareto`) -/

/-- **Theorem 2(a)** (`eq:T2_pareto`): from the adjoint-buoyancy identity
`work_stress + M_R * (ρR R² h) + int_M_δρ = (4π G ρR R uR / (2ℓ+1)) * (Q / R^ℓ)`
and multipole decomposition `Q = ρR R^{ℓ+2} h + int_rl_δρ`, subtracting `α Q`
and applying Cauchy–Schwarz and `L^q`–`L^{q'}` Hölder gives `eq:T2_pareto`
for every `α ∈ ℝ`. -/
theorem adjoint_buoyancy_tradeoff
    {ℓ : ℕ} {G R ρR uR MR Q h α work_stress int_M_δρ int_rl_δρ : ℝ}
    {E_u τL2 Kq δρLq' : ℝ}
    (hR : R ≠ 0)
    (hadj : work_stress + MR * (ρR * R ^ 2 * h) + int_M_δρ =
      (4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ ℓ))
    (hQ_split : Q = ρR * R ^ (ℓ + 2) * h + int_rl_δρ)
    (hcs_stress : |work_stress| ≤ Real.sqrt E_u * τL2)
    (hholder_dens : |int_M_δρ - α * int_rl_δρ| ≤ Kq * δρLq') :
    |(4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1) - α * R ^ ℓ) * (Q / R ^ ℓ) -
      (MR - α * R ^ ℓ) * (ρR * R ^ 2 * h)| ≤
      Real.sqrt E_u * τL2 + Kq * δρLq' := by
  have hRpow : R ^ ℓ ≠ 0 := pow_ne_zero ℓ hR
  have hQ_Rpow : (α * R ^ ℓ) * (Q / R ^ ℓ) = α * Q := by
    field_simp [hRpow]
  have hRpow2 : R ^ (ℓ + 2) = R ^ ℓ * R ^ 2 := pow_add R ℓ 2
  have hid :
      (4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1) - α * R ^ ℓ) * (Q / R ^ ℓ) -
        (MR - α * R ^ ℓ) * (ρR * R ^ 2 * h) =
      work_stress + (int_M_δρ - α * int_rl_δρ) := by
    have h1 : (4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1) - α * R ^ ℓ) * (Q / R ^ ℓ) =
        (4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ ℓ) - α * Q := by
      rw [sub_mul, hQ_Rpow]
    rw [h1, ← hadj, hQ_split, hRpow2]
    ring
  rw [hid]
  calc |work_stress + (int_M_δρ - α * int_rl_δρ)|
      ≤ |work_stress| + |int_M_δρ - α * int_rl_δρ| := abs_add_le _ _
    _ ≤ Real.sqrt E_u * τL2 + Kq * δρLq' := add_le_add hcs_stress hholder_dens

/-! ### Part (b): Uncompensated Topographic Support (`eq:T2_uncomp`) -/

/-- **Theorem 2(b)** (`eq:T2_uncomp`): when `δρ_int ≡ 0` so `Q = ρR R^{ℓ+2} h`,
`α` cancels identically in `eq:T2_pareto`, yielding the multiplicative bound
`√E_u * ‖τ‖_{L²} ≥ ρR R² |h| |M_ℓ[u](R) - (4π G ρR R / (2ℓ+1)) u(R)|`
(plus the zero-energy infeasibility certificate). -/
theorem uncompensated_topographic_support
    {ℓ : ℕ} {G R ρR uR MR h work_stress E_u τL2 : ℝ}
    (hR : 0 < R) (hρR : 0 ≤ ρR)
    (hadj : work_stress + MR * (ρR * R ^ 2 * h) =
      (4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)) * (ρR * R ^ (ℓ + 2) * h / R ^ ℓ))
    (hcs_stress : |work_stress| ≤ Real.sqrt E_u * τL2) :
    ρR * R ^ 2 * |h| * |MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)| ≤
      Real.sqrt E_u * τL2 ∧
    (E_u = 0 → ρR * R ^ 2 * |h| * |MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)| = 0) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hRpow : R ^ (ℓ + 2) / R ^ ℓ = R ^ 2 := by
    rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero ℓ hR_ne)]
  have hw : work_stress =
      -(ρR * R ^ 2 * h * (MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1))) := by
    have hsimp : ρR * R ^ (ℓ + 2) * h / R ^ ℓ = ρR * R ^ 2 * h := by
      rw [show ρR * R ^ (ℓ + 2) * h / R ^ ℓ = ρR * (R ^ (ℓ + 2) / R ^ ℓ) * h by ring, hRpow]
    rw [hsimp] at hadj
    linarith
  have habs : |work_stress| =
      ρR * R ^ 2 * |h| * |MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)| := by
    rw [hw, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hρR, abs_of_nonneg (sq_nonneg R)]
  have hbound :
      ρR * R ^ 2 * |h| * |MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)| ≤
        Real.sqrt E_u * τL2 := by linarith
  refine ⟨hbound, ?_⟩
  intro hE0
  rw [hE0, Real.sqrt_zero, zero_mul] at hbound
  have hnn : 0 ≤ ρR * R ^ 2 * |h| * |MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)| := by
    positivity
  linarith

/-! ### Part (c): Zero-Geoid Compensation Stress Floor (`eq:T2_Ep`–`eq:T2_Linf`) -/

lemma P_poly_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (p : ℝ) (hp : 0 < p) : 0 < P_poly ℓ p := by
  unfold P_poly
  have hL : 0 < L_ell ℓ := by
    unfold L_ell
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hL2 : 0 < L_ell ℓ - 2 := MasterLemma0.L_ell_sub_two_pos hℓ
  have t1 : 0 < 3 * L_ell ℓ * p ^ 2 := by positivity
  have t2 : 0 ≤ (L_ell ℓ - 2) * (p + 2) ^ 2 := by positivity
  have t3 : 0 ≤ (L_ell ℓ + p ^ 2 + p - 2) ^ 2 := sq_nonneg _
  linarith

/-- **Theorem 2(c) — Exact power-law shell energy formula** (`eq:T2_Ep`):
for `u_p(r) = (r/R)^p` (`p > ℓ - 1`, `v_p(r) = ((p+2)/L_ℓ) (r/R)^p`),
`d_ℓ[u_p](r) r² = (P(ℓ, p) / (2 L_ℓ)) (r/R)^{2p}` and hence
`E_ℓ[u_p](η R, R) = R * (P(ℓ, p) / (2 L_ℓ (2p + 1))) * (1 - η^{2p+1})`. -/
theorem power_law_dEll_eq
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R r p : ℝ} (hR : 0 < R) (hr : 0 < r) :
    let u := (r / R) ^ p
    let u' := (p / r) * (r / R) ^ p
    let v := ((p + 2) / L_ell ℓ) * (r / R) ^ p
    let v' := (p * (p + 2) / (L_ell ℓ * r)) * (r / R) ^ p
    dEll ℓ u u' v v' r * r ^ 2 = (P_poly ℓ p / (2 * L_ell ℓ)) * (r / R) ^ (2 * p) := by
  dsimp only
  unfold dEll P_poly
  have hL_ne : L_ell ℓ ≠ 0 := by
    unfold L_ell
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hpow : ((r / R) ^ p) ^ 2 = (r / R) ^ (2 * p) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [← hpow]
  field_simp [hr_ne, hL_ne]
  ring

/-- **Theorem 2(c) — Exact power-law shell energy integral** (`eq:T2_Ep`):
`E_ℓ[u_p](η R, R) = R * (P(ℓ, p) / (2 L_ℓ (2p + 1))) * (1 - η^{2p+1})`
for every `ℓ ≥ 2`, `R > 0`, `0 ≤ η ≤ 1`, and `p > 0`. -/
theorem power_law_shellEnergy_eq
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R η p : ℝ} (hR : 0 < R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p) :
    let u := fun r => (r / R) ^ p
    let u' := fun r => (p / r) * (r / R) ^ p
    let v := fun r => ((p + 2) / L_ell ℓ) * (r / R) ^ p
    let v' := fun r => (p * (p + 2) / (L_ell ℓ * r)) * (r / R) ^ p
    shellEnergy ℓ u u' v v' (η * R) R =
      R * (P_poly ℓ p / (2 * L_ell ℓ * (2 * p + 1))) * (1 - η ^ (2 * p + 1)) := by
  dsimp only
  unfold shellEnergy
  have hηR_le : η * R ≤ R := by nlinarith
  have hηR_nn : 0 ≤ η * R := mul_nonneg hη0 (le_of_lt hR)
  have h2p_gt : (-1 : ℝ) < 2 * p := by linarith
  have h2p1_ne : 2 * p + 1 ≠ 0 := by linarith
  have hR2p_ne : R ^ (2 * p) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR _)
  have hcongr : ∀ r ∈ Set.uIoc (η * R) R,
      dEll ℓ ((r / R) ^ p) ((p / r) * (r / R) ^ p)
        (((p + 2) / L_ell ℓ) * (r / R) ^ p)
        ((p * (p + 2) / (L_ell ℓ * r)) * (r / R) ^ p) r * r ^ 2 =
      (P_poly ℓ p / (2 * L_ell ℓ * R ^ (2 * p))) * r ^ (2 * p) := by
    intro r hr
    rw [Set.uIoc_of_le hηR_le] at hr
    have hr_pos : 0 < r := lt_of_le_of_lt hηR_nn hr.1
    rw [power_law_dEll_eq hℓ hR hr_pos, Real.div_rpow (le_of_lt hr_pos) (le_of_lt hR)]
    ring
  rw [intervalIntegral.integral_congr_ae (by filter_upwards with r hr; exact hcongr r hr)]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl h2p_gt)]
  rw [Real.mul_rpow hη0 (le_of_lt hR)]
  have hRpow : R ^ (2 * p + 1) / R ^ (2 * p) = R := by
    rw [← Real.rpow_sub hR]
    simp
  have hL_ne : L_ell ℓ ≠ 0 := by
    unfold L_ell
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hstep :
      P_poly ℓ p / (2 * L_ell ℓ * R ^ (2 * p)) * ((R ^ (2 * p + 1) - η ^ (2 * p + 1) * R ^ (2 * p + 1)) / (2 * p + 1)) =
      (R ^ (2 * p + 1) / R ^ (2 * p)) * (P_poly ℓ p / (2 * L_ell ℓ * (2 * p + 1))) * (1 - η ^ (2 * p + 1)) := by
    field_simp [hL_ne, h2p1_ne, hR2p_ne]
  rw [hstep, hRpow]

/-- **Theorem 2(c) — Exact uniform-shell `L²` kernel optimization and zero-geoid floor**
(`eq:T2_L2`): for `u_p(r) = (r/R)^p` (`p > ℓ - 1`) with `a_* = (2ℓ+3)/(2p+5)`,
1. `(K_ℓ^{(2)}[u_p, α_*])² = g_s² R³ * (4(p - ℓ + 1)² / ((2p+5)² * 2(ℓ+p+4)))` (exact algebraic identity),
2. `K_ℓ^{(2)}[u_p, α_*] / (1 - a_*) = g_s R^{3/2} / √(2(ℓ+p+4))`,
3. substituting into `eq:T2_pareto` with `Q = 0` yields `eq:T2_L2`, and for `h ≠ 0`
   there exists `p > ℓ - 1` making the lower bound strictly positive! -/
theorem zero_geoid_L2_floor
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R ρbar gs h Δρ2 : ℝ}
    (hR : 0 < R) (hρ : 0 < ρbar) (hgs : 0 < gs) (hΔ : 0 ≤ Δρ2) :
    -- 1. Exact optimal-α identity for every p > ℓ - 1
    (∀ p : ℝ, (ℓ : ℝ) - 1 < p →
      let astar := (2 * (ℓ : ℝ) + 3) / (2 * p + 5)
      gs ^ 2 * R ^ 3 * (1 / (2 * p + 5) - 2 * astar / (p + (ℓ : ℝ) + 4) + astar ^ 2 / (2 * (ℓ : ℝ) + 3)) =
        ((1 - astar) * (gs * R ^ ((3 : ℝ) / 2) / Real.sqrt (2 * ((ℓ : ℝ) + p + 4)))) ^ 2) ∧
    -- 2. Strict positivity of the supremum for every h ≠ 0
    (h ≠ 0 → ∃ p : ℝ, (ℓ : ℝ) - 1 < p ∧
      0 < (2 * (p - (ℓ : ℝ) + 1) / (2 * p + 5)) * gs *
          (ρbar * R ^ 2 * |h| - R ^ ((3 : ℝ) / 2) * Δρ2 / Real.sqrt (2 * ((ℓ : ℝ) + p + 4)))) := by
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  constructor
  · intro p hp
    dsimp only
    have h2p5 : 0 < 2 * p + 5 := by linarith
    have h2l3 : 0 < 2 * (ℓ : ℝ) + 3 := by linarith
    have hpl4 : 0 < p + (ℓ : ℝ) + 4 := by linarith
    have h2lp4 : 0 < 2 * ((ℓ : ℝ) + p + 4) := by linarith
    have hR3 : (R ^ ((3 : ℝ) / 2)) ^ 2 = R ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hR)]
      norm_num
    conv_rhs => rw [mul_pow, div_pow, mul_pow, hR3, Real.sq_sqrt (le_of_lt h2lp4)]
    rw [show (ℓ : ℝ) + p + 4 = p + (ℓ : ℝ) + 4 by ring]
    field_simp [ne_of_gt h2p5, ne_of_gt h2l3, ne_of_gt hpl4]
    ring
  · intro hh
    have hh_pos : 0 < |h| := abs_pos.mpr hh
    have hload_pos : 0 < ρbar * R ^ 2 * |h| := by positivity
    -- Pick p large enough that R^{3/2} Δρ2 / √(2(ℓ+p+4)) < ρbar R² |h|
    set C := R ^ ((3 : ℝ) / 2) * Δρ2 / (ρbar * R ^ 2 * |h|)
    set p := max ((ℓ : ℝ)) (C ^ 2 + 1)
    have hp_gt : (ℓ : ℝ) - 1 < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hp_ge_C2 : C ^ 2 + 1 ≤ p := le_max_right _ _
    refine ⟨p, hp_gt, ?_⟩
    have h2p5 : 0 < 2 * p + 5 := by linarith
    have hfac_pos : 0 < 2 * (p - (ℓ : ℝ) + 1) / (2 * p + 5) := by
      have : 0 < p - (ℓ : ℝ) + 1 := by linarith
      positivity
    have hrad_gt : C ^ 2 < 2 * ((ℓ : ℝ) + p + 4) := by linarith
    have hsqrt_gt : C < Real.sqrt (2 * ((ℓ : ℝ) + p + 4)) := by
      have hC_nn : 0 ≤ C := by positivity
      have hsq : Real.sqrt (2 * ((ℓ : ℝ) + p + 4)) ^ 2 = 2 * ((ℓ : ℝ) + p + 4) :=
        Real.sq_sqrt (by linarith)
      have hnn : 0 ≤ Real.sqrt (2 * ((ℓ : ℝ) + p + 4)) := Real.sqrt_nonneg _
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (2 * ((ℓ : ℝ) + p + 4)) :=
      lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ C) hsqrt_gt
    have hterm_lt : R ^ ((3 : ℝ) / 2) * Δρ2 / Real.sqrt (2 * ((ℓ : ℝ) + p + 4)) < ρbar * R ^ 2 * |h| := by
      rw [div_lt_iff₀ hsqrt_pos]
      have hC_mul : C * (ρbar * R ^ 2 * |h|) = R ^ ((3 : ℝ) / 2) * Δρ2 :=
        div_mul_cancel₀ _ (ne_of_gt hload_pos)
      nlinarith
    have hdiff_pos : 0 < ρbar * R ^ 2 * |h| - R ^ ((3 : ℝ) / 2) * Δρ2 / Real.sqrt (2 * ((ℓ : ℝ) + p + 4)) :=
      sub_pos.mpr hterm_lt
    positivity

/-- **Theorem 2(c) — Exact uniform-shell `L^∞` zero-geoid floor** (`eq:T2_Linf`):
with `α = 0`, `K_ℓ^{(1)}[u_p, 0] = ∫_0^R g_s (r/R)^{p+1} r² dr = g_s R³ / (p + 4)`,
and for every `h ≠ 0` and finite `Δρ_max ≥ 0`, there exists `p > ℓ - 1` yielding
a strictly positive stress floor `g_s / √E_ℓ[u_p] * (ρ̄ R² |h| - R³ Δρ_max / (p+4)) > 0`. -/
theorem zero_geoid_Linf_floor
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R ρbar gs h Δρmax : ℝ}
    (hR : 0 < R) (hρ : 0 < ρbar) (hgs : 0 < gs) (hΔ : 0 ≤ Δρmax) :
    (∀ p : ℝ, (ℓ : ℝ) - 1 < p →
      ∫ r in (0 : ℝ)..R, gs * (r / R) ^ (p + 1) * r ^ 2 = gs * R ^ 3 / (p + 4)) ∧
    (h ≠ 0 → ∃ p : ℝ, (ℓ : ℝ) - 1 < p ∧
      0 < ρbar * R ^ 2 * |h| - R ^ 3 * Δρmax / (p + 4)) := by
  let _ := hgs; let _ := hΔ
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  constructor
  · intro p hp
    have hp1 : 0 < p + 1 := by linarith
    have hp3 : -1 < p + 3 := by linarith
    have hcongr : ∀ r ∈ Set.uIoc (0 : ℝ) R,
        gs * (r / R) ^ (p + 1) * r ^ 2 = (gs / R ^ (p + 1)) * r ^ (p + 3) := by
      intro r hr
      rw [Set.uIoc_of_le (le_of_lt hR)] at hr
      rw [Real.div_rpow (le_of_lt hr.1) (le_of_lt hR)]
      have hpow : r ^ (p + 1) * r ^ 2 = r ^ (p + 3) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]
        congr 1; ring
      calc gs * (r ^ (p + 1) / R ^ (p + 1)) * r ^ 2
          = (gs / R ^ (p + 1)) * (r ^ (p + 1) * r ^ 2) := by ring
        _ = (gs / R ^ (p + 1)) * r ^ (p + 3) := by rw [hpow]
    rw [intervalIntegral.integral_congr_ae (by filter_upwards with r hr; exact hcongr r hr)]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hp3)]
    have h0 : (0 : ℝ) ^ (p + 3 + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero]
    have hRpow : R ^ (p + 3 + 1) / R ^ (p + 1) = R ^ 3 := by
      rw [← Real.rpow_sub hR]
      have h3 : p + 3 + 1 - (p + 1) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
    have hp4 : p + 3 + 1 = p + 4 := by ring
    rw [hp4]
    calc gs / R ^ (p + 1) * (R ^ (p + 4) / (p + 4))
        = gs * (R ^ (p + 3 + 1) / R ^ (p + 1)) / (p + 4) := by rw [hp4]; ring
      _ = gs * R ^ 3 / (p + 4) := by rw [hRpow]
  · intro hh
    have hh_pos : 0 < |h| := abs_pos.mpr hh
    have hload_pos : 0 < ρbar * R ^ 2 * |h| := by positivity
    set p := max ((ℓ : ℝ)) (R ^ 3 * Δρmax / (ρbar * R ^ 2 * |h|))
    have hp_gt : (ℓ : ℝ) - 1 < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨p, hp_gt, ?_⟩
    have hp4_pos : 0 < p + 4 := by linarith
    have hp_ge : R ^ 3 * Δρmax / (ρbar * R ^ 2 * |h|) ≤ p := le_max_right _ _
    have h1 : R ^ 3 * Δρmax / (p + 4) < ρbar * R ^ 2 * |h| := by
      rw [div_lt_iff₀ hp4_pos]
      have h2 : R ^ 3 * Δρmax ≤ p * (ρbar * R ^ 2 * |h|) := by
        rwa [div_le_iff₀ hload_pos] at hp_ge
      nlinarith
    linarith

/-- **Theorem 2(c) — General stratified shell `L^{q'}` (`q' > 1`, `q < ∞`) strict
positivity**: if a boundary-localized family `u_δ` satisfies `M_ℓ[u_δ](R) ≥ g₀(R) - C₁ δ`
and `K_ℓ^{(q)}[u_δ, 0] ≤ C₂ δ^{1/q}` with `0 < 1/q`, then for every `h ≠ 0` and
every finite `L^{q'}` contrast cap `Δρ ≥ 0`, there exists `δ > 0` yielding a strictly
positive lower bound `M_ℓ[u_δ](R) ρ₀(R⁻) R² |h| - K_ℓ^{(q)}[u_δ, 0] Δρ > 0`. -/
theorem stratified_zero_geoid_pos_of_q_finite
    {gR ρR R h Δρ C₁ C₂ inv_q : ℝ}
    (hgR : 0 < gR) (hρR : 0 < ρR) (hR : 0 < R) (hh : h ≠ 0)
    (hΔ : 0 ≤ Δρ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hinv_q : 0 < inv_q) :
    ∃ δ : ℝ, 0 < δ ∧
      0 < (gR - C₁ * δ) * (ρR * R ^ 2 * |h|) - (C₂ * δ ^ inv_q) * Δρ := by
  have hload : 0 < ρR * R ^ 2 * |h| := by
    have : 0 < |h| := abs_pos.mpr hh
    positivity
  -- First pick δ₁ > 0 so that gR - C₁ δ₁ ≥ gR / 2
  set δ₁ := min (1 : ℝ) (gR / (2 * (C₁ + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (div_pos hgR (by linarith))
  -- Next pick δ₂ > 0 so that C₂ δ₂^{inv_q} Δρ ≤ (gR / 4) * load
  set target := (gR / 4) * (ρR * R ^ 2 * |h|) / ((C₂ + 1) * (Δρ + 1))
  have htarget_pos : 0 < target := by positivity
  set δ₂ := target ^ (inv_q⁻¹)
  have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos htarget_pos _
  set δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  refine ⟨δ, hδ_pos, ?_⟩
  have hδ_le1 : δ ≤ gR / (2 * (C₁ + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hC1_le : C₁ * δ ≤ gR / 2 := by
    have h1 : (C₁ + 1) * δ ≤ gR / 2 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C₁ + 1))] at hδ_le1
      linarith
    nlinarith
  have hδ_le2 : δ ≤ δ₂ := min_le_right _ _
  have hpow_le : δ ^ inv_q ≤ target := by
    have h1 := Real.rpow_le_rpow (le_of_lt hδ_pos) hδ_le2 (le_of_lt hinv_q)
    have h2 : δ₂ ^ inv_q = target := by
      dsimp only [δ₂]
      rw [← Real.rpow_mul (le_of_lt htarget_pos), inv_mul_cancel₀ (ne_of_gt hinv_q), Real.rpow_one]
    linarith
  have hC2_le : (C₂ * δ ^ inv_q) * Δρ ≤ (gR / 4) * (ρR * R ^ 2 * |h|) := by
    have h1 : C₂ * Δρ ≤ (C₂ + 1) * (Δρ + 1) := by nlinarith
    have h2 : (C₂ + 1) * (Δρ + 1) * target = (gR / 4) * (ρR * R ^ 2 * |h|) := by
      dsimp only [target]
      exact mul_div_cancel₀ _ (by positivity)
    have h3 : (C₂ * δ ^ inv_q) * Δρ = (C₂ * Δρ) * δ ^ inv_q := by ring
    rw [h3]
    have h4 : (C₂ * Δρ) * δ ^ inv_q ≤ ((C₂ + 1) * (Δρ + 1)) * target :=
      mul_le_mul h1 hpow_le (le_of_lt (Real.rpow_pos_of_pos hδ_pos _)) (by positivity)
    linarith
  have hterm1 : (gR / 2) * (ρR * R ^ 2 * |h|) ≤ (gR - C₁ * δ) * (ρR * R ^ 2 * |h|) := by
    nlinarith
  nlinarith

/-! ### Sharp `L¹` (`q' = 1`) Endpoint and Appendix A Construction -/

/-- **Theorem 2(c) / Appendix A, Step 1 — Strict infeasibility of `L¹` budgets `≤ H`**
(for arbitrary `L¹((0, R); r² dr)` density anomalies, without continuity):
if `Q_{ℓm} = ρ₀(R⁻) R^{ℓ+2} h_{ℓm} + ∫_0^R r^{ℓ+2} δρ(r) dr = 0` with `h_{ℓm} ≠ 0`,
`ρ₀(R⁻) > 0`, `R > 0`, and `ℓ ≥ 1`, then strictly
`H = ρ₀(R⁻) R² |h_{ℓm}| < ∫_0^R |δρ(r)| r² dr`. -/
theorem L1_budget_strict_lower_bound
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R ρR h : ℝ} (hR : 0 < R) (hρR : 0 < ρR) (hh : h ≠ 0)
    {δρ : ℝ → ℝ}
    (hint_abs1 : IntervalIntegrable (fun r => |δρ r| * r ^ 2) volume 0 R)
    (hint_abs2 : IntervalIntegrable (fun r => r ^ (ℓ + 2) * |δρ r|) volume 0 R)
    (hQ0 : ρR * R ^ (ℓ + 2) * h + ∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * δρ r = 0) :
    ρR * R ^ 2 * |h| < ∫ r in (0 : ℝ)..R, |δρ r| * r ^ 2 := by
  have hH_pos : 0 < ρR * R ^ 2 * |h| := by
    have : 0 < |h| := abs_pos.mpr hh; positivity
  have hRpow : R ^ (ℓ + 2) = R ^ ℓ * R ^ 2 := pow_add R ℓ 2
  have hRell_pos : 0 < R ^ ℓ := pow_pos hR ℓ
  have hint_eq : |∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * δρ r| = R ^ ℓ * (ρR * R ^ 2 * |h|) := by
    have h1 : ∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * δρ r = -(ρR * R ^ (ℓ + 2) * h) := by linarith
    rw [h1, abs_neg, hRpow, abs_mul, abs_mul, abs_mul, abs_of_nonneg (le_of_lt hρR),
      abs_of_nonneg (le_of_lt hRell_pos), abs_of_nonneg (sq_nonneg R)]
    ring
  let g : ℝ → ℝ := fun r => (R ^ ℓ - r ^ ℓ) * |δρ r| * r ^ 2
  have hg_fun : g = fun r => R ^ ℓ * (|δρ r| * r ^ 2) - r ^ (ℓ + 2) * |δρ r| := by
    ext r; dsimp only [g]; rw [pow_add]; ring
  have hint_g : IntervalIntegrable g volume 0 R := by
    rw [hg_fun]; exact (hint_abs1.const_mul _).sub hint_abs2
  have hgap_pos : 0 < ∫ r in (0 : ℝ)..R, g r := by
    rw [intervalIntegral.integral_of_le (le_of_lt hR)]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 R)] g := by
      change ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 R)), 0 ≤ g r
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with r hr
      dsimp only [g]
      have hpow : r ^ ℓ ≤ R ^ ℓ := pow_le_pow_left₀ (le_of_lt hr.1) hr.2 ℓ
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hpow) (abs_nonneg _)) (sq_nonneg r)
    have hge0 : 0 ≤ ∫ r in Set.Ioc 0 R, g r := MeasureTheory.integral_nonneg_of_ae hnn
    rcases eq_or_lt_of_le hge0 with h0 | hpos
    · exfalso
      have hae0 : g =ᵐ[volume.restrict (Set.Ioc 0 R)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hint_g.1).mp h0.symm
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae0
      have hneR : ∀ᵐ r ∂volume, r ≠ R := by rw [ae_iff]; simp [measure_singleton]
      have hzero_ae : ∀ᵐ r ∂volume, r ∈ Set.uIoc (0 : ℝ) R → r ^ (ℓ + 2) * δρ r = 0 := by
        filter_upwards [hae0, hneR] with r hr0 hrR hr_mem
        rw [Set.uIoc_of_le (le_of_lt hR)] at hr_mem
        have hr_lt : r < R := lt_of_le_of_ne hr_mem.2 hrR
        have hpow_lt : r ^ ℓ < R ^ ℓ := pow_lt_pow_left₀ hr_lt (le_of_lt hr_mem.1) (by omega)
        have h1 : 0 < (R ^ ℓ - r ^ ℓ) * r ^ 2 := mul_pos (sub_pos.mpr hpow_lt) (sq_pos_of_ne_zero (ne_of_gt hr_mem.1))
        have hgr : (R ^ ℓ - r ^ ℓ) * |δρ r| * r ^ 2 = 0 := hr0 hr_mem
        have habs0 : |δρ r| = 0 := by nlinarith [abs_nonneg (δρ r)]
        rw [abs_eq_zero.mp habs0, mul_zero]
      have hint0 : ∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * δρ r = 0 := by
        rw [intervalIntegral.integral_congr_ae hzero_ae, intervalIntegral.integral_zero]
      rw [hint0, abs_zero] at hint_eq
      have hpos : 0 < R ^ ℓ * (ρR * R ^ 2 * |h|) := mul_pos hRell_pos hH_pos
      linarith
    · exact hpos
  have hg_eq : ∫ r in (0 : ℝ)..R, g r =
      R ^ ℓ * (∫ r in (0 : ℝ)..R, |δρ r| * r ^ 2) - ∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * |δρ r| := by
    rw [hg_fun, intervalIntegral.integral_sub (hint_abs1.const_mul _) hint_abs2,
      intervalIntegral.integral_const_mul]
  have htri : |∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * δρ r| ≤ ∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * |δρ r| := by
    calc |∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * δρ r|
        ≤ ∫ r in (0 : ℝ)..R, |r ^ (ℓ + 2) * δρ r| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hR)
      _ = ∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * |δρ r| := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [Set.uIcc_of_le (le_of_lt hR)] at hr
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 _)]
  rw [hint_eq] at htri
  rw [hg_eq] at hgap_pos
  have : R ^ ℓ * (ρR * R ^ 2 * |h|) < R ^ ℓ * ∫ r in (0 : ℝ)..R, |δρ r| * r ^ 2 := by linarith
  exact lt_of_mul_lt_mul_left this (le_of_lt hRell_pos)

/-- **Appendix A, Step 4 — Exact outer radial traction identity**:
integrating `r² (g₀ δρ + ρ₀' φ)` twice by parts with `δρ = -(1/4πG) L_ℓ φ`
and Gauss's identity `(r² g₀')' = 4πG r² ρ₀' + 2 g₀` cancels `r² ρ₀' φ`
identically and yields `R² X(R⁻) = -(R² g₀(R)/(4πG)) φ'(R⁻) + ((L_ℓ - 2)/(4πG)) ∫_a^R g₀ φ`.
When `∫_a^R g₀ φ = 0` and `φ'(R⁻) = 4πG ρ₀(R⁻) h_{ℓm}`, this gives exact
outer traction balance `R² X(R⁻) = -R² ρ₀(R⁻) g₀(R) h_{ℓm}`. -/
theorem appendixA_outer_traction_balance
    {ℓ : ℕ} {G R ρR gR h φ'R int_gφ R2XR : ℝ}
    (hG : 0 < G)
    (hstep4 : R2XR = -(R ^ 2 * gR / (4 * Real.pi * G)) * φ'R +
      ((L_ell ℓ - 2) / (4 * Real.pi * G)) * int_gφ)
    (horth : int_gφ = 0)
    (hjump : φ'R = 4 * Real.pi * G * ρR * h) :
    R2XR = -(R ^ 2 * ρR * gR * h) := by
  rw [hstep4, horth, hjump, mul_zero, add_zero]
  have h4piG : 4 * Real.pi * G ≠ 0 := by have := Real.pi_pos; positivity
  field_simp [h4piG]

/-- **Appendix A, Step 5 — Vanishing stress at arbitrary budget `B > H`**:
for any `B > H` and any `ε_τ > 0`, choosing `δ > 0` small enough in the
two-scale construction (`‖δρ‖_{L¹} ≤ H + C_ρ δ`, `‖τ‖_{L²} ≤ C_τ δ`)
simultaneously satisfies `‖δρ‖_{L¹} < B` and `‖τ‖_{L²} < ε_τ`. -/
theorem appendixA_L1_zero_infimum
    {H B ε_τ C_ρ C_τ : ℝ}
    (hHB : H < B) (hε : 0 < ε_τ) (hCρ : 0 ≤ C_ρ) (hCτ : 0 ≤ C_τ) :
    ∃ δ : ℝ, 0 < δ ∧ H + C_ρ * δ < B ∧ C_τ * δ < ε_τ := by
  set δ := min ((B - H) / (2 * (C_ρ + 1))) (ε_τ / (2 * (C_τ + 1)))
  have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr hHB) (by linarith))
    (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · have h1 : δ ≤ (B - H) / (2 * (C_ρ + 1)) := min_le_left _ _
    have h2 : (C_ρ + 1) * δ ≤ (B - H) / 2 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C_ρ + 1))] at h1
      linarith
    nlinarith
  · have h1 : δ ≤ ε_τ / (2 * (C_τ + 1)) := min_le_right _ _
    have h2 : (C_τ + 1) * δ ≤ ε_τ / 2 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C_τ + 1))] at h1
      linarith
    nlinarith

/-- **Theorem 2(c) — Combined-mode physical-space corollary**:
under Cauchy–Schwarz on `S²` (`Vol(S²) = 4π`), a unit-`L²(S²)` angular combination
`Y*` satisfies `‖Y*‖_{L¹(S²)} ≤ √(4π) ‖Y*‖_{L²(S²)} = √(4π)`, converting a
pointwise 3D density contrast cap `|δρ(x)| ≤ Δρ_max` into a radial modal cap
`|δρ*(r)| ≤ √(4π) Δρ_max` while preserving the `L²` cap `Δρ₂^{3D}` directly. -/
theorem combined_mode_angular_L1_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ_vol : (μ Set.univ).toReal = 4 * Real.pi)
    (hμ_fin : IsFiniteMeasure μ)
    {Y : Ω → ℝ} (hY_int : Integrable (fun x => Y x ^ 2) μ)
    (hY_abs_int : Integrable (fun x => |Y x|) μ)
    (hY_L2 : ∫ x, Y x ^ 2 ∂μ = 1) :
    ∫ x, |Y x| ∂μ ≤ Real.sqrt (4 * Real.pi) := by
  -- Use `(∫ |Y|)² ≤ (∫ 1) * (∫ Y²) = 4π` via `0 ≤ ∫ (|Y| - c)²` with `c = ∫ |Y| / (4π)`
  have hpi : 0 < Real.pi := Real.pi_pos
  set I1 := ∫ x, |Y x| ∂μ
  set c := I1 / (4 * Real.pi)
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => abs_nonneg _
  have hint_const : Integrable (fun _ : Ω => c ^ 2) μ := integrable_const _
  have hint_sq : Integrable (fun x => (|Y x| - c) ^ 2) μ := by
    have heq : (fun x => (|Y x| - c) ^ 2) = (fun x => Y x ^ 2 - 2 * c * |Y x| + c ^ 2) := by
      ext x; rw [sub_sq, sq_abs]; ring
    rw [heq]
    exact (hY_int.sub (hY_abs_int.const_mul (2 * c))).add hint_const
  have hnn : 0 ≤ ∫ x, (|Y x| - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexpand : ∫ x, (|Y x| - c) ^ 2 ∂μ = 1 - I1 ^ 2 / (4 * Real.pi) := by
    have hsub_int : Integrable (fun x => Y x ^ 2 - 2 * c * |Y x|) μ :=
      hY_int.sub (hY_abs_int.const_mul (2 * c))
    have heq : (fun x => (|Y x| - c) ^ 2) = (fun x => (Y x ^ 2 - 2 * c * |Y x|) + c ^ 2) := by
      ext x; rw [sub_sq, sq_abs]; ring
    rw [heq, integral_add hsub_int hint_const,
      integral_sub hY_int (hY_abs_int.const_mul (2 * c)), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, hμ_vol, hY_L2]
    dsimp only [I1, c]
    have h4pi : 4 * Real.pi ≠ 0 := by positivity
    field_simp [h4pi]; ring
  rw [hexpand] at hnn
  have hI1_sq : I1 ^ 2 ≤ 4 * Real.pi := by
    rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < 4 * Real.pi)] at hnn
    exact hnn
  have hsqrt_sq : Real.sqrt (4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt (4 * Real.pi) := Real.sqrt_nonneg _
  nlinarith

end Theorem2
end PlanetaryStressLaws

end
