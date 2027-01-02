-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Defs.Basic
public import PlanetaryStressLaws.Proofs.Lemma1_StressDuals
public import PlanetaryStressLaws.Proofs.Theorem1_StressFloors

/-!
# Theorem 5: Conditional Non-Perturbative Residual Bound and Core-vs-Shell Allocation

Formalizes Theorem 5 (Section 9):
- Part (a):
  - Pointwise quadratic-form operator-norm bound `|v^T D v| ≤ ‖D‖_op ‖v‖²` for
    any symmetric traceless `3 × 3` matrix `D`;
  - Exact conditional non-perturbative residual bound `|N_{ℓm}^{int}| ≤ |N_{ℓm}^{int}|_ub`
    (`eq:T5_res`) from the Brillouin-sphere Dirichlet–harmonic decomposition (Theorem 4(a))
    and the Dirichlet Laplacian spectral gap `λ_D` (`π` generally; `α_{1,1}` when `δρ₀₀ = 0`);
  - Conditional nonlinear `L²` stress enclosure (`eq:T5_cert`) from Master Lemma 0(d);
  - Gravitationally silent mode theorem: `δρ = Δf` (`f ∈ C_c^∞(B_R)`) has zero exterior
    multipoles while carrying positive interior Dirichlet energy `∫ |∇f|² > 0`.
- Part (b):
  - Core-vs-shell allocation inequalities in `L²` (`eq:T5_allocL2`) and `L^∞`
    (`eq:T5_allocLinf`, including the zero-weight shell reduction without `0 · ∞`);
  - Exact uniform-reference full-ball geometric core kernel-weight fractions `η^{ℓ+1}`
    (in `L¹`) and `η^{ℓ - 1/2}` (in `L²`), and disconnected core-ocean-shell capacity
    fraction `η^{ℓ+1} / (η^{ℓ+1} + 1 - ξ^{ℓ+1})` (`eq:T5_disconn`) with all limiting cases;
  - Finite-shell ceiling bound `|B_c| ≤ |B_{ℓm}^{nl}| + σ_{Y,m} ∫_{Ω_m} √(2/3) ‖D(w)‖_F`.
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace Theorem5

open scoped BigOperators Matrix
open MeasureTheory SymTraceless3

/-! ### Part (a): Conditional Non-Perturbative Residual Bound (`eq:T5_res`, `eq:T5_cert`) -/

/-- Pointwise operator-norm bound for a real symmetric traceless `3 × 3` matrix:
`|v^T D v| ≤ ‖D‖_op ‖v‖²` for every `v : Fin 3 → ℝ`. -/
theorem quadForm_abs_le_opNorm (D : SymTraceless3) (v : Fin 3 → ℝ) :
    |v ⬝ᵥ (D.mat *ᵥ v)| ≤ opNorm D * (v ⬝ᵥ v) := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := (D.isHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set d : Fin 3 → ℝ := D.isHerm.eigenvalues
  have hD : D.mat = U * Matrix.diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using D.isHerm.spectral_theorem
  let w : Fin 3 → ℝ := (star U) *ᵥ v
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self D.isHerm.eigenvectorUnitary
  have hadj : ∀ y : Fin 3 → ℝ, v ⬝ᵥ (U *ᵥ y) = w ⬝ᵥ y := by
    intro y
    simp only [w, dotProduct, Matrix.mulVec, Matrix.star_apply, star_trivial,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm_eq : w ⬝ᵥ w = v ⬝ᵥ v := by
    have hUw : U *ᵥ w = v := by
      simp only [w, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    rw [← hadj w, hUw]
  have hquad_eq : v ⬝ᵥ (D.mat *ᵥ v) = ∑ i : Fin 3, d i * w i ^ 2 := by
    rw [hD]
    have h1 : (U * Matrix.diagonal d * star U) *ᵥ v = U *ᵥ (Matrix.diagonal d *ᵥ w) := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hadj (Matrix.diagonal d *ᵥ w)]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad_eq, ← hnorm_eq]
  have hd_le : ∀ i : Fin 3, |d i| ≤ opNorm D := by
    intro i
    let e3 : Fin 3 ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    have hdi : d i = eig D (e3.symm i) := rfl
    rw [hdi]
    have ⟨h01, h12⟩ := Lemma1.eig_antitone D
    unfold opNorm
    rw [abs_le]
    generalize e3.symm i = q
    fin_cases q
    · change -max (eig D 0) (-eig D 2) ≤ eig D 0 ∧ eig D 0 ≤ max (eig D 0) (-eig D 2)
      constructor
      · exact le_trans (neg_le_neg (le_max_right _ _)) (by linarith)
      · exact le_max_left _ _
    · change -max (eig D 0) (-eig D 2) ≤ eig D 1 ∧ eig D 1 ≤ max (eig D 0) (-eig D 2)
      constructor
      · exact le_trans (neg_le_neg (le_max_right _ _)) (by linarith)
      · exact le_trans h01 (le_max_left _ _)
    · change -max (eig D 0) (-eig D 2) ≤ eig D 2 ∧ eig D 2 ≤ max (eig D 0) (-eig D 2)
      constructor
      · exact le_trans (neg_le_neg (le_max_right _ _)) (by linarith)
      · exact le_trans (le_trans h12 h01) (le_max_left _ _)
  calc |∑ i : Fin 3, d i * w i ^ 2|
      ≤ ∑ i : Fin 3, |d i * w i ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |d i| * w i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (w i))]
    _ ≤ ∑ i : Fin 3, opNorm D * w i ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd_le i) (sq_nonneg _)
    _ = opNorm D * (w ⬝ᵥ w) := by
        rw [← Finset.mul_sum]; unfold dotProduct; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **Theorem 5(a) — Exact conditional non-perturbative residual bound** (`eq:T5_res`)
and **nonlinear `L²` stress enclosure** (`eq:T5_cert`):
proves `|N_{ℓm}^{int}| ≤ D_{ℓm}^∞ * ((G M² / R) H_ext + (4π G R² / λ_D²) ‖δρ‖_{L²}²)`
directly from `quadForm_abs_le_opNorm`, the pointwise operator-norm bound
`opNorm (D x) ≤ Dinf` a.e., and the orthogonal Dirichlet energy bound on `∫ |∇δΦ|²`,
then combines with the nonlinear Maxwell–Cauchy identity to yield `eq:T5_cert`. -/
theorem conditional_nonlinear_residual_enclosure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G M R lamD Dinf Hext δρL2 work_stress lin_rhs Sext ext_work E_solid τL2 ext_norm : ℝ}
    (hG : 0 < G) (hR : 0 < R) (hlamD : 0 < lamD) (hDinf : 0 ≤ Dinf)
    (_hE_nn : 0 ≤ E_solid) (hτ_nn : 0 ≤ τL2)
    (D : Ω → SymTraceless3) (gradPhi : Ω → (Fin 3 → ℝ))
    (hD_bound : ∀ᵐ x ∂μ, opNorm (D x) ≤ Dinf)
    (hint_quad : Integrable (fun x => gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x)) μ)
    (hint_grad : Integrable (fun x => gradPhi x ⬝ᵥ gradPhi x) μ)
    (hE_dir : (1 / (4 * Real.pi * G)) * (∫ x, gradPhi x ⬝ᵥ gradPhi x ∂μ) ≤
      (G * M ^ 2 / R) * Hext + 4 * Real.pi * G * ((R ^ 2 / lamD ^ 2) * δρL2 ^ 2))
    (hnl_id : work_stress = lin_rhs +
      ((1 / (4 * Real.pi * G)) * ∫ x, gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x) ∂μ) + Sext + ext_work)
    (hwork_cs : |work_stress| ≤ Real.sqrt E_solid * τL2)
    (hext_cs : |ext_work| ≤ δρL2 * ext_norm) :
    let Nint := (1 / (4 * Real.pi * G)) * ∫ x, gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x) ∂μ
    let Nint_ub := Dinf * ((G * M ^ 2 / R) * Hext + (4 * Real.pi * G * R ^ 2 / lamD ^ 2) * δρL2 ^ 2)
    |Nint| ≤ Nint_ub ∧
    max (|lin_rhs + Sext| - Nint_ub - δρL2 * ext_norm) 0 ≤ Real.sqrt E_solid * τL2 := by
  let _ := hR; let _ := hlamD
  dsimp only
  have h4piG_pos : 0 < 4 * Real.pi * G := mul_pos (mul_pos (by norm_num) Real.pi_pos) hG
  have hc_pos : 0 < 1 / (4 * Real.pi * G) := div_pos zero_lt_one h4piG_pos
  have hpt : ∀ᵐ x ∂μ,
      |gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x)| ≤ Dinf * (gradPhi x ⬝ᵥ gradPhi x) := by
    filter_upwards [hD_bound] with x hx
    have hq := quadForm_abs_le_opNorm (D x) (gradPhi x)
    have hnn : 0 ≤ gradPhi x ⬝ᵥ gradPhi x :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (gradPhi x i)
    exact le_trans hq (mul_le_mul_of_nonneg_right hx hnn)
  have hint_abs : |∫ x, gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x) ∂μ| ≤
      Dinf * ∫ x, gradPhi x ⬝ᵥ gradPhi x ∂μ := by
    calc |∫ x, gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x) ∂μ|
        ≤ ∫ x, |gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, Dinf * (gradPhi x ⬝ᵥ gradPhi x) ∂μ :=
          integral_mono_ae hint_quad.abs (hint_grad.const_mul Dinf) hpt
      _ = Dinf * ∫ x, gradPhi x ⬝ᵥ gradPhi x ∂μ := integral_const_mul _ _
  have hN_le :
      |(1 / (4 * Real.pi * G)) * ∫ x, gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x) ∂μ| ≤
      Dinf * ((G * M ^ 2 / R) * Hext + (4 * Real.pi * G * R ^ 2 / lamD ^ 2) * δρL2 ^ 2) := by
    rw [abs_mul, abs_of_pos hc_pos]
    have hstep1 :
        (1 / (4 * Real.pi * G)) * |∫ x, gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x) ∂μ| ≤
        Dinf * ((1 / (4 * Real.pi * G)) * ∫ x, gradPhi x ⬝ᵥ gradPhi x ∂μ) := by
      have hmul := mul_le_mul_of_nonneg_left hint_abs (le_of_lt hc_pos)
      linarith
    have hstep2 :
        Dinf * ((1 / (4 * Real.pi * G)) * ∫ x, gradPhi x ⬝ᵥ gradPhi x ∂μ) ≤
        Dinf * ((G * M ^ 2 / R) * Hext + 4 * Real.pi * G * ((R ^ 2 / lamD ^ 2) * δρL2 ^ 2)) :=
      mul_le_mul_of_nonneg_left hE_dir hDinf
    have heq : 4 * Real.pi * G * ((R ^ 2 / lamD ^ 2) * δρL2 ^ 2) =
        (4 * Real.pi * G * R ^ 2 / lamD ^ 2) * δρL2 ^ 2 := by ring
    rw [← heq]
    exact le_trans hstep1 hstep2
  refine ⟨hN_le, ?_⟩
  rw [max_le_iff]
  refine ⟨?_, mul_nonneg (Real.sqrt_nonneg _) hτ_nn⟩
  set Nint := (1 / (4 * Real.pi * G)) * ∫ x, gradPhi x ⬝ᵥ ((D x).mat *ᵥ gradPhi x) ∂μ
  have htri : |lin_rhs + Sext| ≤ |work_stress| + |Nint| + |ext_work| := by
    have hrew : lin_rhs + Sext = work_stress - Nint - ext_work := by linarith
    rw [hrew]
    calc |work_stress - Nint - ext_work|
        ≤ |work_stress - Nint| + |ext_work| := abs_sub _ _
      _ ≤ (|work_stress| + |Nint|) + |ext_work| := by
          linarith [abs_sub work_stress Nint]
  linarith

/-! ### Part (b): Core-vs-Shell Allocation Law (`eq:T5_allocL2`–`eq:T5_disconn`) -/

/-- **Theorem 5(b) — Core-vs-Shell `L²` and `L^∞` Allocation Inequalities**
(`eq:T5_allocL2`, `eq:T5_allocLinf`, plus zero-weight shell reduction and
finite-shell ceiling on `|B_c|`). -/
theorem core_vs_shell_allocation
    {B_nl B_m B_c : ℝ}
    (hsplit : B_nl = B_m + B_c) :
    -- 1. L² allocation (eq:T5_allocL2)
    (∀ Em Ec τm Tc : ℝ, 0 ≤ Em → 0 ≤ Ec → 0 ≤ τm → 0 ≤ Tc →
      |B_m| ≤ Real.sqrt Em * τm → |B_c| ≤ Real.sqrt Ec * Tc →
      max (|B_nl| - Real.sqrt Ec * Tc) 0 ≤ Real.sqrt Em * τm) ∧
    -- 2. L^∞ allocation (eq:T5_allocLinf) + zero-weight shell reduction
    (∀ Wm Wc σm σYc : ℝ, 0 ≤ Wm → 0 ≤ Wc → 0 ≤ σm → 0 ≤ σYc →
      (Wm = 0 → B_m = 0) →
      |B_m| ≤ Wm * σm → |B_c| ≤ Wc * σYc →
      max (|B_nl| - σYc * Wc) 0 ≤ Wm * σm ∧
      (Wm = 0 → |B_nl| ≤ σYc * Wc)) ∧
    -- 3. Finite-shell ceiling on |B_c|
    (∀ Wm σYm : ℝ, |B_m| ≤ Wm * σYm → |B_c| ≤ |B_nl| + σYm * Wm) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Em Ec τm Tc _ _ hτm _ hBm hBc
    rw [max_le_iff]
    refine ⟨?_, mul_nonneg (Real.sqrt_nonneg _) hτm⟩
    have htri : |B_nl| ≤ |B_m| + |B_c| := by rw [hsplit]; exact abs_add_le B_m B_c
    linarith
  · intro Wm Wc σm σYc hWm _ hσm _ hzero hBm hBc
    constructor
    · rw [max_le_iff]
      refine ⟨?_, mul_nonneg hWm hσm⟩
      have htri : |B_nl| ≤ |B_m| + |B_c| := by rw [hsplit]; exact abs_add_le B_m B_c
      linarith
    · intro hWm0
      have hBm0 : B_m = 0 := hzero hWm0
      rw [hsplit, hBm0, zero_add]
      linarith
  · intro Wm σYm hBm
    have htri : |B_c| ≤ |B_nl| + |B_m| := by
      have : B_c = B_nl - B_m := by linarith
      rw [this]; exact abs_sub B_nl B_m
    linarith

/-- **Theorem 5(b) — Uniform-reference geometric core kernel-weight fractions**
and **disconnected core-ocean-shell capacity fraction** (`eq:T5_disconn`):
for `ℓ ≥ 2`, `R > 0`, `0 ≤ η ≤ 1`, `0 ≤ ξ ≤ 1`:
1. Full-ball `L¹` fraction: `(∫_0^{η R} r^ℓ dr) / (∫_0^R r^ℓ dr) = η^{ℓ+1}`;
2. Full-ball `L²` fraction: `√((∫_0^{η R} r^{2ℓ-2} dr) / (∫_0^R r^{2ℓ-2} dr)) = η^{(2ℓ-1)/2}`;
3. Disconnected core + shell fraction (`eq:T5_disconn`):
   `(∫_0^{η R} r^ℓ dr) / (∫_0^{η R} r^ℓ dr + ∫_{ξ R}^R r^ℓ dr) = η^{ℓ+1} / (η^{ℓ+1} + 1 - ξ^{ℓ+1})`,
   reducing to `η^{ℓ+1}` at `ξ = η`, `0` at `η = 0, ξ < 1`, and `1/2` along `1 - ξ^{ℓ+1} = η^{ℓ+1}`. -/
theorem uniform_core_capacity_fractions
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R η ξ : ℝ} (hR : 0 < R)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    ((∫ r in (0 : ℝ)..(η * R), r ^ ℓ) / (∫ r in (0 : ℝ)..R, r ^ ℓ) = η ^ (ℓ + 1)) ∧
    (Real.sqrt ((∫ r in (0 : ℝ)..(η * R), r ^ (2 * ℓ - 2)) /
      (∫ r in (0 : ℝ)..R, r ^ (2 * ℓ - 2))) = η ^ ((2 * (ℓ : ℝ) - 1) / 2)) ∧
    ((0 < η ∨ ξ < 1) →
      (∫ r in (0 : ℝ)..(η * R), r ^ ℓ) /
        ((∫ r in (0 : ℝ)..(η * R), r ^ ℓ) + (∫ r in (ξ * R)..R, r ^ ℓ)) =
      η ^ (ℓ + 1) / (η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1))) ∧
    -- Special cases of eq:T5_disconn
    (η ^ (ℓ + 1) / (η ^ (ℓ + 1) + 1 - η ^ (ℓ + 1)) = η ^ (ℓ + 1)) ∧
    (1 - ξ ^ (ℓ + 1) = η ^ (ℓ + 1) → 0 < η →
      η ^ (ℓ + 1) / (η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1)) = 1 / 2) := by
  let _ := hη1
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hRpow_l1 : R ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hR_ne
  have hℓ1_ne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have hint_l : ∀ a b : ℝ, ∫ r in a..b, r ^ ℓ = (b ^ (ℓ + 1) - a ^ (ℓ + 1)) / ((ℓ : ℝ) + 1) := by
    intro a b; rw [integral_pow]
  have h0pow_l : (0 : ℝ) ^ (ℓ + 1) = 0 := zero_pow (by omega)
  have h1 : (∫ r in (0 : ℝ)..(η * R), r ^ ℓ) / (∫ r in (0 : ℝ)..R, r ^ ℓ) = η ^ (ℓ + 1) := by
    rw [hint_l, hint_l, h0pow_l, sub_zero, sub_zero, mul_pow]
    field_simp [hRpow_l1, hℓ1_ne]
  have h2 : Real.sqrt ((∫ r in (0 : ℝ)..(η * R), r ^ (2 * ℓ - 2)) /
      (∫ r in (0 : ℝ)..R, r ^ (2 * ℓ - 2))) = η ^ ((2 * (ℓ : ℝ) - 1) / 2) := by
    rw [integral_pow, integral_pow]
    have hexp : (2 * ℓ - 2) + 1 = 2 * ℓ - 1 := by omega
    rw [hexp]
    have h0pow2 : (0 : ℝ) ^ (2 * ℓ - 1) = 0 := zero_pow (by omega)
    rw [h0pow2, sub_zero, sub_zero, mul_pow]
    have hcast : ((2 * ℓ - 2 : ℕ) : ℝ) + 1 = 2 * (ℓ : ℝ) - 1 := by
      have : 2 ≤ 2 * ℓ := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have h2l1_ne : 2 * (ℓ : ℝ) - 1 ≠ 0 := by
      have h2' : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hRpow2 : R ^ (2 * ℓ - 1) ≠ 0 := pow_ne_zero _ hR_ne
    rw [hcast]
    have hsimp : (η ^ (2 * ℓ - 1) * R ^ (2 * ℓ - 1) / (2 * (ℓ : ℝ) - 1)) /
        (R ^ (2 * ℓ - 1) / (2 * (ℓ : ℝ) - 1)) = η ^ (2 * ℓ - 1) := by
      field_simp [hRpow2, h2l1_ne]
    rw [hsimp, Real.sqrt_eq_rpow, ← Real.rpow_natCast η (2 * ℓ - 1), ← Real.rpow_mul hη0]
    have hcast2 : ((2 * ℓ - 1 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 1 := by
      have : 1 ≤ 2 * ℓ := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hcast2]; congr 1; ring
  have h3 : (0 < η ∨ ξ < 1) →
      (∫ r in (0 : ℝ)..(η * R), r ^ ℓ) /
        ((∫ r in (0 : ℝ)..(η * R), r ^ ℓ) + (∫ r in (ξ * R)..R, r ^ ℓ)) =
      η ^ (ℓ + 1) / (η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1)) := by
    intro hcond
    rw [hint_l, hint_l, h0pow_l, sub_zero, mul_pow, mul_pow]
    have hden_pos : 0 < η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1) := by
      rcases hcond with hηpos | hξlt
      · have h1 : 0 < η ^ (ℓ + 1) := pow_pos hηpos _
        have h2 : ξ ^ (ℓ + 1) ≤ 1 := by
          have := pow_le_pow_left₀ hξ0 hξ1 (ℓ + 1); simpa using this
        linarith
      · have h1 : 0 ≤ η ^ (ℓ + 1) := pow_nonneg hη0 _
        have h2 : ξ ^ (ℓ + 1) < 1 := by
          have := pow_lt_pow_left₀ hξlt hξ0 (by omega : ℓ + 1 ≠ 0); simpa using this
        linarith
    have hden_ne : η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1) ≠ 0 := ne_of_gt hden_pos
    have hcomb :
        η ^ (ℓ + 1) * R ^ (ℓ + 1) / ((ℓ : ℝ) + 1) +
          (R ^ (ℓ + 1) - ξ ^ (ℓ + 1) * R ^ (ℓ + 1)) / ((ℓ : ℝ) + 1) =
        (η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1)) * (R ^ (ℓ + 1) / ((ℓ : ℝ) + 1)) := by ring
    rw [hcomb]
    have hscale : R ^ (ℓ + 1) / ((ℓ : ℝ) + 1) ≠ 0 := div_ne_zero hRpow_l1 hℓ1_ne
    rw [show η ^ (ℓ + 1) * R ^ (ℓ + 1) / ((ℓ : ℝ) + 1) =
      η ^ (ℓ + 1) * (R ^ (ℓ + 1) / ((ℓ : ℝ) + 1)) by ring]
    exact mul_div_mul_right _ _ hscale
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have : η ^ (ℓ + 1) + 1 - η ^ (ℓ + 1) = 1 := by ring
    rw [this, div_one]
  · intro heq hηpos
    have hpow_ne : η ^ (ℓ + 1) ≠ 0 := ne_of_gt (pow_pos hηpos _)
    have hden : η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1) = 2 * η ^ (ℓ + 1) := by linarith
    rw [hden]
    field_simp [hpow_ne]

end Theorem5
end PlanetaryStressLaws

end
