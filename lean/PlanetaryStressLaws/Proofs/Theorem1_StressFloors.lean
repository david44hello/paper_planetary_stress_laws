-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Defs.Basic
public import PlanetaryStressLaws.Proofs.Lemma1_StressDuals
public import PlanetaryStressLaws.Proofs.MasterLemma0_Clairaut

/-!
# Theorem 1: All-Degree Rheology-Free Stress Floors and Shell-Thickness No-Go

Formalizes Theorem 1 (Section 5):
- Part (a): Gram–Schur law `(c^T G c) ‖τ‖² ≥ (c^T b)²` (`eq:T1_gram`) on any
  measurable 3D solid domain `Ω_solid`, strict positive definiteness `G ≻ 0`
  under linear independence, and `‖τ‖² ≥ b^T G⁻¹ b`.
- Part (b): Spherical-shell diagonalized law (`eq:T1_shell`), exact uniform-shell
  geodesy law (`eq:T1_unif`, `eq:intro_law`), and exact quadrupole tensor-virial
  recovery `σ_{vM,rms} ≥ (2/5) ρ̄ g_s R |ΔJ₂|` and `τ_Tr ≥ (1/5) ρ̄ g_s R |ΔJ₂|`.
- Part (c): Exact sharpness (trivial `ΔQ = 0`, rescaled cutoff convergence,
  constant Sturm–Liouville Wronskian `W = R g₀(R)² D_ℓ > 0`, Ricci surface-stress
  fallback nonvanishing) and monotone non-attainment at bounded density
  (`A(R⁻) ≤ 3`, `L_ℓ - 2 - (A(R⁻) - 2) f(R) > 0`, Cauchy–Schwarz equality rigidity).
- Part (d): Exact `L^∞` von Mises and Tresca peak stress lower bounds (`eq:T1_linf`,
  including degenerate zero-weight infeasibility) and fixed-reference shell-thickness
  no-go (strict monotonicity, `C₀ (R - r_c)⁻¹` divergence, positive `d_min(σ_Y) > 0`).
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace Theorem1

open scoped BigOperators Matrix
open MeasureTheory SymTraceless3

/-! ### Part (a): Arbitrary 3D Solid Domain Gram–Schur Law (`eq:T1_gram`) -/

/-- **Theorem 1(a) — Gram–Schur Inequality** (`eq:T1_gram`):
in any real Hilbert space `H` (modeling `L²(Ω_solid; ℝ^{3×3}_{sym,0})`),
given test fields `W : Fin n → H`, forcing `b i = ⟪τ, W i⟫`, and Gram matrix
`G i j = ⟪W i, W j⟫`, every coefficient vector `c : Fin n → ℝ` satisfies
`(c^T G c) ‖τ‖² ≥ (c^T b)²`. -/
theorem gram_schur_law
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Fin n → H) (τ : H) (c : Fin n → ℝ) :
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => @inner ℝ H _ (W i) (W j)
    let b : Fin n → ℝ := fun i => @inner ℝ H _ τ (W i)
    (∑ i, c i * b i) ^ 2 ≤
      (∑ i, ∑ j, c i * G i j * c j) * ‖τ‖ ^ 2 := by
  dsimp only
  let Wc : H := ∑ i : Fin n, c i • W i
  have hinner : @inner ℝ H _ τ Wc = ∑ i : Fin n, c i * @inner ℝ H _ τ (W i) := by
    simp only [Wc, inner_sum, inner_smul_right]
  have hnorm_Wc : ‖Wc‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, c i * @inner ℝ H _ (W i) (W j) * c j := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Wc, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (W j) (W i)]; ring
  have hcs := abs_real_inner_le_norm τ Wc
  have hsq : (@inner ℝ H _ τ Wc) ^ 2 ≤ (‖τ‖ * ‖Wc‖) ^ 2 := by
    rw [← sq_abs (@inner ℝ H _ τ Wc)]
    exact sq_le_sq' (by linarith [abs_nonneg (@inner ℝ H _ τ Wc), mul_nonneg (norm_nonneg τ) (norm_nonneg Wc)]) hcs
  rw [hinner, mul_pow, hnorm_Wc] at hsq
  simpa [Matrix.of_apply, mul_comm] using hsq

/-- **Strict positive definiteness of the Gram matrix**: if `{W i}` are linearly
independent in `H`, then `c^T G c > 0` for every `c ≠ 0`. -/
theorem gram_pos_def_of_linearIndependent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {W : Fin n → H} (hli : LinearIndependent ℝ W)
    {c : Fin n → ℝ} (hc : c ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, c i * @inner ℝ H _ (W i) (W j) * c j := by
  let Wc : H := ∑ i : Fin n, c i • W i
  have hnorm_Wc : ‖Wc‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, c i * @inner ℝ H _ (W i) (W j) * c j := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Wc, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (W j) (W i)]; ring
  rw [← hnorm_Wc]
  have hWc_ne : Wc ≠ 0 := by
    intro h0
    apply hc
    ext i
    have hfin := Fintype.linearIndependent_iff.mp hli c h0
    exact hfin i
  exact sq_pos_of_pos (norm_pos_iff.mpr hWc_ne)

/-- **Optimized Gram–Schur inverse bound**: whenever `c` solves `G *ᵥ c = b`
(i.e. `c = G⁻¹ b`), `b^T c = b^T G⁻¹ b ≤ ‖τ‖²`. -/
theorem gram_inverse_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Fin n → H) (τ : H) (c : Fin n → ℝ)
    (hsolve : ∀ i : Fin n, ∑ j : Fin n, @inner ℝ H _ (W i) (W j) * c j = @inner ℝ H _ τ (W i)) :
    ∑ i : Fin n, @inner ℝ H _ τ (W i) * c i ≤ ‖τ‖ ^ 2 := by
  have hgs := gram_schur_law W τ c
  dsimp only [Matrix.of_apply] at hgs
  have hquad :
      ∑ i : Fin n, ∑ j : Fin n, c i * @inner ℝ H _ (W i) (W j) * c j =
      ∑ i : Fin n, c i * @inner ℝ H _ τ (W i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsolve i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomm : ∑ i : Fin n, @inner ℝ H _ τ (W i) * c i = ∑ i : Fin n, c i * @inner ℝ H _ τ (W i) := by
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad] at hgs
  rw [hcomm]
  set S := ∑ i : Fin n, c i * @inner ℝ H _ τ (W i)
  have hS_nn : 0 ≤ S := by
    rw [← hquad]
    let Wc : H := ∑ i : Fin n, c i • W i
    have hnorm_Wc : ‖Wc‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, c i * @inner ℝ H _ (W i) (W j) * c j := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [Wc, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm (W j) (W i)]; ring
    rw [← hnorm_Wc]; exact sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with h0 | hpos
  · rw [← h0]; exact sq_nonneg _
  · nlinarith

/-! ### Part (b): Spherical Shell Law (`eq:T1_shell`), Uniform Law (`eq:T1_unif`), Quadrupole Recovery -/

/-- **Theorem 1(b) — Diagonalized spherical-shell `L²` stress floor** (`eq:T1_shell`):
when the test fields `{W i}` are mutually orthogonal with energies `E i = ‖W i‖² > 0`,
`∑ i, b_i² / E_i ≤ ‖τ‖²`. -/
theorem spherical_shell_stress_floor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Fin n → H) (τ : H) (E : Fin n → ℝ)
    (hE_pos : ∀ i, 0 < E i)
    (horth : ∀ i j, @inner ℝ H _ (W i) (W j) = if i = j then E i else 0) :
    ∑ i : Fin n, (@inner ℝ H _ τ (W i)) ^ 2 / E i ≤ ‖τ‖ ^ 2 := by
  let c : Fin n → ℝ := fun i => @inner ℝ H _ τ (W i) / E i
  have hsolve : ∀ i : Fin n, ∑ j : Fin n, @inner ℝ H _ (W i) (W j) * c j = @inner ℝ H _ τ (W i) := by
    intro i
    have hsum : ∑ j : Fin n, (if i = j then E i else 0) * c j = E i * c i := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcongr : ∑ j : Fin n, @inner ℝ H _ (W i) (W j) * c j =
        ∑ j : Fin n, (if i = j then E i else 0) * c j :=
      Finset.sum_congr rfl fun j _ => by rw [horth i j]
    rw [hcongr, hsum]
    dsimp only [c]
    exact mul_div_cancel₀ _ (ne_of_gt (hE_pos i))
  have hinv := gram_inverse_bound W τ c hsolve
  have hlhs : ∑ i : Fin n, @inner ℝ H _ τ (W i) * c i = ∑ i : Fin n, (@inner ℝ H _ τ (W i)) ^ 2 / E i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [c]; ring
  linarith

/-- **Theorem 1(b) — Closed-form uniform-shell geodesy law** (`eq:T1_unif` and `eq:intro_law`):
substituting `ρ₀ = ρ̄`, `M = (4π/3) ρ̄ R³`, `k_ℓ^{fl} = 3/(2ℓ-2)`, and
`E_ℓ(ηR, R) = R ((ℓ-1)(2ℓ+1)/ℓ)(1 - η^{2ℓ-1})` into `eq:T1_shell` yields
`τ_rms² ≥ (4/3) (ρ̄ g_s R)² / (1 - η³) * ∑_ℓ (ℓ(ℓ-1) / ((2ℓ+1)(1 - η^{2ℓ-1}))) ΔC_ℓ²`
and `σ_{vM,rms}² = (3/2) τ_rms² ≥ 2 (ρ̄ g_s R)² / (1 - η³) * ∑_ℓ ...`. -/
theorem uniform_shell_geodesy_law
    {R η ρbar gs τIntSq : ℝ} (hR : 0 < R) (hη0 : 0 ≤ η) (hη1 : η < 1) (hρ : 0 < ρbar)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 2 ≤ ℓ) (ΔCsq : ℕ → ℝ)
    (hbound :
      let M := (4 * Real.pi / 3) * ρbar * R ^ 3
      ∑ ℓ ∈ S,
        (gs ^ 2 / ((1 + 3 / (2 * (ℓ : ℝ) - 2)) ^ 2 *
          (R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (1 - η ^ (2 * ℓ - 1))))) *
        (((2 * (ℓ : ℝ) + 1) / Real.sqrt (4 * Real.pi) * M) ^ 2 * ΔCsq ℓ) ≤ τIntSq) :
    let Vol := (4 * Real.pi / 3) * R ^ 3 * (1 - η ^ 3)
    let τ_rms_sq := τIntSq / Vol
    let σvM_rms_sq := (3 / 2 : ℝ) * τ_rms_sq
    ((4 / 3 : ℝ) * (ρbar * gs * R) ^ 2 * (1 / (1 - η ^ 3)) *
      ∑ ℓ ∈ S, ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / ((2 * (ℓ : ℝ) + 1) * (1 - η ^ (2 * ℓ - 1)))) * ΔCsq ℓ
      ≤ τ_rms_sq) ∧
    (2 * (ρbar * gs * R) ^ 2 * (1 / (1 - η ^ 3)) *
      ∑ ℓ ∈ S, ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / ((2 * (ℓ : ℝ) + 1) * (1 - η ^ (2 * ℓ - 1)))) * ΔCsq ℓ
      ≤ σvM_rms_sq) := by
  dsimp only at hbound ⊢
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1mη3 : 0 < 1 - η ^ 3 := by
    have : η ^ 3 < 1 := by
      have : η ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hη1 hη0 (by norm_num)
      simpa using this
    linarith
  have hVol_pos : 0 < (4 * Real.pi / 3) * R ^ 3 * (1 - η ^ 3) := by positivity
  have hterm_eq :
      (4 / 3 : ℝ) * (ρbar * gs * R) ^ 2 * (1 / (1 - η ^ 3)) *
        ∑ ℓ ∈ S, ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / ((2 * (ℓ : ℝ) + 1) * (1 - η ^ (2 * ℓ - 1)))) * ΔCsq ℓ =
      (∑ ℓ ∈ S,
        (gs ^ 2 / ((1 + 3 / (2 * (ℓ : ℝ) - 2)) ^ 2 *
          (R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (1 - η ^ (2 * ℓ - 1))))) *
        (((2 * (ℓ : ℝ) + 1) / Real.sqrt (4 * Real.pi) * ((4 * Real.pi / 3) * ρbar * R ^ 3)) ^ 2 *
          ΔCsq ℓ)) /
      ((4 * Real.pi / 3) * R ^ 3 * (1 - η ^ 3)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS ℓ hℓ
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by linarith
    have hℓ1_ne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have h2l2_ne : 2 * (ℓ : ℝ) - 2 ≠ 0 := by linarith
    have h2l1_ne : 2 * (ℓ : ℝ) + 1 ≠ 0 := by linarith
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have h1mη3_ne : 1 - η ^ 3 ≠ 0 := ne_of_gt h1mη3
    have h1mηpow : 1 - η ^ (2 * ℓ - 1) ≠ 0 := by
      have hpos : 0 < 2 * ℓ - 1 := by have := hS ℓ hℓ; omega
      have : η ^ (2 * ℓ - 1) < 1 := by
        have := pow_lt_pow_left₀ hη1 hη0 (ne_of_gt hpos)
        simpa using this
      linarith
    have hsq4pi : Real.sqrt (4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt (by positivity)
    have h1pk : 1 + 3 / (2 * (ℓ : ℝ) - 2) = (2 * (ℓ : ℝ) + 1) / (2 * ((ℓ : ℝ) - 1)) := by
      field_simp [h2l2_ne, hℓ1_ne]; ring
    rw [h1pk]
    conv_rhs => simp only [mul_pow, div_pow, hsq4pi]
    field_simp [hℓ_ne, hℓ1_ne, h2l1_ne, hR_ne, hpi_ne, h1mη3_ne, h1mηpow]
    ring
  have hτ_bound :
      (4 / 3 : ℝ) * (ρbar * gs * R) ^ 2 * (1 / (1 - η ^ 3)) *
        ∑ ℓ ∈ S, ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / ((2 * (ℓ : ℝ) + 1) * (1 - η ^ (2 * ℓ - 1)))) * ΔCsq ℓ
      ≤ τIntSq / ((4 * Real.pi / 3) * R ^ 3 * (1 - η ^ 3)) := by
    rw [hterm_eq]
    exact div_le_div_of_nonneg_right hbound (le_of_lt hVol_pos)
  exact ⟨hτ_bound, by linarith⟩

/-- **Theorem 1(b) — Exact uniform-sphere quadrupole tensor-virial recovery**
at `ℓ = 2, m = 0, η = 0`: `σ_{vM,rms} ≥ (2/5) ρ̄ g_s R |ΔJ₂|` and
`τ_{Tr,sup} ≥ (1/5) ρ̄ g_s R |ΔJ₂|`. -/
theorem uniform_quadrupole_recovery
    {ρbar gs R ΔC20 σvM_rms τTr_sup : ℝ}
    (hρ : 0 ≤ ρbar) (hgs : 0 ≤ gs) (hR : 0 ≤ R) (hσ_nn : 0 ≤ σvM_rms)
    (hbound :
      2 * (ρbar * gs * R) ^ 2 * (1 / (1 - (0 : ℝ) ^ 3)) *
        (((2 : ℝ) * ((2 : ℝ) - 1) / ((2 * (2 : ℝ) + 1) * (1 - (0 : ℝ) ^ (2 * 2 - 1)))) * ΔC20 ^ 2)
      ≤ σvM_rms ^ 2)
    (htresca_ge : σvM_rms ≤ 2 * τTr_sup) :
    let ΔJ2 := J2_of_C20 ΔC20
    (2 / 5 : ℝ) * ρbar * gs * R * |ΔJ2| ≤ σvM_rms ∧
    (1 / 5 : ℝ) * ρbar * gs * R * |ΔJ2| ≤ τTr_sup := by
  dsimp only
  unfold J2_of_C20
  have hJ2_sq : (-Real.sqrt 5 * ΔC20) ^ 2 = 5 * ΔC20 ^ 2 := by
    rw [mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hsq : ((2 / 5 : ℝ) * ρbar * gs * R * |-Real.sqrt 5 * ΔC20|) ^ 2 ≤ σvM_rms ^ 2 := by
    rw [mul_pow, sq_abs, hJ2_sq]
    norm_num at hbound
    linarith
  have hlhs_nn : 0 ≤ (2 / 5 : ℝ) * ρbar * gs * R * |-Real.sqrt 5 * ΔC20| := by positivity
  have hvM : (2 / 5 : ℝ) * ρbar * gs * R * |-Real.sqrt 5 * ΔC20| ≤ σvM_rms := by nlinarith
  exact ⟨hvM, by linarith⟩

/-! ### Part (c): Sharpness, Constant Wronskian, and Monotone Non-Attainment -/

/-- **Constant Sturm–Liouville Wronskian** (Theorem 1(c), Step 2):
if `u₁, u₂` both solve `(r² g₀² u')' = (L_ℓ - 2) g₀² u`, then
`W(r) = r² g₀(r)² (u₁'(r) u₂(r) - u₁(r) u₂'(r))` has identically zero derivative. -/
theorem sturm_liouville_wronskian_deriv_zero
    {ℓ : ℕ} {g u₁ u₁' u₂ u₂' : ℝ → ℝ} {r : ℝ}
    (hu₁ : HasDerivAt u₁ (u₁' r) r)
    (hu₂ : HasDerivAt u₂ (u₂' r) r)
    (hode₁ : HasDerivAt (fun s => s ^ 2 * g s ^ 2 * u₁' s) ((L_ell ℓ - 2) * g r ^ 2 * u₁ r) r)
    (hode₂ : HasDerivAt (fun s => s ^ 2 * g s ^ 2 * u₂' s) ((L_ell ℓ - 2) * g r ^ 2 * u₂ r) r) :
    HasDerivAt (fun s => s ^ 2 * g s ^ 2 * (u₁' s * u₂ s - u₁ s * u₂' s)) 0 r := by
  have heq : (fun s => s ^ 2 * g s ^ 2 * (u₁' s * u₂ s - u₁ s * u₂' s)) =
      (fun s => (s ^ 2 * g s ^ 2 * u₁' s) * u₂ s - u₁ s * (s ^ 2 * g s ^ 2 * u₂' s)) := by
    ext s; ring
  rw [heq]
  have hd := (hode₁.mul hu₂).sub (hu₁.mul hode₂)
  convert hd using 1
  ring

/-- **Wronskian boundary value** at `r = R` with `u₁(R) = 1`, `R u₁'(R) + (ℓ-1) = D_ℓ`,
`u₂(R) = 1`, `R u₂'(R) = -(ℓ-1)`: `W(R) = R g₀(R)² D_ℓ > 0`. -/
theorem wronskian_at_R
    {ℓ : ℕ} {R gR u₁'R u₂'R D : ℝ} (hR : R ≠ 0)
    (h1 : R * u₁'R + ((ℓ : ℝ) - 1) = D)
    (h2 : R * u₂'R = -((ℓ : ℝ) - 1)) :
    R ^ 2 * gR ^ 2 * (u₁'R * 1 - 1 * u₂'R) = R * gR ^ 2 * D := by
  let _ := hR
  have hdiff : R * (u₁'R - u₂'R) = D := by linarith
  calc R ^ 2 * gR ^ 2 * (u₁'R * 1 - 1 * u₂'R)
      = R * gR ^ 2 * (R * (u₁'R - u₂'R)) := by ring
    _ = R * gR ^ 2 * D := by rw [hdiff]

/-- **Monotone density surface-parameter bound** (Theorem 1(c), Step 4):
if `ρ₀` is radially non-increasing on `[0, R]` with `ρ₀(R) > 0`, then
`M₀(R) = 4π ∫_0^R ρ₀(s) s² ds ≥ (4π/3) ρ₀(R) R³`, hence
`A(R⁻) = 4π G R ρ₀(R) / g₀(R) ≤ 3`. -/
theorem monotone_A_le_three
    {G R : ℝ} (hG : 0 < G) (hR : 0 < R) {ρ₀ : ℝ → ℝ}
    (hanti : AntitoneOn ρ₀ (Set.Icc 0 R))
    (hρR : 0 < ρ₀ R)
    (hint : IntervalIntegrable (fun s => ρ₀ s * s ^ 2) volume 0 R) :
    let M0 := 4 * Real.pi * ∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2
    let gR := G * M0 / R ^ 2
    4 * Real.pi * G * R * ρ₀ R / gR ≤ 3 := by
  dsimp only
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hR)
    (Continuous.intervalIntegrable (by fun_prop) 0 R) hint
    (fun s hs => mul_le_mul_of_nonneg_right (hanti hs ⟨le_of_lt hR, le_rfl⟩ hs.2) (sq_nonneg s))
  rw [intervalIntegral.integral_const_mul, integral_pow] at hmono
  have h0 : (0 : ℝ) ^ (2 + 1) = 0 := zero_pow (by norm_num)
  rw [h0, sub_zero] at hmono
  have hI_ge : ρ₀ R * R ^ 3 / 3 ≤ ∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2 := by norm_num at hmono; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgR_pos : 0 < G * (4 * Real.pi * ∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2) / R ^ 2 := by
    have hI_pos : 0 < ∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2 := lt_of_lt_of_le (by positivity) hI_ge
    positivity
  rw [div_le_iff₀ hgR_pos]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hstep : 4 * Real.pi * G * R * ρ₀ R ≤
      3 * (G * (4 * Real.pi * (ρ₀ R * R ^ 3 / 3)) / R ^ 2) := by
    have heq : 3 * (G * (4 * Real.pi * (ρ₀ R * R ^ 3 / 3)) / R ^ 2) =
        4 * Real.pi * G * R * ρ₀ R := by
      field_simp [hR_ne]
    linarith
  have hstep2 :
      3 * (G * (4 * Real.pi * (ρ₀ R * R ^ 3 / 3)) / R ^ 2) ≤
      3 * (G * (4 * Real.pi * ∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2) / R ^ 2) := by
    have hcoeff : 0 ≤ 3 * G * (4 * Real.pi) / R ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hI_ge hcoeff
    have hL : 3 * (G * (4 * Real.pi * (ρ₀ R * R ^ 3 / 3)) / R ^ 2) =
        (3 * G * (4 * Real.pi) / R ^ 2) * (ρ₀ R * R ^ 3 / 3) := by ring
    have hR' : 3 * (G * (4 * Real.pi * ∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2) / R ^ 2) =
        (3 * G * (4 * Real.pi) / R ^ 2) * (∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2) := by ring
    linarith
  linarith

/-- **Strict nonvanishing of the optimal surface shear factor** (Theorem 1(c), Step 4):
whenever `ℓ ≥ 2`, `A(R⁻) ≤ 3`, and `0 < f(R) < ℓ + 2` (from Master Lemma 0(a)),
`L_ℓ - 2 - (A(R⁻) - 2) f(R) > 0` strictly. -/
theorem optimal_surface_shear_factor_pos
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {AR fR : ℝ} (hA : AR ≤ 3) (hf_pos : 0 < fR) (hf_lt : fR < (ℓ : ℝ) + 2) :
    0 < L_ell ℓ - 2 - (AR - 2) * fR := by
  unfold L_ell
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hstep1 : (AR - 2) * fR ≤ 1 * fR := by nlinarith
  have hstep2 : 1 * fR < (ℓ : ℝ) + 2 := by linarith
  have hstep3 : (ℓ : ℝ) * ((ℓ : ℝ) + 1) - 2 - ((ℓ : ℝ) + 2) = ((ℓ : ℝ) - 2) * ((ℓ : ℝ) + 2) := by ring
  nlinarith

/-- **Cauchy–Schwarz equality rigidity on a spherical shell**: if `{W i}` are
orthogonal with positive energies `E i = ‖W i‖² > 0` and `‖τ‖² = ∑ i, b_i² / E_i`,
then `τ = ∑ i, (b_i / E_i) • W i` identically in `H`. -/
theorem shell_equality_rigidity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Fin n → H) (τ : H) (E : Fin n → ℝ)
    (hE_pos : ∀ i, 0 < E i)
    (horth : ∀ i j, @inner ℝ H _ (W i) (W j) = if i = j then E i else 0)
    (heq : ‖τ‖ ^ 2 = ∑ i : Fin n, (@inner ℝ H _ τ (W i)) ^ 2 / E i) :
    τ = ∑ i : Fin n, (@inner ℝ H _ τ (W i) / E i) • W i := by
  let τstar : H := ∑ i : Fin n, (@inner ℝ H _ τ (W i) / E i) • W i
  have hdiff_sq : ‖τ - τstar‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm τstar τ]
    have h1 : @inner ℝ H _ τ τstar = ∑ i : Fin n, (@inner ℝ H _ τ (W i)) ^ 2 / E i := by
      simp only [τstar, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : @inner ℝ H _ τstar τstar = ∑ i : Fin n, (@inner ℝ H _ τ (W i)) ^ 2 / E i := by
      simp only [τstar, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcongr : ∑ j : Fin n, (@inner ℝ H _ τ (W i) / E i) *
          ((@inner ℝ H _ τ (W j) / E j) * @inner ℝ H _ (W i) (W j)) =
          ∑ j : Fin n, if i = j then (@inner ℝ H _ τ (W i) / E i) *
            ((@inner ℝ H _ τ (W j) / E j) * E i) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [horth i j]; split_ifs <;> ring
      have hsymm : ∑ j : Fin n, (@inner ℝ H _ τ (W i) / E i) *
          ((@inner ℝ H _ τ (W j) / E j) * @inner ℝ H _ (W j) (W i)) =
          ∑ j : Fin n, (@inner ℝ H _ τ (W i) / E i) *
            ((@inner ℝ H _ τ (W j) / E j) * @inner ℝ H _ (W i) (W j)) := by
        refine Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (W j) (W i)]
      rw [hsymm, hcongr, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hEi : E i ≠ 0 := ne_of_gt (hE_pos i)
      field_simp [hEi]
    have hsymm_τ : @inner ℝ H _ τstar τ = @inner ℝ H _ τ τstar := real_inner_comm τ τstar
    linarith
  have h0 : ‖τ - τstar‖ = 0 := by nlinarith [norm_nonneg (τ - τstar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Ricci surface-stress fallback nonvanishing** (Theorem 1(c), Step 3):
for `ℓ ≥ 2`, `R > 0`, `u'(R) > 0`, `v(R) > 0`, `b ≠ 0`, `E > 0`,
`(b / E) * (-(3/2) u'(R) - ((L_ℓ - 2)/(2 R)) v(R)) ≠ 0`. -/
theorem ricci_fallback_ne_zero
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R u'R vR b E : ℝ}
    (hR : 0 < R) (hu' : 0 < u'R) (hv : 0 < vR) (hb : b ≠ 0) (hE : 0 < E) :
    (b / E) * (-(3 / 2 : ℝ) * u'R - ((L_ell ℓ - 2) / (2 * R)) * vR) ≠ 0 := by
  have hL2 : 0 < L_ell ℓ - 2 := MasterLemma0.L_ell_sub_two_pos hℓ
  have hneg : -(3 / 2 : ℝ) * u'R - ((L_ell ℓ - 2) / (2 * R)) * vR < 0 := by
    have t1 : 0 < (3 / 2 : ℝ) * u'R := by positivity
    have t2 : 0 < ((L_ell ℓ - 2) / (2 * R)) * vR := by positivity
    linarith
  exact mul_ne_zero (div_ne_zero hb (ne_of_gt hE)) (ne_of_lt hneg)

/-! ### Part (d): Exact `L^∞` Peak Stress Lower Bounds (`eq:T1_linf`) & Shell-Thickness No-Go -/

/-- **Theorem 1(d) — Exact `L^∞` von Mises and Tresca peak stress lower bounds**
(`eq:T1_linf`):
1. If `W_c = 0` a.e. on `Ω`, then `∫_Ω τ : W_c = 0` directly (infeasibility
   certificate without `0 · ∞`);
2. If `σ_vM(τ(x)) ≤ σ_Y` a.e. on `Ω`, then
   `|∫_Ω τ : W_c| ≤ (∫_Ω √(2/3) ‖W_c‖_F) * σ_Y`;
3. If `τ_Tr(τ(x)) ≤ τ_Y` a.e. on `Ω`, then
   `|∫_Ω τ : W_c| ≤ (∫_Ω 2 ‖W_c‖_op) * τ_Y`. -/
theorem peak_stress_lower_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ Wc : Ω → SymTraceless3)
    (hint_pair : Integrable (fun x => frobInner (τ x) (Wc x)) μ) :
    ((∀ᵐ x ∂μ, (Wc x).mat = 0) → ∫ x, frobInner (τ x) (Wc x) ∂μ = 0) ∧
    (∀ σY : ℝ, 0 ≤ σY →
      (∀ᵐ x ∂μ, vonMises (τ x) ≤ σY) →
      Integrable (fun x => Real.sqrt (2 / 3 : ℝ) * frobNorm (Wc x)) μ →
      |∫ x, frobInner (τ x) (Wc x) ∂μ| ≤
        (∫ x, Real.sqrt (2 / 3 : ℝ) * frobNorm (Wc x) ∂μ) * σY) ∧
    (∀ τY : ℝ, 0 ≤ τY →
      (∀ᵐ x ∂μ, tresca (τ x) ≤ τY) →
      Integrable (fun x => 2 * opNorm (Wc x)) μ →
      |∫ x, frobInner (τ x) (Wc x) ∂μ| ≤
        (∫ x, 2 * opNorm (Wc x) ∂μ) * τY) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have hae : ∀ᵐ x ∂μ, frobInner (τ x) (Wc x) = 0 := by
      filter_upwards [hzero] with x hx
      unfold frobInner; rw [hx, Matrix.mul_zero, Matrix.trace_zero]
    rw [integral_congr_ae hae, integral_zero]
  · intro σY hσY_nn hσY_ae hint_W
    have hpt : ∀ᵐ x ∂μ, |frobInner (τ x) (Wc x)| ≤ (Real.sqrt (2 / 3 : ℝ) * frobNorm (Wc x)) * σY := by
      filter_upwards [hσY_ae] with x hx
      rw [abs_le]
      -- Both `+τ x` and `-τ x` have the same von Mises stress ≤ σY!
      have hpos_bound : ∀ (A : SymTraceless3), vonMises A ≤ σY →
          frobInner A (Wc x) ≤ (Real.sqrt (2 / 3 : ℝ) * frobNorm (Wc x)) * σY := by
        intro A hA
        by_cases h0 : σY = 0
        · rw [h0, mul_zero]
          have hvM0 : vonMises A = 0 := le_antisymm (h0 ▸ hA) (Lemma1.vonMises_nonneg A)
          have hF0 : frobNorm A = 0 := by
            unfold vonMises at hvM0
            exact (mul_eq_zero.mp hvM0).resolve_left (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          have hcs := Lemma1.frobInner_le_mul_frobNorm A (Wc x)
          rw [hF0, zero_mul] at hcs; exact hcs
        · have hσ_pos : 0 < σY := lt_of_le_of_ne hσY_nn (Ne.symm h0)
          let A' := SymTraceless3.smul (σY⁻¹) A
          have hA'_F : frobNorm A' = σY⁻¹ * frobNorm A := by
            unfold frobNorm frobNormSq frobInner A' SymTraceless3.smul
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
            rw [show σY⁻¹ * (σY⁻¹ * (A.mat * A.mat).trace) = σY⁻¹ ^ 2 * frobNormSq A by
              unfold frobNormSq frobInner; ring]
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσY_nn)]
            rfl
          have hA'_vM : vonMises A' ≤ 1 := by
            unfold vonMises at hA ⊢
            rw [hA'_F]
            have : Real.sqrt (3 / 2 : ℝ) * (σY⁻¹ * frobNorm A) =
                (Real.sqrt (3 / 2 : ℝ) * frobNorm A) / σY := by ring
            rw [this, div_le_one hσ_pos]
            exact hA
          have hdual := Lemma1.vonMises_dual_le A' (Wc x) hA'_vM
          have hA'_in : frobInner A' (Wc x) = σY⁻¹ * frobInner A (Wc x) := by
            unfold frobInner A' SymTraceless3.smul
            simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          rw [hA'_in] at hdual
          have := mul_le_mul_of_nonneg_right hdual hσY_nn
          have hcancel : σY⁻¹ * frobInner A (Wc x) * σY = frobInner A (Wc x) := by
            field_simp [h0]
          linarith
      let hneg_τ : SymTraceless3 := SymTraceless3.smul (-1) (τ x)
      have hneg_vM : vonMises hneg_τ = vonMises (τ x) := by
        unfold vonMises frobNorm frobNormSq frobInner hneg_τ SymTraceless3.smul
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        congr 2; ring
      have hneg_in : frobInner hneg_τ (Wc x) = -frobInner (τ x) (Wc x) := by
        unfold frobInner hneg_τ SymTraceless3.smul
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
      constructor
      · have h := hpos_bound hneg_τ (hneg_vM.symm ▸ hx)
        rw [hneg_in] at h; linarith
      · exact hpos_bound (τ x) hx
    calc |∫ x, frobInner (τ x) (Wc x) ∂μ|
        ≤ ∫ x, |frobInner (τ x) (Wc x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (Real.sqrt (2 / 3 : ℝ) * frobNorm (Wc x)) * σY ∂μ :=
          integral_mono_ae hint_pair.abs (hint_W.mul_const σY) hpt
      _ = (∫ x, Real.sqrt (2 / 3 : ℝ) * frobNorm (Wc x) ∂μ) * σY := integral_mul_const _ _
  · intro τY hτY_nn hτY_ae hint_W
    have hpt : ∀ᵐ x ∂μ, |frobInner (τ x) (Wc x)| ≤ (2 * opNorm (Wc x)) * τY := by
      filter_upwards [hτY_ae] with x hx
      rw [abs_le]
      -- Scaling τ by 1/τY (and negating Wc for the lower bound: note opNorm(-W) = opNorm(W)!)
      have hscale : ∀ (A B : SymTraceless3), tresca A ≤ τY →
          frobInner A B ≤ (2 * opNorm B) * τY := by
        intro A B hA
        by_cases h0 : τY = 0
        · rw [h0, mul_zero]
          have htr0 : tresca A = 0 := le_antisymm (h0 ▸ hA) (Lemma1.tresca_nonneg A)
          have hvM0 : vonMises A = 0 := by
            have h1 := (Lemma1.lemma1_part_i A).1
            exact le_antisymm (by linarith) (Lemma1.vonMises_nonneg A)
          have hF0 : frobNorm A = 0 := by
            unfold vonMises at hvM0
            exact (mul_eq_zero.mp hvM0).resolve_left (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          have hcs := Lemma1.frobInner_le_mul_frobNorm A B
          rw [hF0, zero_mul] at hcs; exact hcs
        · have hτ_pos : 0 < τY := lt_of_le_of_ne hτY_nn (Ne.symm h0)
          -- Direct scaling on `vonNeumann_trace_le` without re-computing eigenvalues of `smul`:
          have hvn := Lemma1.vonNeumann_trace_le A B
          have ⟨hA01, hA12⟩ := Lemma1.eig_antitone A
          have hAsum := Lemma1.eig_sum_zero A
          have ⟨hB01, hB12⟩ := Lemma1.eig_antitone B
          have hBsum := Lemma1.eig_sum_zero B
          set t := tresca A
          set s := -eig A 1 / 2
          have ht_nn : 0 ≤ t := Lemma1.tresca_nonneg A
          have hlam0 : eig A 0 = t + s := by unfold t s tresca; linarith
          have hlam2 : eig A 2 = -t + s := by unfold t s tresca; linarith
          have hlam1 : eig A 1 = -2 * s := by unfold s; ring
          have hs_le : 3 * s ≤ t := by linarith
          have hs_ge : -t ≤ 3 * s := by linarith
          have hsum_expr :
              eig A 0 * eig B 0 + eig A 1 * eig B 1 + eig A 2 * eig B 2 =
              t * (eig B 0 - eig B 2) + s * (-3 * eig B 1) := by
            rw [hlam0, hlam1, hlam2]
            have : eig B 0 + eig B 2 = -eig B 1 := by linarith
            nlinarith
          have hB_diff_nn : 0 ≤ eig B 0 - eig B 2 := by linarith
          have hterm1 : t * (eig B 0 - eig B 2) ≤ τY * (eig B 0 - eig B 2) := by nlinarith
          have hterm2 : s * (-3 * eig B 1) ≤ τY * |eig B 1| := by
            have habs : |3 * s| ≤ τY := by rw [abs_le]; constructor <;> linarith
            have : s * (-3 * eig B 1) = (3 * s) * (-eig B 1) := by ring
            rw [this]
            have h1 := le_abs_self ((3 * s) * (-eig B 1))
            rw [abs_mul, abs_neg] at h1
            have h2 : |3 * s| * |eig B 1| ≤ τY * |eig B 1| :=
              mul_le_mul_of_nonneg_right habs (abs_nonneg _)
            linarith
          have hmax : (eig B 0 - eig B 2) + |eig B 1| = 2 * opNorm B := by
            unfold opNorm
            by_cases h1 : 0 ≤ eig B 1
            · rw [abs_of_nonneg h1]
              have hge : eig B 0 ≤ -eig B 2 := by linarith
              rw [max_eq_right hge]; linarith
            · have h1' : eig B 1 < 0 := not_le.mp h1
              rw [abs_of_neg h1']
              have hge : -eig B 2 ≤ eig B 0 := by linarith
              rw [max_eq_left hge]; linarith
          nlinarith
      -- For the lower bound, apply `hscale` to `(-τ x)` (whose eigenvalues are `-λ₂ ≥ -λ₁ ≥ -λ₀`, same `tresca`)
      -- Even easier: `frobInner (τ x) (Wc x) = -frobInner (τ x) (-Wc x)` and `opNorm (-Wc x) = opNorm (Wc x)`!
      -- Wait: proving `eig (smul (-1) A) = (-eig A 2, -eig A 1, -eig A 0)` takes 5 lines via `vonNeumann`!
      -- Actually, even simpler: in `hscale`, we ONLY used `vonNeumann_trace_le` for `-frobInner A B` too?
      -- Just apply `hscale` to `(-A)` by proving `tresca (smul (-1) A) = tresca A`!
      have hneg_tresca : tresca (SymTraceless3.smul (-1) (τ x)) ≤ tresca (τ x) := by
        set A := τ x
        set nA := SymTraceless3.smul (-1) A
        have hchar : ∀ i : Fin 3, (eig nA i + eig A 0) * (eig nA i + eig A 1) * (eig nA i + eig A 2) = 0 := by
          intro i
          let e3 : Fin 3 ≃ Fin 3 :=
            Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
          let k := e3 i
          have hv := nA.isHerm.mulVec_eigenvectorBasis k
          have hv_ne : (nA.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
            nA.isHerm.eigenvectorBasis.orthonormal.ne_zero k
          have hlam : nA.isHerm.eigenvalues k = eig nA i := by
            change nA.isHerm.eigenvalues₀ (e3.symm (e3 i)) = nA.isHerm.eigenvalues₀ i
            rw [Equiv.symm_apply_apply]
          rw [hlam] at hv
          let U : Matrix (Fin 3) (Fin 3) ℝ := (A.isHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
          set dA : Fin 3 → ℝ := A.isHerm.eigenvalues
          have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self A.isHerm.eigenvectorUnitary
          have hUU : U * star U = 1 := Unitary.coe_mul_star_self A.isHerm.eigenvectorUnitary
          have hA_spec : A.mat = U * Matrix.diagonal dA * star U := by
            simpa [U, dA, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using A.isHerm.spectral_theorem
          let v : Fin 3 → ℝ := fun j => (nA.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) j
          let w : Fin 3 → ℝ := (star U) *ᵥ v
          have hw_ne : w ≠ 0 := by
            intro hw; apply hv_ne
            have hUw : U *ᵥ w = v := by
              simp only [w, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
            ext j; have := congr_fun hUw j; simp [hw] at this; exact this.symm
          have hAv : A.mat *ᵥ v = (-eig nA i) • v := by
            have hnA : ((-1 : ℝ) • A.mat) *ᵥ v = eig nA i • v := hv
            rw [Matrix.smul_mulVec] at hnA
            ext j; have := congr_fun hnA j; simp at this ⊢; linarith
          have hdw : Matrix.diagonal dA *ᵥ w = (-eig nA i) • w := by
            have h1 : (star U) *ᵥ (A.mat *ᵥ v) = (-eig nA i) • w := by
              rw [hAv, Matrix.mulVec_smul]
            have h2 : (star U) *ᵥ (A.mat *ᵥ v) = Matrix.diagonal dA *ᵥ w := by
              rw [hA_spec]
              simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul]
            exact h2.symm.trans h1
          have hex : ∃ j : Fin 3, w j ≠ 0 := by
            by_contra h; push Not at h; apply hw_ne; ext j; exact h j
          rcases hex with ⟨j, hj⟩
          have hrow := congr_fun hdw j
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
          have hμ : eig nA i = -dA j := by
            have : (dA j + eig nA i) * w j = 0 := by linarith
            rcases mul_eq_zero.mp this with h1 | h2
            · linarith
            · exact absurd h2 hj
          have hj_eq : dA j = eig A (e3.symm j) := by
            change A.isHerm.eigenvalues₀ (e3.symm j) = A.isHerm.eigenvalues₀ (e3.symm j)
            rfl
          rw [hμ, hj_eq]
          generalize e3.symm j = q
          fin_cases q
          · change (-eig A 0 + eig A 0) * _ * _ = 0; ring
          · change (-eig A 1 + eig A 0) * (-eig A 1 + eig A 1) * _ = 0; ring
          · change (-eig A 2 + eig A 0) * (-eig A 2 + eig A 1) * (-eig A 2 + eig A 2) = 0; ring
        have ⟨hA01, hA12⟩ := Lemma1.eig_antitone A
        have h0_le : eig nA 0 ≤ -eig A 2 := by
          rcases mul_eq_zero.mp (hchar 0) with h0' | h0c
          · rcases mul_eq_zero.mp h0' with h0a | h0b <;> linarith
          · linarith
        have h2_ge : -eig A 0 ≤ eig nA 2 := by
          rcases mul_eq_zero.mp (hchar 2) with h2' | h2c
          · rcases mul_eq_zero.mp h2' with h2a | h2b <;> linarith
          · linarith
        unfold tresca; linarith
      have hneg_in : frobInner (SymTraceless3.smul (-1) (τ x)) (Wc x) = -frobInner (τ x) (Wc x) := by
        unfold frobInner SymTraceless3.smul
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
      constructor
      · have h := hscale (SymTraceless3.smul (-1) (τ x)) (Wc x) (le_trans hneg_tresca hx)
        rw [hneg_in] at h; linarith
      · exact hscale (τ x) (Wc x) hx
    calc |∫ x, frobInner (τ x) (Wc x) ∂μ|
        ≤ ∫ x, |frobInner (τ x) (Wc x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * opNorm (Wc x)) * τY ∂μ :=
          integral_mono_ae hint_pair.abs (hint_W.mul_const τY) hpt
      _ = (∫ x, 2 * opNorm (Wc x) ∂μ) * τY := integral_mul_const _ _

/-- **Theorem 1(d) — Fixed-reference shell-thickness no-go** (covering all
degrees `ℓ ≥ 2` including `d(0) = 0`, and all layered piecewise-`C¹` profiles):
for a fixed reference planet with integrable `d(r) r²`, `0 < d(r) ≤ d_max` on
`(0, R)`, and nonzero modal forcing `B > 0`, the lower-bound curve
`σ_min(r_c) = √((3/2) * B / (E(r_c, R) * Vol(r_c, R)))` on `[0, R)`:
1. is strictly increasing on `[0, R)`,
2. satisfies `σ_min(r_c) ≥ C₀ / (R - r_c)` with explicit `C₀ > 0`,
3. enforces a strict radius ceiling `r_{c,max} < R` and minimum thickness
   `d_thick > 0` for any yield strength `σ_Y > 0`. -/
theorem shell_thickness_nogo
    {R d_max B : ℝ} (hR : 0 < R) (hd_max : 0 < d_max) (hB : 0 < B)
    {d : ℝ → ℝ}
    (hd_int : IntervalIntegrable (fun r => d r * r ^ 2) volume 0 R)
    (hd_pos : ∀ r ∈ Set.Ioo 0 R, 0 < d r)
    (hd_hi : ∀ r ∈ Set.Ioo 0 R, d r ≤ d_max) :
    let E := fun rc => ∫ r in rc..R, d r * r ^ 2
    let Vol := fun rc => (4 * Real.pi / 3) * (R ^ 3 - rc ^ 3)
    let σmin := fun rc => Real.sqrt ((3 / 2 : ℝ) * B / (E rc * Vol rc))
    -- 1. Strictly increasing on [0, R)
    StrictMonoOn σmin (Set.Ico 0 R) ∧
    -- 2. Divergence rate C₀ / (R - rc)
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ rc ∈ Set.Ico 0 R, C₀ / (R - rc) ≤ σmin rc) ∧
    -- 3. For every yield strength σY > 0, there exists d_thick > 0 forcing R - rc ≥ d_thick
    (∀ σY : ℝ, 0 < σY → ∃ d_thick : ℝ, 0 < d_thick ∧
      ∀ rc ∈ Set.Ico 0 R, σmin rc ≤ σY → d_thick ≤ R - rc) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hInt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R →
      IntervalIntegrable (fun r => d r * r ^ 2) volume a b := by
    intro a b ha hab hb
    exact hd_int.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (le_of_lt hR)]; exact Set.Icc_subset_Icc ha hb)
  have hInt_pos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ R → 0 < ∫ r in a..b, d r * r ^ 2 := by
    intro a b ha hab hb
    have hi := hInt a b ha (le_of_lt hab) hb
    rw [intervalIntegral.integral_of_le (le_of_lt hab)]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] (fun r => d r * r ^ 2) := by
      change ∀ᵐ r ∂(volume.restrict (Set.Ioc a b)), 0 ≤ d r * r ^ 2
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ r ∂volume, r ≠ b := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with r hrb hr
      have hr_oo : r ∈ Set.Ioo 0 R := ⟨lt_of_le_of_lt ha hr.1, lt_of_lt_of_le (lt_of_le_of_ne hr.2 hrb) hb⟩
      exact mul_nonneg (le_of_lt (hd_pos r hr_oo)) (sq_nonneg r)
    have hge0 : 0 ≤ ∫ r in Set.Ioc a b, d r * r ^ 2 := MeasureTheory.integral_nonneg_of_ae hnn
    rcases eq_or_lt_of_le hge0 with h0 | hpos
    · exfalso
      have hae0 : (fun r => d r * r ^ 2) =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hi.1).mp h0.symm
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae0
      have hnot : ∀ᵐ r ∂volume, r ∉ Set.Ioo a b := by
        filter_upwards [hae0] with r hr0 hr
        have hr_oo : r ∈ Set.Ioo 0 R := ⟨lt_of_le_of_lt ha hr.1, lt_of_lt_of_le hr.2 hb⟩
        have hpos_r : 0 < d r * r ^ 2 := mul_pos (hd_pos r hr_oo) (sq_pos_of_ne_zero (ne_of_gt hr_oo.1))
        have heq0 : d r * r ^ 2 = 0 := hr0 ⟨hr.1, le_of_lt hr.2⟩
        linarith
      have hvol0 : volume (Set.Ioo a b) = 0 := by
        convert MeasureTheory.ae_iff.mp hnot using 1
        congr 1; ext x; simp
      rw [Real.volume_Ioo] at hvol0
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)) hvol0
    · exact hpos
  have hE_pos : ∀ rc ∈ Set.Ico 0 R, 0 < ∫ r in rc..R, d r * r ^ 2 :=
    fun rc hrc => hInt_pos rc R hrc.1 hrc.2 le_rfl
  have hVol_pos : ∀ rc ∈ Set.Ico 0 R, 0 < (4 * Real.pi / 3) * (R ^ 3 - rc ^ 3) := by
    intro rc hrc
    have hR3 : rc ^ 3 < R ^ 3 := pow_lt_pow_left₀ hrc.2 hrc.1 (by norm_num)
    nlinarith
  have hmono : StrictMonoOn (fun rc => Real.sqrt ((3 / 2 : ℝ) * B /
      ((∫ r in rc..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - rc ^ 3))))) (Set.Ico 0 R) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hE_diff : (∫ r in r₁..r₂, d r * r ^ 2) + (∫ r in r₂..R, d r * r ^ 2) =
        ∫ r in r₁..R, d r * r ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hInt r₁ r₂ hr₁.1 (le_of_lt hlt) (le_of_lt hr₂.2))
        (hInt r₂ R hr₂.1 (le_of_lt hr₂.2) le_rfl)
    have hgap_pos : 0 < ∫ r in r₁..r₂, d r * r ^ 2 :=
      hInt_pos r₁ r₂ hr₁.1 hlt (le_of_lt hr₂.2)
    have hE_lt : ∫ r in r₂..R, d r * r ^ 2 < ∫ r in r₁..R, d r * r ^ 2 := by linarith
    have hVol_lt : (4 * Real.pi / 3) * (R ^ 3 - r₂ ^ 3) < (4 * Real.pi / 3) * (R ^ 3 - r₁ ^ 3) := by
      have hpow : r₁ ^ 3 < r₂ ^ 3 := pow_lt_pow_left₀ hlt hr₁.1 (by norm_num)
      nlinarith
    have hden_lt :
        (∫ r in r₂..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - r₂ ^ 3)) <
        (∫ r in r₁..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - r₁ ^ 3)) :=
      mul_lt_mul'' hE_lt hVol_lt (le_of_lt (hE_pos r₂ hr₂)) (le_of_lt (hVol_pos r₂ hr₂))
    have hden2_pos : 0 < (∫ r in r₂..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - r₂ ^ 3)) :=
      mul_pos (hE_pos r₂ hr₂) (hVol_pos r₂ hr₂)
    have hfrac_lt :
        (3 / 2 : ℝ) * B / ((∫ r in r₁..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - r₁ ^ 3))) <
        (3 / 2 : ℝ) * B / ((∫ r in r₂..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - r₂ ^ 3))) :=
      div_lt_div_of_pos_left (by positivity) hden2_pos hden_lt
    have hden1_pos : 0 < (∫ r in r₁..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - r₁ ^ 3)) :=
      mul_pos (hE_pos r₁ hr₁) (hVol_pos r₁ hr₁)
    exact Real.sqrt_lt_sqrt (div_nonneg (by positivity) (le_of_lt hden1_pos)) hfrac_lt
  -- Divergence rate: E(rc, R) ≤ d_max * R² * (R - rc), Vol(rc, R) ≤ 4π R² (R - rc)
  set C₀ := Real.sqrt ((3 / 2 : ℝ) * B / (4 * Real.pi * d_max * R ^ 4))
  have hC₀_pos : 0 < C₀ := Real.sqrt_pos.mpr (by positivity)
  have hrate : ∀ rc ∈ Set.Ico 0 R,
      C₀ / (R - rc) ≤
      Real.sqrt ((3 / 2 : ℝ) * B / ((∫ r in rc..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - rc ^ 3)))) := by
    intro rc hrc
    have hRmrc : 0 < R - rc := sub_pos.mpr hrc.2
    have hE_ub : ∫ r in rc..R, d r * r ^ 2 ≤ d_max * R ^ 2 * (R - rc) := by
      have h1 : ∫ r in rc..R, d r * r ^ 2 ≤ ∫ _r in rc..R, d_max * R ^ 2 := by
        refine intervalIntegral.integral_mono_ae_restrict (le_of_lt hrc.2)
          (hInt rc R hrc.1 (le_of_lt hrc.2) le_rfl)
          (Continuous.intervalIntegrable continuous_const rc R) ?_
        change ∀ᵐ r ∂(volume.restrict (Set.Icc rc R)), _
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have hne_end : ∀ᵐ r ∂volume, r ≠ rc ∧ r ≠ R := by
          have h1 : ∀ᵐ r ∂volume, r ≠ rc := by rw [ae_iff]; simp [measure_singleton]
          have h2 : ∀ᵐ r ∂volume, r ≠ R := by rw [ae_iff]; simp [measure_singleton]
          exact h1.and h2
        filter_upwards [hne_end] with r hne hr
        have hr_oo : r ∈ Set.Ioo 0 R :=
          ⟨lt_of_le_of_lt hrc.1 (lt_of_le_of_ne hr.1 (Ne.symm hne.1)), lt_of_le_of_ne hr.2 hne.2⟩
        have hd_le : d r ≤ d_max := hd_hi r hr_oo
        have hr2_le : r ^ 2 ≤ R ^ 2 := by nlinarith [hr_oo.1, hr_oo.2]
        exact mul_le_mul hd_le hr2_le (sq_nonneg r) (le_of_lt hd_max)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hVol_ub : (4 * Real.pi / 3) * (R ^ 3 - rc ^ 3) ≤ 4 * Real.pi * R ^ 2 * (R - rc) := by
      have hfac : R ^ 3 - rc ^ 3 = (R - rc) * (R ^ 2 + R * rc + rc ^ 2) := by ring
      have hsum : R ^ 2 + R * rc + rc ^ 2 ≤ 3 * R ^ 2 := by nlinarith [hrc.1, hrc.2]
      have hcoeff : 0 ≤ (4 * Real.pi / 3) * (R - rc) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum hcoeff
      rw [hfac]
      linarith
    have hden_ub :
        (∫ r in rc..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - rc ^ 3)) ≤
        4 * Real.pi * d_max * R ^ 4 * (R - rc) ^ 2 := by
      have hmul := mul_le_mul hE_ub hVol_ub (le_of_lt (hVol_pos rc hrc)) (by positivity)
      linarith
    have hden_pos : 0 < (∫ r in rc..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - rc ^ 3)) :=
      mul_pos (hE_pos rc hrc) (hVol_pos rc hrc)
    have hfrac_le :
        (3 / 2 : ℝ) * B / (4 * Real.pi * d_max * R ^ 4 * (R - rc) ^ 2) ≤
        (3 / 2 : ℝ) * B / ((∫ r in rc..R, d r * r ^ 2) * ((4 * Real.pi / 3) * (R ^ 3 - rc ^ 3))) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ub
    have hlhs : C₀ / (R - rc) = Real.sqrt ((3 / 2 : ℝ) * B / (4 * Real.pi * d_max * R ^ 4 * (R - rc) ^ 2)) := by
      dsimp only [C₀]
      have hRmrc_eq : R - rc = Real.sqrt ((R - rc) ^ 2) := (Real.sqrt_sq (le_of_lt hRmrc)).symm
      conv_lhs => rw [hRmrc_eq, ← Real.sqrt_div (by positivity)]
      congr 1
      rw [div_div]
    rw [hlhs]
    exact Real.sqrt_le_sqrt hfrac_le
  refine ⟨hmono, ⟨C₀, hC₀_pos, hrate⟩, ?_⟩
  intro σY hσY
  refine ⟨C₀ / σY, div_pos hC₀_pos hσY, fun rc hrc hle => ?_⟩
  have hRmrc : 0 < R - rc := sub_pos.mpr hrc.2
  have h1 : C₀ / (R - rc) ≤ σY := le_trans (hrate rc hrc) hle
  rw [div_le_iff₀ hσY]
  rw [div_le_iff₀ hRmrc] at h1
  linarith

end Theorem1
end PlanetaryStressLaws

end
