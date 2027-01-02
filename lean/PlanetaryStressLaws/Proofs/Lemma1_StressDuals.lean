-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Defs.Basic

/-!
# Lemma 1: Exact Von Mises and Tresca Dual Norms

Unconditional Lean 4 proof of Lemma 1 (Section 3.3) from Lean's three
standard axioms alone:
- Part (i): `σ_vM(τ) ≤ 2 τ_Tr(τ) ≤ (2/√3) σ_vM(τ)`, with explicit uniaxial
  tension/compression and pure-shear equality witnesses.
- Part (ii): Exact dual norms on `ℝ^{3×3}_{sym,0}`:
  - `sup_{σ_vM(τ) ≤ 1} (τ : D) = √(2/3) ‖D‖_F`,
  - `sup_{τ_Tr(τ) ≤ 1} (τ : D) = 2 ‖D‖_op = 2 max(d₁, -d₃)`
  via a self-contained proof of the `3 × 3` real symmetric von Neumann trace
  inequality.
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace Lemma1

open scoped Matrix BigOperators
open Matrix SymTraceless3

/-- Canonical equivalence matching `Matrix.IsHermitian.eigenvalues` with `eigenvalues₀`. -/
private noncomputable def e3 : Fin 3 ≃ Fin 3 :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))

private lemma eigenvalues_e3 (A : SymTraceless3) (i : Fin 3) :
    A.isHerm.eigenvalues (e3 i) = eig A i := by
  change A.isHerm.eigenvalues₀ (e3.symm (e3 i)) = A.isHerm.eigenvalues₀ i
  rw [Equiv.symm_apply_apply]

/-! ### Helper Spectral Properties of `SymTraceless3` -/

lemma eig_antitone (A : SymTraceless3) :
    eig A 0 ≥ eig A 1 ∧ eig A 1 ≥ eig A 2 := by
  have h := A.isHerm.eigenvalues₀_antitone
  exact ⟨h (by decide : (0 : Fin 3) ≤ 1), h (by decide : (1 : Fin 3) ≤ 2)⟩

lemma eig_sum_zero (A : SymTraceless3) :
    eig A 0 + eig A 1 + eig A 2 = 0 := by
  have htr := A.isHerm.trace_eq_sum_eigenvalues
  rw [A.trace_zero] at htr
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  have hsum : ∑ i : Fin 3, eig A i = ∑ i : Fin 3, A.isHerm.eigenvalues i := by
    rw [← Fintype.sum_equiv e3 (fun i => eig A i) (fun i => A.isHerm.eigenvalues i)]
    intro i; exact (eigenvalues_e3 A i).symm
  rw [← htr] at hsum
  simpa [Fin.sum_univ_three, add_assoc] using hsum

lemma frobInner_comm (A B : SymTraceless3) :
    frobInner A B = frobInner B A := by
  rw [frobInner, frobInner, Matrix.trace_mul_comm]

lemma frobNormSq_eq_sum_sq_eig (A : SymTraceless3) :
    frobNormSq A = eig A 0 ^ 2 + eig A 1 ^ 2 + eig A 2 ^ 2 := by
  unfold frobNormSq frobInner
  set d : Fin 3 → ℝ := A.isHerm.eigenvalues
  let U : Matrix (Fin 3) (Fin 3) ℝ := (A.isHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self A.isHerm.eigenvectorUnitary
  have hD : A.mat = U * Matrix.diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
      A.isHerm.spectral_theorem
  have hmul : A.mat * A.mat = U * Matrix.diagonal (fun i => d i ^ 2) * star U := by
    calc A.mat * A.mat
        = (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal d * star U) := by rw [hD]
      _ = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal d * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => d i ^ 2) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [sq]
  rw [hmul, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
  have hsum : ∑ i : Fin 3, d i ^ 2 = ∑ i : Fin 3, eig A i ^ 2 := by
    rw [← Fintype.sum_equiv e3 (fun i => eig A i ^ 2) (fun i => d i ^ 2)]
    intro i; simp only [d, eigenvalues_e3]
  rw [hsum, Fin.sum_univ_three]

lemma frobNormSq_nonneg (A : SymTraceless3) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq_eig]
  positivity

lemma frobNorm_nonneg (A : SymTraceless3) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq (A : SymTraceless3) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

lemma vonMises_nonneg (A : SymTraceless3) : 0 ≤ vonMises A :=
  mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg A)

lemma tresca_nonneg (A : SymTraceless3) : 0 ≤ tresca A := by
  unfold tresca
  have ⟨h01, h12⟩ := eig_antitone A
  linarith

lemma opNorm_nonneg (A : SymTraceless3) : 0 ≤ opNorm A := by
  unfold opNorm
  have ⟨h01, h12⟩ := eig_antitone A
  have hsum := eig_sum_zero A
  have h0 : 0 ≤ eig A 0 := by linarith
  exact le_max_of_le_left h0

/-! ### Part (i): Von Mises vs. Tresca Equivalence and Equality Witnesses -/

/-- **Lemma 1(i)**: `σ_vM(τ) ≤ 2 τ_Tr(τ) ≤ (2/√3) σ_vM(τ)` for every
`τ ∈ ℝ^{3×3}_{sym,0}`. -/
theorem lemma1_part_i (τ : SymTraceless3) :
    vonMises τ ≤ 2 * tresca τ ∧ 2 * tresca τ ≤ (2 / Real.sqrt 3) * vonMises τ := by
  have ⟨h01, h12⟩ := eig_antitone τ
  have hsum := eig_sum_zero τ
  have hFsq : frobNormSq τ = eig τ 0 ^ 2 + eig τ 1 ^ 2 + eig τ 2 ^ 2 :=
    frobNormSq_eq_sum_sq_eig τ
  set t := tresca τ
  set s := -eig τ 1 / 2
  have ht_nonneg : 0 ≤ t := tresca_nonneg τ
  have hlam0 : eig τ 0 = t + s := by unfold t s tresca; linarith
  have hlam2 : eig τ 2 = -t + s := by unfold t s tresca; linarith
  have hlam1 : eig τ 1 = -2 * s := by unfold s; ring
  have hs_le : 3 * s ≤ t := by linarith
  have hs_ge : -t ≤ 3 * s := by linarith
  have hs2 : 9 * s ^ 2 ≤ t ^ 2 := by nlinarith
  have hF_expr : frobNormSq τ = 2 * t ^ 2 + 6 * s ^ 2 := by
    rw [hFsq, hlam0, hlam1, hlam2]; ring
  have hF_lo : 2 * t ^ 2 ≤ frobNormSq τ := by nlinarith
  have hF_hi : frobNormSq τ ≤ (8 / 3 : ℝ) * t ^ 2 := by nlinarith
  have hvM_sq : vonMises τ ^ 2 = (3 / 2 : ℝ) * frobNormSq τ := by
    unfold vonMises
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), frobNorm_sq]
  have hvM_nonneg : 0 ≤ vonMises τ := vonMises_nonneg τ
  constructor
  · have hsq : vonMises τ ^ 2 ≤ (2 * t) ^ 2 := by nlinarith
    nlinarith
  · have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (2 * t) ^ 2 ≤ ((2 / Real.sqrt 3) * vonMises τ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith
    have hrhs_nonneg : 0 ≤ (2 / Real.sqrt 3) * vonMises τ := by positivity
    nlinarith

/-- Uniaxial tension/compression witness `diag(2, -1, -1)` attaining left
equality `σ_vM(τ) = 2 τ_Tr(τ)`. -/
def uniaxialWitness : SymTraceless3 :=
  ofDiag 2 (-1) (-1) (by norm_num)

/-- Pure-shear witness `diag(1, 0, -1)` attaining right equality
`2 τ_Tr(τ) = (2/√3) σ_vM(τ)`. -/
def pureShearWitness : SymTraceless3 :=
  ofDiag 1 0 (-1) (by norm_num)

lemma uniaxialWitness_frobNormSq : frobNormSq uniaxialWitness = 6 := by
  unfold frobNormSq frobInner uniaxialWitness ofDiag
  simp [Matrix.trace, Fin.sum_univ_three]
  norm_num

lemma pureShearWitness_frobNormSq : frobNormSq pureShearWitness = 2 := by
  unfold frobNormSq frobInner pureShearWitness ofDiag
  simp [Matrix.trace, Fin.sum_univ_three]
  norm_num

/-- Helper: every eigenvalue of `ofDiag a b c` belongs to `{a, b, c}`. -/
private lemma diag_eig_mem (a b c : ℝ) (hsum : a + b + c = 0) (i : Fin 3) :
    eig (ofDiag a b c hsum) i = a ∨
    eig (ofDiag a b c hsum) i = b ∨
    eig (ofDiag a b c hsum) i = c := by
  set A := ofDiag a b c hsum
  let k := e3 i
  have hv := A.isHerm.mulVec_eigenvectorBasis k
  have hv_ne : (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    A.isHerm.eigenvectorBasis.orthonormal.ne_zero k
  have hlam : A.isHerm.eigenvalues k = eig A i := eigenvalues_e3 A i
  rw [hlam] at hv
  have hex : ∃ j : Fin 3, (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) j ≠ 0 := by
    by_contra h
    push Not at h
    apply hv_ne
    ext j
    exact h j
  rcases hex with ⟨j, hj⟩
  have hrow := congr_fun hv j
  simp only [Pi.smul_apply, smul_eq_mul, A, ofDiag, Matrix.mulVec_diagonal] at hrow
  fin_cases j
  · left
    have hrow' : a * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 0 =
        eig A i * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 0 := hrow
    have h0 : (a - eig A i) * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
      linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hj)).symm
  · right; left
    have hrow' : b * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 1 =
        eig A i * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 1 := hrow
    have h0 : (b - eig A i) * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hj)).symm
  · right; right
    have hrow' : c * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 2 =
        eig A i * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 2 := hrow
    have h0 : (c - eig A i) * (A.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hj)).symm

private lemma uniaxial_eigs :
    eig uniaxialWitness 0 = 2 ∧ eig uniaxialWitness 2 = -1 := by
  have ⟨h01, h12⟩ := eig_antitone uniaxialWitness
  have htr1 : eig uniaxialWitness 0 + eig uniaxialWitness 1 + eig uniaxialWitness 2 = 0 :=
    eig_sum_zero uniaxialWitness
  have hm : ∀ i : Fin 3,
      eig uniaxialWitness i = 2 ∨ eig uniaxialWitness i = -1 ∨ eig uniaxialWitness i = -1 :=
    fun i => diag_eig_mem 2 (-1) (-1) (by norm_num) i
  rcases hm 0 with h0 | h0 | h0 <;>
  rcases hm 1 with h1 | h1 | h1 <;>
  rcases hm 2 with h2 | h2 | h2 <;>
  exact ⟨by linarith, by linarith⟩

private lemma pureShear_eigs :
    eig pureShearWitness 0 = 1 ∧ eig pureShearWitness 2 = -1 := by
  have ⟨h01, h12⟩ := eig_antitone pureShearWitness
  have htr1 : eig pureShearWitness 0 + eig pureShearWitness 1 + eig pureShearWitness 2 = 0 :=
    eig_sum_zero pureShearWitness
  have htr2 : eig pureShearWitness 0 ^ 2 + eig pureShearWitness 1 ^ 2 + eig pureShearWitness 2 ^ 2 = 2 := by
    rw [← frobNormSq_eq_sum_sq_eig, pureShearWitness_frobNormSq]
  have hm : ∀ i : Fin 3,
      eig pureShearWitness i = 1 ∨ eig pureShearWitness i = 0 ∨ eig pureShearWitness i = -1 :=
    fun i => diag_eig_mem 1 0 (-1) (by norm_num) i
  have h0_eq : eig pureShearWitness 0 = 1 := by
    rcases hm 0 with h0 | h0 | h0
    · exact h0
    · exfalso
      have h1' : eig pureShearWitness 1 = 0 := by linarith
      have h2' : eig pureShearWitness 2 = 0 := by linarith
      rw [h0, h1', h2'] at htr2; norm_num at htr2
    · exfalso; linarith
  have h2_eq : eig pureShearWitness 2 = -1 := by
    rcases hm 2 with h2 | h2 | h2
    · exfalso; linarith
    · exfalso; linarith
    · exact h2
  exact ⟨h0_eq, h2_eq⟩

/-- Left equality in Lemma 1(i) is attained by uniaxial tension/compression. -/
theorem lemma1_part_i_left_eq :
    vonMises uniaxialWitness = 2 * tresca uniaxialWitness ∧ vonMises uniaxialWitness ≠ 0 := by
  have heig := uniaxial_eigs
  have htr : tresca uniaxialWitness = 3 / 2 := by
    unfold tresca; rw [heig.1, heig.2]; norm_num
  have hvM : vonMises uniaxialWitness = 3 := by
    unfold vonMises frobNorm
    rw [uniaxialWitness_frobNormSq]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [show (3 / 2 : ℝ) * 6 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hvM, htr]; norm_num

/-- Right equality in Lemma 1(i) is attained by pure shear. -/
theorem lemma1_part_i_right_eq :
    2 * tresca pureShearWitness = (2 / Real.sqrt 3) * vonMises pureShearWitness ∧
    vonMises pureShearWitness ≠ 0 := by
  have heig := pureShear_eigs
  have htr : tresca pureShearWitness = 1 := by
    unfold tresca; rw [heig.1, heig.2]; norm_num
  have hvM : vonMises pureShearWitness = Real.sqrt 3 := by
    unfold vonMises frobNorm
    rw [pureShearWitness_frobNormSq]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [hvM, htr]
  exact ⟨by field_simp [h3], h3⟩

/-! ### Part (ii): Self-Contained `3 × 3` Von Neumann Trace Inequality and Exact Dual Norms -/

/-- Exact `3 × 3` doubly-stochastic rearrangement identity via Abel summation. -/
private lemma doubly_stochastic_3x3_rearrangement
    (a b : Fin 3 → ℝ) (ha01 : a 1 ≤ a 0) (ha12 : a 2 ≤ a 1)
    (hb01 : b 1 ≤ b 0) (hb12 : b 2 ≤ b 1)
    (P : Fin 3 → Fin 3 → ℝ)
    (hP_nn : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, P i 0 + P i 1 + P i 2 = 1)
    (hcol : ∀ j, P 0 j + P 1 j + P 2 j = 1) :
    ∑ i : Fin 3, ∑ j : Fin 3, a i * P i j * b j ≤
      a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
  have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
  have hp00 := hP_nn 0 0; have hp01 := hP_nn 0 1; have hp02 := hP_nn 0 2
  have hp10 := hP_nn 1 0; have hp11 := hP_nn 1 1; have hp12 := hP_nn 1 2
  have hp20 := hP_nn 2 0; have hp21 := hP_nn 2 1; have hp22 := hP_nn 2 2
  simp only [Fin.sum_univ_three]
  have hid :
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) -
      ((a 0 * P 0 0 * b 0 + a 0 * P 0 1 * b 1 + a 0 * P 0 2 * b 2) +
       (a 1 * P 1 0 * b 0 + a 1 * P 1 1 * b 1 + a 1 * P 1 2 * b 2) +
       (a 2 * P 2 0 * b 0 + a 2 * P 2 1 * b 1 + a 2 * P 2 2 * b 2)) =
      (a 0 - a 1) * (b 0 - b 1) * (1 - P 0 0) +
      (a 0 - a 1) * (b 1 - b 2) * P 0 2 +
      (a 1 - a 2) * (b 0 - b 1) * P 2 0 +
      (a 1 - a 2) * (b 1 - b 2) * (1 - P 2 2) := by
    have hP01 : P 0 1 = 1 - P 0 0 - P 0 2 := by linarith
    have hP10 : P 1 0 = 1 - P 0 0 - P 2 0 := by linarith
    have hP12 : P 1 2 = 1 - P 0 2 - P 2 2 := by linarith
    have hP21 : P 2 1 = 1 - P 2 0 - P 2 2 := by linarith
    have hP11 : P 1 1 = P 0 0 + P 0 2 + P 2 0 + P 2 2 - 1 := by linarith
    rw [hP01, hP10, hP12, hP21, hP11]
    ring
  have h1m00 : 0 ≤ 1 - P 0 0 := by linarith
  have h1m22 : 0 ≤ 1 - P 2 2 := by linarith
  have t1 : 0 ≤ (a 0 - a 1) * (b 0 - b 1) * (1 - P 0 0) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha01) (sub_nonneg.mpr hb01)) h1m00
  have t2 : 0 ≤ (a 0 - a 1) * (b 1 - b 2) * P 0 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha01) (sub_nonneg.mpr hb12)) hp02
  have t3 : 0 ≤ (a 1 - a 2) * (b 0 - b 1) * P 2 0 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha12) (sub_nonneg.mpr hb01)) hp20
  have t4 : 0 ≤ (a 1 - a 2) * (b 1 - b 2) * (1 - P 2 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha12) (sub_nonneg.mpr hb12)) h1m22
  linarith

/-- Self-contained **Von Neumann Trace Inequality** for real symmetric traceless
`3 × 3` matrices: `A : B ≤ ∑ᵢ λᵢ(A) λᵢ(B)`. -/
theorem vonNeumann_trace_le (A B : SymTraceless3) :
    frobInner A B ≤ eig A 0 * eig B 0 + eig A 1 * eig B 1 + eig A 2 * eig B 2 := by
  set dA : Fin 3 → ℝ := A.isHerm.eigenvalues
  set dB : Fin 3 → ℝ := B.isHerm.eigenvalues
  let U : Matrix (Fin 3) (Fin 3) ℝ := (A.isHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let V : Matrix (Fin 3) (Fin 3) ℝ := (B.isHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hA : A.mat = U * Matrix.diagonal dA * star U := by
    simpa [U, dA, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using A.isHerm.spectral_theorem
  have hB : B.mat = V * Matrix.diagonal dB * star V := by
    simpa [V, dB, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using B.isHerm.spectral_theorem
  let W : Matrix (Fin 3) (Fin 3) ℝ := star U * V
  have hW_ortho1 : W * star W = 1 := by
    have hV : V * star V = 1 := Unitary.coe_mul_star_self B.isHerm.eigenvectorUnitary
    have hU : star U * U = 1 := Unitary.coe_star_mul_self A.isHerm.eigenvectorUnitary
    calc W * star W
        = star U * (V * star V) * U := by
          simp only [W, star_mul, star_star, Matrix.mul_assoc]
      _ = star U * U := by rw [hV, Matrix.mul_one]
      _ = 1 := hU
  have hW_ortho2 : star W * W = 1 := by
    have hV : star V * V = 1 := Unitary.coe_star_mul_self B.isHerm.eigenvectorUnitary
    have hU : U * star U = 1 := Unitary.coe_mul_star_self A.isHerm.eigenvectorUnitary
    calc star W * W
        = star V * (U * star U) * V := by
          simp only [W, star_mul, star_star, Matrix.mul_assoc]
      _ = star V * V := by rw [hU, Matrix.mul_one]
      _ = 1 := hV
  have htr_eq : frobInner A B =
      ∑ i : Fin 3, ∑ j : Fin 3, eig A i * (W (e3 i) (e3 j)) ^ 2 * eig B j := by
    unfold frobInner
    rw [hA, hB]
    have hcyc :
        (U * Matrix.diagonal dA * star U * (V * Matrix.diagonal dB * star V)).trace =
        (Matrix.diagonal dA * W * Matrix.diagonal dB * star W).trace := by
      have hreassoc :
          U * Matrix.diagonal dA * star U * (V * Matrix.diagonal dB * star V) =
          U * (Matrix.diagonal dA * W * Matrix.diagonal dB * star V) := by
        simp only [W, Matrix.mul_assoc]
      rw [hreassoc, Matrix.trace_mul_comm]
      congr 1
      simp only [W, star_mul, star_star, Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Fintype.sum_equiv e3
      (fun i => ∑ j : Fin 3, eig A i * W (e3 i) (e3 j) ^ 2 * eig B j)
      (fun i => ∑ j : Fin 3, dA i * W i j * dB j * W i j)]
    intro i
    rw [← Fintype.sum_equiv e3
      (fun j => eig A i * W (e3 i) (e3 j) ^ 2 * eig B j)
      (fun j => dA (e3 i) * W (e3 i) j * dB j * W (e3 i) j)]
    intro j
    have heA : dA (e3 i) = eig A i := eigenvalues_e3 A i
    have heB : dB (e3 j) = eig B j := eigenvalues_e3 B j
    rw [heA, heB]; ring
  rw [htr_eq]
  have ⟨hA01, hA12⟩ := eig_antitone A
  have ⟨hB01, hB12⟩ := eig_antitone B
  refine doubly_stochastic_3x3_rearrangement (eig A) (eig B) hA01 hA12 hB01 hB12
    (fun i j => (W (e3 i) (e3 j)) ^ 2) (fun _ _ => sq_nonneg _) ?_ ?_
  · intro i
    have hrow := congr_fun (congr_fun hW_ortho1 (e3 i)) (e3 i)
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at hrow
    have hsum : ∑ j : Fin 3, (W (e3 i) (e3 j)) ^ 2 = 1 := by
      rw [← hrow]
      exact Fintype.sum_equiv e3
        (fun j => (W (e3 i) (e3 j)) ^ 2)
        (fun j => W (e3 i) j * W (e3 i) j)
        (fun j => by ring)
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  · intro j
    have hcol := congr_fun (congr_fun hW_ortho2 (e3 j)) (e3 j)
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at hcol
    have hsum : ∑ i : Fin 3, (W (e3 i) (e3 j)) ^ 2 = 1 := by
      rw [← hcol]
      exact Fintype.sum_equiv e3
        (fun i => (W (e3 i) (e3 j)) ^ 2)
        (fun i => W i (e3 j) * W i (e3 j))
        (fun i => by ring)
    simpa [Fin.sum_univ_three, add_assoc] using hsum

/-- Cauchy–Schwarz for the Frobenius inner product on `SymTraceless3`. -/
lemma frobInner_le_mul_frobNorm (A B : SymTraceless3) :
    frobInner A B ≤ frobNorm A * frobNorm B := by
  have hvn := vonNeumann_trace_le A B
  have hA := frobNormSq_eq_sum_sq_eig A
  have hB := frobNormSq_eq_sum_sq_eig B
  have hcs :
      (eig A 0 * eig B 0 + eig A 1 * eig B 1 + eig A 2 * eig B 2) ^ 2 ≤
      frobNormSq A * frobNormSq B := by
    rw [hA, hB]
    have hdiff :
        (eig A 0 ^ 2 + eig A 1 ^ 2 + eig A 2 ^ 2) * (eig B 0 ^ 2 + eig B 1 ^ 2 + eig B 2 ^ 2) -
        (eig A 0 * eig B 0 + eig A 1 * eig B 1 + eig A 2 * eig B 2) ^ 2 =
        (eig A 0 * eig B 1 - eig A 1 * eig B 0) ^ 2 +
        (eig A 0 * eig B 2 - eig A 2 * eig B 0) ^ 2 +
        (eig A 1 * eig B 2 - eig A 2 * eig B 1) ^ 2 := by ring
    nlinarith [sq_nonneg (eig A 0 * eig B 1 - eig A 1 * eig B 0),
               sq_nonneg (eig A 0 * eig B 2 - eig A 2 * eig B 0),
               sq_nonneg (eig A 1 * eig B 2 - eig A 2 * eig B 1)]
  have hprod : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hsq : (frobNorm A * frobNorm B) ^ 2 = frobNormSq A * frobNormSq B := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq]
  nlinarith

/-- **Lemma 1(ii) — Von Mises dual upper bound**: `τ : D ≤ √(2/3) ‖D‖_F`
whenever `σ_vM(τ) ≤ 1`. -/
theorem vonMises_dual_le (τ D : SymTraceless3) (hτ : vonMises τ ≤ 1) :
    frobInner τ D ≤ Real.sqrt (2 / 3 : ℝ) * frobNorm D := by
  have hcs := frobInner_le_mul_frobNorm τ D
  have hsqrt : Real.sqrt (3 / 2 : ℝ) * Real.sqrt (2 / 3 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have hFτ : frobNorm τ ≤ Real.sqrt (2 / 3 : ℝ) := by
    have hpos : (0 : ℝ) < Real.sqrt (3 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have h1 : Real.sqrt (3 / 2 : ℝ) * frobNorm τ ≤ 1 := hτ
    have h2 : Real.sqrt (3 / 2 : ℝ) * frobNorm τ ≤ Real.sqrt (3 / 2 : ℝ) * Real.sqrt (2 / 3 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left h2 hpos
  calc frobInner τ D
      ≤ frobNorm τ * frobNorm D := hcs
    _ ≤ Real.sqrt (2 / 3 : ℝ) * frobNorm D :=
        mul_le_mul_of_nonneg_right hFτ (frobNorm_nonneg D)

/-- **Lemma 1(ii) — Von Mises exact dual norm** (upper bound + exact attainment
and `sSup` equality). -/
theorem lemma1_part_ii_vonMises (D : SymTraceless3) :
    sSup {x : ℝ | ∃ τ : SymTraceless3, vonMises τ ≤ 1 ∧ x = frobInner τ D} =
      Real.sqrt (2 / 3 : ℝ) * frobNorm D := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · refine ⟨0, SymTraceless3.zero, ?_, ?_⟩
      · unfold vonMises frobNorm frobNormSq frobInner SymTraceless3.zero
        simp
      · unfold frobInner SymTraceless3.zero; simp
    · rintro x ⟨τ, hτ, rfl⟩
      exact vonMises_dual_le τ D hτ
  · by_cases hD : frobNorm D = 0
    · rw [hD, mul_zero]
      refine le_csSup ?_ ?_
      · refine ⟨Real.sqrt (2 / 3 : ℝ) * frobNorm D, ?_⟩
        rintro x ⟨τ, hτ, rfl⟩
        exact vonMises_dual_le τ D hτ
      · refine ⟨SymTraceless3.zero, ?_, ?_⟩
        · unfold vonMises frobNorm frobNormSq frobInner SymTraceless3.zero; simp
        · unfold frobInner SymTraceless3.zero; simp
    · have hDpos : 0 < frobNorm D := lt_of_le_of_ne (frobNorm_nonneg D) (Ne.symm hD)
      set c := Real.sqrt (2 / 3 : ℝ) / frobNorm D
      have hc_nn : 0 ≤ c := by positivity
      let τ := SymTraceless3.smul c D
      have hτ_inner : frobInner τ D = c * frobNormSq D := by
        unfold frobInner frobNormSq τ SymTraceless3.smul
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rfl
      have hτ_Fsq : frobNormSq τ = c ^ 2 * frobNormSq D := by
        unfold frobNormSq frobInner τ SymTraceless3.smul
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      have hτ_F : frobNorm τ = c * frobNorm D := by
        unfold frobNorm
        rw [hτ_Fsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn]
      have hτ_vM : vonMises τ ≤ 1 := by
        unfold vonMises
        rw [hτ_F]
        have hsqrt : Real.sqrt (3 / 2 : ℝ) * Real.sqrt (2 / 3 : ℝ) = 1 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
        have : Real.sqrt (3 / 2 : ℝ) * (c * frobNorm D) = 1 := by
          unfold c
          field_simp [hD]
          exact hsqrt
        linarith
      have hval : frobInner τ D = Real.sqrt (2 / 3 : ℝ) * frobNorm D := by
        rw [hτ_inner, ← frobNorm_sq D]
        unfold c
        field_simp [hD]
      refine le_csSup ?_ ⟨τ, hτ_vM, hval.symm⟩
      refine ⟨Real.sqrt (2 / 3 : ℝ) * frobNorm D, ?_⟩
      rintro x ⟨σ, hσ, rfl⟩
      exact vonMises_dual_le σ D hσ

/-- **Lemma 1(ii) — Tresca dual upper bound**: `τ : D ≤ 2 ‖D‖_op = 2 max(d₁, -d₃)`
whenever `τ_Tr(τ) ≤ 1`. -/
theorem tresca_dual_le (τ D : SymTraceless3) (hτ : tresca τ ≤ 1) :
    frobInner τ D ≤ 2 * opNorm D := by
  have hvn := vonNeumann_trace_le τ D
  have ⟨hτ01, hτ12⟩ := eig_antitone τ
  have hτsum := eig_sum_zero τ
  have ⟨hD01, hD12⟩ := eig_antitone D
  have hDsum := eig_sum_zero D
  set t := tresca τ
  set s := -eig τ 1 / 2
  have ht_nn : 0 ≤ t := tresca_nonneg τ
  have ht_le : t ≤ 1 := hτ
  have hlam0 : eig τ 0 = t + s := by unfold t s tresca; linarith
  have hlam2 : eig τ 2 = -t + s := by unfold t s tresca; linarith
  have hlam1 : eig τ 1 = -2 * s := by unfold s; ring
  have hs_le : 3 * s ≤ t := by linarith
  have hs_ge : -t ≤ 3 * s := by linarith
  have hsum_expr :
      eig τ 0 * eig D 0 + eig τ 1 * eig D 1 + eig τ 2 * eig D 2 =
      t * (eig D 0 - eig D 2) + s * (-3 * eig D 1) := by
    rw [hlam0, hlam1, hlam2]
    have : eig D 0 + eig D 2 = -eig D 1 := by linarith
    nlinarith
  have hD_diff_nn : 0 ≤ eig D 0 - eig D 2 := by linarith
  have hterm1 : t * (eig D 0 - eig D 2) ≤ eig D 0 - eig D 2 := by nlinarith
  have hterm2 : s * (-3 * eig D 1) ≤ |eig D 1| := by
    have habs : |3 * s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have : s * (-3 * eig D 1) = (3 * s) * (-eig D 1) := by ring
    rw [this]
    have h1 := le_abs_self ((3 * s) * (-eig D 1))
    rw [abs_mul, abs_neg] at h1
    have h2 : |3 * s| * |eig D 1| ≤ 1 * |eig D 1| :=
      mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    linarith
  have hmax : (eig D 0 - eig D 2) + |eig D 1| = 2 * opNorm D := by
    unfold opNorm
    by_cases h1 : 0 ≤ eig D 1
    · rw [abs_of_nonneg h1]
      have hge : eig D 0 ≤ -eig D 2 := by linarith
      rw [max_eq_right hge]; linarith
    · have h1' : eig D 1 < 0 := not_le.mp h1
      rw [abs_of_neg h1']
      have hge : -eig D 2 ≤ eig D 0 := by linarith
      rw [max_eq_left hge]; linarith
  linarith

/-- **Lemma 1(ii) — Tresca exact dual norm** (upper bound + exact attainment
witness sharing `D`'s eigenbasis, yielding `sSup` equality). -/
theorem lemma1_part_ii_tresca (D : SymTraceless3) :
    sSup {x : ℝ | ∃ τ : SymTraceless3, tresca τ ≤ 1 ∧ x = frobInner τ D} =
      2 * opNorm D := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · refine ⟨frobInner pureShearWitness D, pureShearWitness, ?_, rfl⟩
      have heig := pureShear_eigs
      unfold tresca; rw [heig.1, heig.2]; norm_num
    · rintro x ⟨τ, hτ, rfl⟩
      exact tresca_dual_le τ D hτ
  · let V : Matrix (Fin 3) (Fin 3) ℝ := (D.isHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    set dD : Fin 3 → ℝ := D.isHerm.eigenvalues
    have hV_mul : star V * V = 1 := Unitary.coe_star_mul_self D.isHerm.eigenvectorUnitary
    have hD : D.mat = V * Matrix.diagonal dD * star V := by
      simpa [V, dD, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using D.isHerm.spectral_theorem
    let a0 : ℝ := if 0 ≤ eig D 1 then 2 / 3 else 4 / 3
    let a1 : ℝ := if 0 ≤ eig D 1 then 2 / 3 else -2 / 3
    let a2 : ℝ := if 0 ≤ eig D 1 then -4 / 3 else -2 / 3
    have ha_sum : a0 + a1 + a2 = 0 := by
      dsimp only [a0, a1, a2]; split_ifs <;> norm_num
    have ha_anti : a1 ≤ a0 ∧ a2 ≤ a1 := by
      dsimp only [a0, a1, a2]; split_ifs <;> norm_num
    let μ : Fin 3 → ℝ := fun i => ![a0, a1, a2] (e3.symm i)
    let τmat : Matrix (Fin 3) (Fin 3) ℝ := V * Matrix.diagonal μ * star V
    have hτ_herm : τmat.IsHermitian := by
      simp only [Matrix.IsHermitian, τmat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, star_trivial, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    have hτ_tr : τmat.trace = 0 := by
      rw [Matrix.trace_mul_cycle, hV_mul, Matrix.one_mul, Matrix.trace_diagonal]
      have : ∑ i : Fin 3, μ i = ∑ j : Fin 3, ![a0, a1, a2] j :=
        Fintype.sum_equiv e3.symm _ _ (fun _ => rfl)
      rw [this, Fin.sum_univ_three]
      simpa [add_assoc] using ha_sum
    let τ : SymTraceless3 := ⟨τmat, hτ_herm, hτ_tr⟩
    have hτ_tresca : tresca τ ≤ 1 := by
      have hchar : ∀ i : Fin 3, (eig τ i - a0) * (eig τ i - a1) * (eig τ i - a2) = 0 := by
        intro i
        let k := e3 i
        have hv := τ.isHerm.mulVec_eigenvectorBasis k
        have hv_ne : (τ.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
          τ.isHerm.eigenvectorBasis.orthonormal.ne_zero k
        have hlam : τ.isHerm.eigenvalues k = eig τ i := eigenvalues_e3 τ i
        rw [hlam] at hv
        let v : Fin 3 → ℝ := fun j => (τ.isHerm.eigenvectorBasis k : EuclideanSpace ℝ (Fin 3)) j
        let w : Fin 3 → ℝ := (star V) *ᵥ v
        have hw_ne : w ≠ 0 := by
          intro hw
          apply hv_ne
          have hVw : V *ᵥ w = v := by
            have hVV : V * star V = 1 := Unitary.coe_mul_star_self D.isHerm.eigenvectorUnitary
            simp only [w, Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
          ext j
          have := congr_fun hVw j
          simp [hw] at this
          exact this.symm
        have hdw : Matrix.diagonal μ *ᵥ w = eig τ i • w := by
          have h1 : (star V) *ᵥ (τmat *ᵥ v) = eig τ i • w := by
            have hv' : τmat *ᵥ v = eig τ i • v := hv
            rw [hv', Matrix.mulVec_smul]
          have h2 : (star V) *ᵥ (τmat *ᵥ v) = Matrix.diagonal μ *ᵥ w := by
            simp only [τmat, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (star V) V, hV_mul, Matrix.one_mul]
          exact h2.symm.trans h1
        have hex : ∃ j : Fin 3, w j ≠ 0 := by
          by_contra h
          apply hw_ne
          ext j
          exact not_ne_iff.mp (fun hj => h ⟨j, hj⟩)
        rcases hex with ⟨j, hj⟩
        have hrow := congr_fun hdw j
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
        have hμ : eig τ i = μ j := by
          have : (μ j - eig τ i) * w j = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · linarith
          · exact absurd h2 hj
        rw [hμ]
        dsimp only [μ]
        generalize e3.symm j = q
        fin_cases q <;> simp [a0, a1, a2]
      have h0 := hchar 0
      have h2 := hchar 2
      have h0_le : eig τ 0 ≤ a0 := by
        rcases mul_eq_zero.mp h0 with h0' | h0c
        · rcases mul_eq_zero.mp h0' with h0a | h0b <;> linarith [ha_anti.1, ha_anti.2]
        · linarith [ha_anti.1, ha_anti.2]
      have h2_ge : a2 ≤ eig τ 2 := by
        rcases mul_eq_zero.mp h2 with h2' | h2c
        · rcases mul_eq_zero.mp h2' with h2a | h2b <;> linarith [ha_anti.1, ha_anti.2]
        · linarith [ha_anti.1, ha_anti.2]
      unfold tresca
      have hdiff : a0 - a2 = 2 := by dsimp only [a0, a2]; split_ifs <;> norm_num
      linarith
    have hτ_inner : frobInner τ D = 2 * opNorm D := by
      unfold frobInner τ
      rw [hD]
      have hmul : τmat * (V * Matrix.diagonal dD * star V) =
          V * Matrix.diagonal (fun i => μ i * dD i) * star V := by
        calc τmat * (V * Matrix.diagonal dD * star V)
            = V * Matrix.diagonal μ * (star V * V) * Matrix.diagonal dD * star V := by
              simp only [τmat, Matrix.mul_assoc]
          _ = V * (Matrix.diagonal μ * Matrix.diagonal dD) * star V := by
              rw [hV_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun i => μ i * dD i) * star V := by
              rw [Matrix.diagonal_mul_diagonal]
      rw [hmul, Matrix.trace_mul_cycle, hV_mul, Matrix.one_mul, Matrix.trace_diagonal]
      have hsum : ∑ i : Fin 3, μ i * dD i =
          a0 * eig D 0 + a1 * eig D 1 + a2 * eig D 2 := by
        rw [← Fintype.sum_equiv e3
          (fun j => μ (e3 j) * dD (e3 j))
          (fun i => μ i * dD i) (fun _ => rfl)]
        rw [Fin.sum_univ_three]
        have he0 : dD (e3 0) = eig D 0 := eigenvalues_e3 D 0
        have he1 : dD (e3 1) = eig D 1 := eigenvalues_e3 D 1
        have he2 : dD (e3 2) = eig D 2 := eigenvalues_e3 D 2
        simp [μ, he0, he1, he2]
      rw [hsum]
      have hDsum := eig_sum_zero D
      unfold opNorm
      dsimp only [a0, a1, a2]
      split_ifs with h1
      · have hge : eig D 0 ≤ -eig D 2 := by linarith
        rw [max_eq_right hge]; linarith
      · have h1' : eig D 1 < 0 := not_le.mp h1
        have hge : -eig D 2 ≤ eig D 0 := by linarith
        rw [max_eq_left hge]; linarith
    refine le_csSup ?_ ⟨τ, hτ_tresca, hτ_inner.symm⟩
    refine ⟨2 * opNorm D, ?_⟩
    rintro x ⟨σ, hσ, rfl⟩
    exact tresca_dual_le σ D hσ

end Lemma1
end PlanetaryStressLaws

end
