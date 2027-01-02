-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Planetary Stress Laws

Defines the concrete mathematical objects and typed classical background
structures for:
- `SymTraceless3`: real symmetric traceless `3 × 3` matrices with Frobenius
  inner product, von Mises equivalent stress, Tresca maximum shear stress,
  and operator norm;
- `RefPlanet`: layered spherical reference planet `(R, G, ρ₀, M₀, g₀)` with
  concrete compiled witness `uniformRefPlanet`;
- Poloidal strain-rate energy density `dEll` and shell energy `shellEnergy`;
- Geodesy multipole-to-coefficient conversions;
- Explicit typed background structures for classical continuum / potential
  theory inputs (zero custom `axiom`s).
-/

@[expose] public section

namespace PlanetaryStressLaws

open scoped Matrix BigOperators
open Matrix

/-! ### 1. Symmetric Traceless `3 × 3` Stress Tensors (Section 3.3) -/

/-- The space `ℝ^{3×3}_{sym,0}` of real symmetric traceless `3 × 3` matrices. -/
structure SymTraceless3 where
  mat : Matrix (Fin 3) (Fin 3) ℝ
  isHerm : mat.IsHermitian
  trace_zero : mat.trace = 0

namespace SymTraceless3

/-- Frobenius inner product `A : B = tr(A B)` on symmetric `3 × 3` matrices. -/
def frobInner (A B : SymTraceless3) : ℝ :=
  (A.mat * B.mat).trace

/-- Squared Frobenius norm `‖A‖_F² = A : A = tr(A²)`. -/
def frobNormSq (A : SymTraceless3) : ℝ :=
  frobInner A A

/-- Frobenius norm `‖A‖_F = √(A : A)`. -/
noncomputable def frobNorm (A : SymTraceless3) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Von Mises equivalent stress `σ_vM(τ) = √(3/2) ‖τ‖_F`. -/
noncomputable def vonMises (A : SymTraceless3) : ℝ :=
  Real.sqrt (3 / 2 : ℝ) * frobNorm A

/-- Decreasingly ordered eigenvalues `λ₀ ≥ λ₁ ≥ λ₂` of `A.mat`. -/
noncomputable def eig (A : SymTraceless3) : Fin 3 → ℝ :=
  A.isHerm.eigenvalues₀

/-- Tresca maximum shear stress `τ_Tr(τ) = (λ₀ - λ₂) / 2`. -/
noncomputable def tresca (A : SymTraceless3) : ℝ :=
  (eig A 0 - eig A 2) / 2

/-- Operator norm of a symmetric traceless `3 × 3` matrix: `max(λ₀, -λ₂)`. -/
noncomputable def opNorm (A : SymTraceless3) : ℝ :=
  max (eig A 0) (-eig A 2)

/-- Zero traceless symmetric matrix. -/
def zero : SymTraceless3 where
  mat := 0
  isHerm := by simp [Matrix.IsHermitian]
  trace_zero := by simp

/-- Construct a diagonal symmetric traceless `3 × 3` matrix from `(a, b, c)`
with `a + b + c = 0`. -/
def ofDiag (a b c : ℝ) (h : a + b + c = 0) : SymTraceless3 where
  mat := Matrix.diagonal ![a, b, c]
  isHerm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  trace_zero := by
    simp [Matrix.trace, Fin.sum_univ_three, h]

/-- Scaling of a symmetric traceless matrix. -/
def smul (c : ℝ) (A : SymTraceless3) : SymTraceless3 where
  mat := c • A.mat
  isHerm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, A.isHerm.eq]
  trace_zero := by
    simp [Matrix.trace_smul, A.trace_zero]

end SymTraceless3

/-! ### 2. Spherical-Harmonic Degree Factor and Geodesy Conversions (Section 3.2) -/

/-- Spherical Laplacian eigenvalue `L_ℓ = ℓ (ℓ + 1)`. -/
def L_ell (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + 1)

/-- Convert unit-normalized multipole `Q_{ℓm}` to `4π`-normalized geodesy
coefficient `C̄_{ℓm} = √(4π) / ((2ℓ+1) M) * (Q_{ℓm} / R^ℓ)` (Eq. `eq:Q_C_conv`). -/
noncomputable def Q_to_Cbar (ℓ : ℕ) (M R Q : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi) / ((2 * (ℓ : ℝ) + 1) * M)) * (Q / R ^ ℓ)

/-- Convert `C̄_{ℓm}` back to `Q_{ℓm} / R^ℓ = ((2ℓ+1)/√(4π)) M C̄_{ℓm}`. -/
noncomputable def Cbar_to_Q_over_Rpow (ℓ : ℕ) (M Cbar : ℝ) : ℝ :=
  ((2 * (ℓ : ℝ) + 1) / Real.sqrt (4 * Real.pi)) * M * Cbar

/-- Zonal oblateness conversion `J₂ = -√5 C̄_{20}` (Eq. `eq:Q_C_conv`). -/
noncomputable def J2_of_C20 (C20 : ℝ) : ℝ :=
  -Real.sqrt 5 * C20

/-- Angular three-square strain-rate energy density `d_ℓ[u](r)` (Eq. `eq:L0_3sq`). -/
noncomputable def dEll (ℓ : ℕ) (u u' v v' r : ℝ) : ℝ :=
  (3 / 2 : ℝ) * u' ^ 2 +
  (L_ell ℓ * (L_ell ℓ - 2) / (2 * r ^ 2)) * v ^ 2 +
  (L_ell ℓ / 2) * (u / r + v' - v / r) ^ 2

/-- Shell strain-rate energy `E_ℓ[u](r₁, r₂) = ∫_{r₁}^{r₂} d_ℓ[u](r) r² dr`. -/
noncomputable def shellEnergy (ℓ : ℕ) (u u' v v' : ℝ → ℝ) (r₁ r₂ : ℝ) : ℝ :=
  ∫ r in r₁..r₂, dEll ℓ (u r) (u' r) (v r) (v' r) r * r ^ 2

/-- Exact polynomial factor `P(ℓ, p)` in `eq:T2_Ep` (Theorem 2(c)). -/
def P_poly (ℓ : ℕ) (p : ℝ) : ℝ :=
  3 * L_ell ℓ * p ^ 2 + (L_ell ℓ - 2) * (p + 2) ^ 2 + (L_ell ℓ + p ^ 2 + p - 2) ^ 2

/-- Observed Clairaut forcing `b_{ℓm} = -g₀(R)/(1 + k_ℓ^{fl}) * (ΔQ_{ℓm}/R^ℓ)`. -/
noncomputable def clairautForcing (gR kfl R ΔQ : ℝ) (ℓ : ℕ) : ℝ :=
  -(gR / (1 + kfl)) * (ΔQ / R ^ ℓ)

/-! ### 3. Reference Planetary Stratification (Section 3.1) -/

/-- A layered spherical reference planet satisfying standing hypothesis `H_ref`
(Section 3.1), with strictly positive density `ρ₀` and radial gravity `g₀`. -/
structure RefPlanet where
  R : ℝ
  G : ℝ
  hR : 0 < R
  hG : 0 < G
  ρ₀ : ℝ → ℝ
  g₀ : ℝ → ℝ
  g₀' : ℝ → ℝ
  ρ_min : ℝ
  hρ_min : 0 < ρ_min
  hρ_lb : ∀ r ∈ Set.Icc 0 R, ρ_min ≤ ρ₀ r
  hg₀_pos : ∀ r ∈ Set.Ioc 0 R, 0 < g₀ r
  /-- Gauss's law `g₀'(r) + (2/r) g₀(r) = 4π G ρ₀(r)` on smooth layers. -/
  gauss_law : ∀ r ∈ Set.Ioc 0 R, g₀' r + (2 / r) * g₀ r = 4 * Real.pi * G * ρ₀ r

/-- Concrete compiled witness: uniform reference planet with `ρ₀ ≡ ρ̄ > 0`,
`g₀(r) = (4π G / 3) ρ̄ r`, `g_s = g₀(R)`. -/
noncomputable def uniformRefPlanet (R G ρbar : ℝ) (hR : 0 < R) (hG : 0 < G) (hρ : 0 < ρbar) :
    RefPlanet where
  R := R
  G := G
  hR := hR
  hG := hG
  ρ₀ := fun _ => ρbar
  g₀ := fun r => (4 * Real.pi * G / 3) * ρbar * r
  g₀' := fun _ => (4 * Real.pi * G / 3) * ρbar
  ρ_min := ρbar
  hρ_min := hρ
  hρ_lb := fun _ _ => le_rfl
  hg₀_pos := fun r hr => by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity [hr.1]
  gauss_law := fun r hr => by
    have hr0 : r ≠ 0 := ne_of_gt hr.1
    field_simp [hr0]
    ring

/-! ### 4. Gravitational Self-Energy Formula (Theorem 4) -/

/-- Exact sharp unconditional `MoI` lower bound `|W₀|^{min}(MoI)` (Eq. `eq:T4_moi`). -/
noncomputable def W0_min (G M R MoI : ℝ) : ℝ :=
  if MoI ≤ 2 / 5 then
    (3 / 5 : ℝ) * Real.sqrt (2 / (5 * MoI)) * (G * M ^ 2 / R)
  else
    (G * M ^ 2 / R) * (1 / 2 + (5 / 8 : ℝ) * (1 - (3 / 2 : ℝ) * MoI) ^ 2)

/-- Two-zone core-mantle sharpened `|W₀|` lower bound (Eq. `eq:T4_twozone`). -/
noncomputable def W0_twozone (G M R fm MoI : ℝ) : ℝ :=
  let η := Real.sqrt (((5 / 2 : ℝ) * MoI - fm) / (1 - fm))
  (G * M ^ 2 / R) *
    ((3 / 5 : ℝ) * fm ^ 2 +
     fm * (1 - fm) * (3 / 2 - (3 / 10 : ℝ) * η ^ 2) +
     (3 / 5 : ℝ) * (1 - fm) ^ 2 / η)

end PlanetaryStressLaws

namespace PlanetaryStressLaws
namespace Paper

open scoped BigOperators Matrix
open MeasureTheory SymTraceless3

/-! ### Lemma 1: Exact Von Mises and Tresca Dual Norms (Section 3.3) -/

/-- **Lemma 1(i)** (Section 3.3): For every real symmetric traceless `3 × 3` matrix
`τ`, `σ_vM(τ) ≤ 2 τ_Tr(τ) ≤ (2 / √3) σ_vM(τ)`, with explicit nonzero uniaxial and
pure-shear witnesses attaining the left and right equalities respectively. -/
theorem lemma_1_i :
    (∀ τ : SymTraceless3,
      vonMises τ ≤ 2 * tresca τ ∧ 2 * tresca τ ≤ (2 / Real.sqrt 3) * vonMises τ) ∧
    (∃ τ : SymTraceless3, vonMises τ = 2 * tresca τ ∧ vonMises τ ≠ 0) ∧
    (∃ τ : SymTraceless3, 2 * tresca τ = (2 / Real.sqrt 3) * vonMises τ ∧ vonMises τ ≠ 0) := by
  sorry

/-- **Lemma 1(ii)** (Section 3.3): For every real symmetric traceless `3 × 3` matrix
`D`, the dual norms of von Mises and Tresca stress with respect to the Frobenius
inner product are `√(2/3) ‖D‖_F` and `2 ‖D‖_op` respectively. -/
theorem lemma_1_ii (D : SymTraceless3) :
    sSup {x : ℝ | ∃ τ : SymTraceless3, vonMises τ ≤ 1 ∧ x = frobInner τ D} =
      Real.sqrt (2 / 3 : ℝ) * frobNorm D ∧
    sSup {x : ℝ | ∃ τ : SymTraceless3, tresca τ ≤ 1 ∧ x = frobInner τ D} =
      2 * opNorm D := by
  sorry

/-! ### Master Lemma 0: 3D Clairaut–Cauchy Poloidal Duality (Section 4) -/

/-- **Master Lemma 0(a)** (Section 4, jump cancellation): Whenever `g ≠ 0` and the
jumps `[g'] = 4π G Δρ` and `[y'] = (4π G Δρ / g) y` hold across an internal density
discontinuity, the derivative jump of `u = y / g` vanishes identically (`[u'] = 0`). -/
theorem master_lemma_0_a_jump_cancellation
    {G Δρ y g g'_m g'_p y'_m y'_p : ℝ} (hg : g ≠ 0)
    (hg_jump : g'_p - g'_m = 4 * Real.pi * G * Δρ)
    (hy_jump : y'_p - y'_m = (4 * Real.pi * G * Δρ / g) * y) :
    (y'_p * g - y * g'_p) / g ^ 2 - (y'_m * g - y * g'_m) / g ^ 2 = 0 := by
  sorry

/-- **Master Lemma 0(a)** (Section 4, Sturm–Liouville ODE): For `r ≠ 0` and `g ≠ 0`,
given Gauss's law `g'' + (2/r) g' - (2/r²) g = 4π G ρ'` and the Clairaut equation
for `y = g u`, the transformed variable `u` satisfies the globally jump-free ODE
`r² g² u'' + 2 r g² u' + 2 r² g g' u' = (L_ℓ - 2) g² u`. -/
theorem master_lemma_0_a_sturm_liouville
    {ℓ : ℕ} {r G ρ' g g' g'' u u' u'' : ℝ} (hr : r ≠ 0) (hg : g ≠ 0)
    (hgauss : g'' + (2 / r) * g' - (2 / r ^ 2) * g = 4 * Real.pi * G * ρ')
    (hclairaut :
      (g'' * u + 2 * g' * u' + g * u'') +
      (2 / r) * (g' * u + g * u') -
      (L_ell ℓ / r ^ 2) * (g * u) -
      (4 * Real.pi * G * ρ' / g) * (g * u) = 0) :
    r ^ 2 * g ^ 2 * u'' + 2 * r * g ^ 2 * u' + 2 * r ^ 2 * g * g' * u' =
      (L_ell ℓ - 2) * g ^ 2 * u := by
  sorry

/-- **Master Lemma 0(a)** (Section 4, Robin form positivity): For `ℓ ≥ 2`, `R > 0`,
strictly positive gravity `g > 0` on `(0, R]`, and any continuous nonzero profile
`u` on `[0, R]` (including `u(R) = 0`) with integrable bulk density, the transformed
ground-state Robin quadratic form is strictly positive. -/
theorem master_lemma_0_a_robin_pos
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 0 < R) {g u u' : ℝ → ℝ}
    (hg_pos : ∀ r ∈ Set.Ioc 0 R, 0 < g r)
    (hu_cont : ContinuousOn u (Set.Icc 0 R))
    (hu_ne : ∃ r₀ ∈ Set.Icc 0 R, u r₀ ≠ 0)
    (hint : IntervalIntegrable (fun r => g r ^ 2 * (r ^ 2 * u' r ^ 2 + (L_ell ℓ - 2) * u r ^ 2)) volume 0 R) :
    0 < (∫ r in (0 : ℝ)..R, g r ^ 2 * (r ^ 2 * u' r ^ 2 + (L_ell ℓ - 2) * u r ^ 2)) +
      R * ((ℓ : ℝ) - 1) * g R ^ 2 * u R ^ 2 := by
  sorry

/-- **Master Lemma 0(a)** (Section 4, positivity of `u_ℓ'(r)`): For `ℓ ≥ 2`, `r > 0`,
strictly positive gravity `g > 0` on `(0, r]`, continuous `u` on `[0, r]` with
`u(r) > 0`, integrable bulk density, and the integrated Sturm–Liouville energy
identity on `[0, r]`, we have `u'(r) > 0`. -/
theorem master_lemma_0_a_u_deriv_pos
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {g u u' : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hg_pos : ∀ s ∈ Set.Ioc 0 r, 0 < g s)
    (hu_cont : ContinuousOn u (Set.Icc 0 r))
    (hu : 0 < u r)
    (hint : IntervalIntegrable (fun s => g s ^ 2 * (s ^ 2 * u' s ^ 2 + (L_ell ℓ - 2) * u s ^ 2)) volume 0 r)
    (henergy : r ^ 2 * g r ^ 2 * u r * u' r =
      ∫ s in (0 : ℝ)..r, g s ^ 2 * (s ^ 2 * u' s ^ 2 + (L_ell ℓ - 2) * u s ^ 2)) :
    0 < u' r := by
  sorry

/-- **Master Lemma 0(a)** (Section 4, Riccati barrier & fluid Love number positivity
for layered piecewise-`C¹` profiles): For `ℓ ≥ 2`, `R > 0`, any continuous `f` on
`[0, R]` with `f(0) = ℓ - 1`, `f(R) > 0`, whose left-hand derivative on `[0, r]`
satisfies the Riccati ODE `f'_-(r) = (L_ℓ - 2 + (3 - 2 A(r)) f(r) - f(r)²) / r`
for every `r ∈ (0, R]` with left-limit `A(r) > 0`, we have `ℓ - 1 < D_ℓ < 2ℓ + 1`,
`k_ℓ^{fl} > 0`, and `D_ℓ = (2ℓ + 1) / (1 + k_ℓ^{fl})`. -/
theorem master_lemma_0_a_love_number_pos
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 0 < R) {f A : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 R))
    (hf0 : f 0 = (ℓ : ℝ) - 1)
    (hfR_pos : 0 < f R)
    (hA_pos : ∀ r ∈ Set.Ioc 0 R, 0 < A r)
    (hode : ∀ r ∈ Set.Ioc 0 R,
      HasDerivWithinAt f
        ((L_ell ℓ - 2 + (3 - 2 * A r) * f r - f r ^ 2) / r) (Set.Icc 0 r) r) :
    let D := ((ℓ : ℝ) - 1) + f R
    let kfl := (2 * (ℓ : ℝ) + 1) / D - 1
    ((ℓ : ℝ) - 1 < D ∧ D < 2 * (ℓ : ℝ) + 1) ∧
    0 < kfl ∧
    D = (2 * (ℓ : ℝ) + 1) / (1 + kfl) := by
  sorry

/-- **Master Lemma 0(a)** (Section 4, rigid-translation `ℓ = 1` zero mode): At
`ℓ = 1`, `L_1 - 2 = 0`, `D_1 = 0`, and the rigid-translation profile `u = 1, v = 1`
has identically zero strain-rate density `d_1 = 0`. -/
theorem master_lemma_0_a_ell_one_zero :
    L_ell 1 - 2 = 0 ∧
    ((1 : ℝ) - 1) + (0 : ℝ) = 0 ∧
    dEll 1 1 0 1 0 1 = 0 := by
  sorry

/-- **Master Lemma 0(b)** (Section 4, three-square strain-rate density lower bound):
For every `ℓ ≥ 2`, `r > 0`, and real values `u, u', v, v'`, `d_ℓ[u](r) ≥ (3/2) u'²`. -/
theorem master_lemma_0_b_three_square_lb
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u u' v v' r : ℝ) (hr : 0 < r) :
    (3 / 2 : ℝ) * u' ^ 2 ≤ dEll ℓ u u' v v' r := by
  sorry

/-- **Master Lemma 0(b)** (Section 4, uniform-reference shell energy): For `ℓ ≥ 2`,
`R > 0`, and `0 ≤ η ≤ 1`, the uniform-reference Clairaut profile `u_ℓ(r) = (r/R)^{ℓ-1}`,
`v_ℓ(r) = (1/ℓ) (r/R)^{ℓ-1}` has exact shell strain-rate energy
`E_ℓ(η R, R) = R ((ℓ - 1)(2ℓ + 1) / ℓ) (1 - η^{2ℓ-1})`. -/
theorem master_lemma_0_b_uniform_energy
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R η : ℝ} (hR : 0 < R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let u := fun r => (r / R) ^ (ℓ - 1)
    let u' := fun r => ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R
    let v := fun r => (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1)
    let v' := fun r => (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R
    shellEnergy ℓ u u' v v' (η * R) R =
      R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (1 - η ^ (2 * ℓ - 1)) := by
  sorry

/-- **Master Lemma 0(c)** (Section 4, linearized outer boundary reduction): For
`ℓ ≥ 2`, `R > 0`, `G > 0`, `g₀(R) > 0`, Gauss's law at `R`, the definition of
`D_ℓ = (2ℓ + 1) / (1 + k_ℓ^{fl})`, and `1 + k_ℓ^{fl} ≠ 0`, the sum of the internal
and external potential boundary pairings reduces to `-g₀(R)/(1 + k_ℓ^{fl}) * ((Q - Q_hyd)/R^ℓ)`. -/
theorem master_lemma_0_c_linearized_identity
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {R G ρR gR gR' yR' kfl Q ΦextR : ℝ}
    (hR : 0 < R) (hG : 0 < G) (hgR : 0 < gR)
    (hgauss : gR' + (2 / R) * gR = 4 * Real.pi * G * ρR)
    (hD_def : R * yR' / gR + ((ℓ : ℝ) + 1) - 4 * Real.pi * G * ρR * R / gR =
      (2 * (ℓ : ℝ) + 1) / (1 + kfl))
    (h1pk : 1 + kfl ≠ 0) :
    let δΦR := (4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ (ℓ + 1))
    let Qhyd := ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi * G)) * R ^ (ℓ + 1) * kfl * ΦextR
    let bdry_δΦ := R ^ 2 * (ρR * δΦR - (1 / (4 * Real.pi * G)) * (yR' * δΦR + ((ℓ : ℝ) + 1) / R * gR * δΦR))
    let bdry_Φext := R ^ 2 * (ρR * ΦextR - (1 / (4 * Real.pi * G)) * (yR' * ΦextR - ((ℓ : ℝ) / R) * gR * ΦextR))
    bdry_δΦ + bdry_Φext = -(gR / (1 + kfl)) * ((Q - Qhyd) / R ^ ℓ) := by
  sorry

/-- **Master Lemma 0(d)** (Section 4, rigid-rotation 3-axis torque balance): For
`Ω₀ ≠ 0` and `t ≥ 0`, the three rigid-rotation torque equations force
`I_{∥z} = 0`, `I_{⊥z} = 0`, and (when `t > 0`) `C̄_{22} sin(2φ_S) - S̄_{22} cos(2φ_S) = 0`. -/
theorem master_lemma_0_d_nonlinear_and_torque
    {Ω₀ t I_par_z I_perp_z C22 S22 φ_S : ℝ}
    (hΩ : Ω₀ ≠ 0) (ht : 0 ≤ t)
    (htorque_par : (Ω₀ ^ 2 + 3 * t) * I_par_z = 0)
    (htorque_perp : -(Ω₀ ^ 2) * I_perp_z = 0)
    (htorque_ax : t * (C22 * Real.sin (2 * φ_S) - S22 * Real.cos (2 * φ_S)) = 0) :
    I_par_z = 0 ∧ I_perp_z = 0 ∧
    (0 < t → C22 * Real.sin (2 * φ_S) - S22 * Real.cos (2 * φ_S) = 0) := by
  sorry

/-! ### Theorem 1: All-Degree Stress Laws, Sharpness, and Shell-Thickness No-Go (Section 5) -/

/-- **Theorem 1(a)** (Section 5): In any real inner-product space `H`, for any
finite family `W : Fin n → H` and `τ : H`, (1) `(cᵀ b)² ≤ (cᵀ G c) ‖τ‖²` for every
`c : Fin n → ℝ`; (2) if `W` is linearly independent then `cᵀ G c > 0` for all `c ≠ 0`;
(3) if `G c = b` then `bᵀ c ≤ ‖τ‖²`. -/
theorem theorem_1_a
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Fin n → H) (τ : H) :
    (∀ c : Fin n → ℝ,
      (∑ i, c i * @inner ℝ H _ τ (W i)) ^ 2 ≤
        (∑ i, ∑ j, c i * @inner ℝ H _ (W i) (W j) * c j) * ‖τ‖ ^ 2) ∧
    (LinearIndependent ℝ W → ∀ c : Fin n → ℝ, c ≠ 0 →
      0 < ∑ i, ∑ j, c i * @inner ℝ H _ (W i) (W j) * c j) ∧
    (∀ c : Fin n → ℝ,
      (∀ i, ∑ j, @inner ℝ H _ (W i) (W j) * c j = @inner ℝ H _ τ (W i)) →
      ∑ i, @inner ℝ H _ τ (W i) * c i ≤ ‖τ‖ ^ 2) := by
  sorry

/-- **Theorem 1(b)** (Section 5, diagonalized spherical shell): For any orthogonal
family `W : Fin n → H` with positive energies `E i = ‖W i‖² > 0` and any `τ : H`,
`∑ i, ⟨τ, W i⟩² / E i ≤ ‖τ‖²`. -/
theorem theorem_1_b_shell
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Fin n → H) (τ : H) (E : Fin n → ℝ)
    (hE_pos : ∀ i, 0 < E i)
    (horth : ∀ i j, @inner ℝ H _ (W i) (W j) = if i = j then E i else 0) :
    ∑ i : Fin n, (@inner ℝ H _ τ (W i)) ^ 2 / E i ≤ ‖τ‖ ^ 2 := by
  sorry

/-- **Theorem 1(b)** (Section 5, closed-form uniform-shell geodesy law): For
`R > 0`, `0 ≤ η < 1`, `ρ̄ > 0`, and any finite set `S` of degrees `ℓ ≥ 2`, the
diagonalized shell bound implies the closed-form RMS Frobenius and von Mises
stress laws in terms of the non-hydrostatic degree power `ΔC_ℓ²`. -/
theorem theorem_1_b_uniform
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
  sorry

/-- **Theorem 1(b)** (Section 5, uniform-sphere quadrupole recovery): Specializing
the uniform law to `ℓ = 2, m = 0, η = 0` with `ρ̄, g_s, R, σ_{vM,rms} ≥ 0` and
`σ_{vM,rms} ≤ 2 τ_{Tr,sup}` yields `σ_{vM,rms} ≥ (2/5) ρ̄ g_s R |ΔJ₂|` and
`τ_{Tr,sup} ≥ (1/5) ρ̄ g_s R |ΔJ₂|`. -/
theorem theorem_1_b_quadrupole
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
  sorry

/-- **Theorem 1(c)** (Section 5, Wronskian boundary value): For `R > 0`, if
`R u₁'(R) + (ℓ - 1) = D` and `R u₂'(R) = -(ℓ - 1)`, then the Sturm–Liouville
Wronskian at `R` equals `R g₀(R)² D`. -/
theorem theorem_1_c_wronskian
    {ℓ : ℕ} {R gR u₁'R u₂'R D : ℝ} (hR : 0 < R)
    (h1 : R * u₁'R + ((ℓ : ℝ) - 1) = D)
    (h2 : R * u₂'R = -((ℓ : ℝ) - 1)) :
    R ^ 2 * gR ^ 2 * (u₁'R * 1 - 1 * u₂'R) = R * gR ^ 2 * D := by
  sorry

/-- **Theorem 1(c)** (Section 5, monotone non-attainment at bounded density): For
`ℓ ≥ 2`, `G > 0`, `R > 0`, `0 < f(R) < ℓ + 2`, and radially non-increasing `ρ₀` on
`[0, R]` with `ρ₀(R) > 0` and integrable `ρ₀(s) s²`, we have `A(R⁻) ≤ 3` and
strictly nonzero surface shear factor `L_ℓ - 2 - (A(R⁻) - 2) f(R) > 0`. -/
theorem theorem_1_c_monotone_nonattainment
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {G R fR : ℝ} (hG : 0 < G) (hR : 0 < R)
    (hf_pos : 0 < fR) (hf_lt : fR < (ℓ : ℝ) + 2)
    {ρ₀ : ℝ → ℝ} (hanti : AntitoneOn ρ₀ (Set.Icc 0 R)) (hρR : 0 < ρ₀ R)
    (hint : IntervalIntegrable (fun s => ρ₀ s * s ^ 2) volume 0 R) :
    let M0 := 4 * Real.pi * ∫ s in (0 : ℝ)..R, ρ₀ s * s ^ 2
    let gR := G * M0 / R ^ 2
    let AR := 4 * Real.pi * G * R * ρ₀ R / gR
    AR ≤ 3 ∧ 0 < L_ell ℓ - 2 - (AR - 2) * fR := by
  sorry

/-- **Theorem 1(c)** (Section 5, Cauchy–Schwarz equality rigidity): On an orthogonal
family `W : Fin n → H` with positive energies `E i > 0`, equality
`‖τ‖² = ∑ i, ⟨τ, W i⟩² / E i` holds only when `τ = ∑ i, (⟨τ, W i⟩ / E i) • W i`. -/
theorem theorem_1_c_equality_rigidity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Fin n → H) (τ : H) (E : Fin n → ℝ)
    (hE_pos : ∀ i, 0 < E i)
    (horth : ∀ i j, @inner ℝ H _ (W i) (W j) = if i = j then E i else 0)
    (heq : ‖τ‖ ^ 2 = ∑ i : Fin n, (@inner ℝ H _ τ (W i)) ^ 2 / E i) :
    τ = ∑ i : Fin n, (@inner ℝ H _ τ (W i) / E i) • W i := by
  sorry

/-- **Theorem 1(c)** (Section 5, Ricci surface-stress fallback): For `ℓ ≥ 2`, `R > 0`,
`u'(R) > 0`, `v(R) > 0`, `b ≠ 0`, `E > 0`, the radial-normal surface stress
component `(b / E) (-(3/2) u'(R) - ((L_ℓ - 2)/(2 R)) v(R))` is strictly nonzero. -/
theorem theorem_1_c_ricci_fallback
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R u'R vR b E : ℝ}
    (hR : 0 < R) (hu' : 0 < u'R) (hv : 0 < vR) (hb : b ≠ 0) (hE : 0 < E) :
    (b / E) * (-(3 / 2 : ℝ) * u'R - ((L_ell ℓ - 2) / (2 * R)) * vR) ≠ 0 := by
  sorry

/-- **Theorem 1(d)** (Section 5, exact `L^∞` von Mises and Tresca peak stress
bounds): For integrable pairing `τ : W_c` on `(Ω, μ)`, (1) `W_c = 0` a.e. forces
`∫ τ : W_c = 0`; (2) `σ_vM(τ) ≤ σ_Y` a.e. (`σ_Y ≥ 0`) with integrable weight implies
`|∫ τ : W_c| ≤ (∫ √(2/3) ‖W_c‖_F) σ_Y`; (3) `τ_Tr(τ) ≤ τ_Y` a.e. (`τ_Y ≥ 0`) with
integrable weight implies `|∫ τ : W_c| ≤ (∫ 2 ‖W_c‖_op) τ_Y`. -/
theorem theorem_1_d_peak_bounds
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
  sorry

/-- **Theorem 1(d)** (Section 5, fixed-reference shell-thickness no-go, covering
all degrees `ℓ ≥ 2` and layered piecewise-`C¹` profiles): For `R > 0`, `d_max > 0`,
`B > 0`, and integrable `d(r) r²` with `0 < d(r) ≤ d_max` on `(0, R)`, the shell
stress floor `σ_min(r_c)` is strictly increasing on `[0, R)`, diverges at least as
`C₀ / (R - r_c)` for some `C₀ > 0`, and yields a strictly positive minimum shell
thickness `d_thick > 0` for every yield strength `σ_Y > 0`. -/
theorem theorem_1_d_shell_nogo
    {R d_max B : ℝ} (hR : 0 < R) (hd_max : 0 < d_max) (hB : 0 < B)
    {d : ℝ → ℝ}
    (hd_int : IntervalIntegrable (fun r => d r * r ^ 2) volume 0 R)
    (hd_pos : ∀ r ∈ Set.Ioo 0 R, 0 < d r)
    (hd_hi : ∀ r ∈ Set.Ioo 0 R, d r ≤ d_max) :
    let E := fun rc => ∫ r in rc..R, d r * r ^ 2
    let Vol := fun rc => (4 * Real.pi / 3) * (R ^ 3 - rc ^ 3)
    let σmin := fun rc => Real.sqrt ((3 / 2 : ℝ) * B / (E rc * Vol rc))
    StrictMonoOn σmin (Set.Ico 0 R) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ rc ∈ Set.Ico 0 R, C₀ / (R - rc) ≤ σmin rc) ∧
    (∀ σY : ℝ, 0 < σY → ∃ d_thick : ℝ, 0 < d_thick ∧
      ∀ rc ∈ Set.Ico 0 R, σmin rc ≤ σY → d_thick ≤ R - rc) := by
  sorry

/-! ### Theorem 2: Gravity–Topography–Contrast Trade-Off and Zero-Geoid Stress Floor (Section 6 & App. A) -/

/-- **Theorem 2(a)** (Section 6, adjoint-buoyancy trade-off): For `R > 0`, `E_u ≥ 0`,
given the adjoint identity, multipole split `Q = ρ_R R^{ℓ+2} h + ∫ r^{ℓ+2} δρ`,
Cauchy–Schwarz stress pairing, and Hölder density pairing, the trade-off inequality
holds for every real multiplier `α`. -/
theorem theorem_2_a
    {ℓ : ℕ} {G R ρR uR MR Q h α work_stress int_M_δρ int_rl_δρ : ℝ}
    {E_u τL2 Kq δρLq' : ℝ}
    (hR : 0 < R) (hE_u : 0 ≤ E_u)
    (hadj : work_stress + MR * (ρR * R ^ 2 * h) + int_M_δρ =
      (4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ ℓ))
    (hQ_split : Q = ρR * R ^ (ℓ + 2) * h + int_rl_δρ)
    (hcs_stress : |work_stress| ≤ Real.sqrt E_u * τL2)
    (hholder_dens : |int_M_δρ - α * int_rl_δρ| ≤ Kq * δρLq') :
    |(4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1) - α * R ^ ℓ) * (Q / R ^ ℓ) -
      (MR - α * R ^ ℓ) * (ρR * R ^ 2 * h)| ≤
      Real.sqrt E_u * τL2 + Kq * δρLq' := by
  sorry

/-- **Theorem 2(b)** (Section 6, uncompensated topographic support): For `R > 0`,
`ρ_R ≥ 0`, `E_u ≥ 0`, given the uncompensated (`δρ = 0`) adjoint identity and
Cauchy–Schwarz stress pairing, the topographic load is bounded by `√E_u τ_{L²}` and
vanishes whenever `E_u = 0`. -/
theorem theorem_2_b
    {ℓ : ℕ} {G R ρR uR MR h work_stress E_u τL2 : ℝ}
    (hR : 0 < R) (hρR : 0 ≤ ρR) (hE_u : 0 ≤ E_u)
    (hadj : work_stress + MR * (ρR * R ^ 2 * h) =
      (4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)) * (ρR * R ^ (ℓ + 2) * h / R ^ ℓ))
    (hcs_stress : |work_stress| ≤ Real.sqrt E_u * τL2) :
    ρR * R ^ 2 * |h| * |MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)| ≤
      Real.sqrt E_u * τL2 ∧
    (E_u = 0 → ρR * R ^ 2 * |h| * |MR - 4 * Real.pi * G * ρR * R * uR / (2 * (ℓ : ℝ) + 1)| = 0) := by
  sorry

/-- **Theorem 2(c)** (Section 6, power-law shell energy `E_ℓ[u_p]`): For `ℓ ≥ 2`,
`R > 0`, `0 ≤ η ≤ 1`, and `p > 0`, the power-law trial field `u_p(r) = (r/R)^p`,
`v_p(r) = ((p + 2) / L_ℓ) (r/R)^p` has exact shell strain-rate energy
`R (P(ℓ, p) / (2 L_ℓ (2p + 1))) (1 - η^{2p+1})`. -/
theorem theorem_2_c_power_law_energy
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R η p : ℝ} (hR : 0 < R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 0 < p) :
    let u := fun r => (r / R) ^ p
    let u' := fun r => (p / r) * (r / R) ^ p
    let v := fun r => ((p + 2) / L_ell ℓ) * (r / R) ^ p
    let v' := fun r => (p * (p + 2) / (L_ell ℓ * r)) * (r / R) ^ p
    shellEnergy ℓ u u' v v' (η * R) R =
      R * (P_poly ℓ p / (2 * L_ell ℓ * (2 * p + 1))) * (1 - η ^ (2 * p + 1)) := by
  sorry

/-- **Theorem 2(c)** (Section 6, uniform-shell zero-geoid `L²` and `L^∞` floors):
For `ℓ ≥ 2`, `R > 0`, `ρ̄ > 0`, `g_s > 0`, `Δρ₂ ≥ 0`, `Δρ_max ≥ 0`, and `h ≠ 0`,
the optimal-`α` `L²` kernel identity holds for all `p > ℓ - 1`, and there exist
exponents `p > ℓ - 1` yielding strictly positive `L²` and `L^∞` zero-geoid stress
floors. -/
theorem theorem_2_c_uniform_zero_geoid
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R ρbar gs h Δρ2 Δρmax : ℝ}
    (hR : 0 < R) (hρ : 0 < ρbar) (hgs : 0 < gs) (hΔ2 : 0 ≤ Δρ2) (hΔm : 0 ≤ Δρmax) (hh : h ≠ 0) :
    (∀ p : ℝ, (ℓ : ℝ) - 1 < p →
      let astar := (2 * (ℓ : ℝ) + 3) / (2 * p + 5)
      gs ^ 2 * R ^ 3 * (1 / (2 * p + 5) - 2 * astar / (p + (ℓ : ℝ) + 4) + astar ^ 2 / (2 * (ℓ : ℝ) + 3)) =
        ((1 - astar) * (gs * R ^ ((3 : ℝ) / 2) / Real.sqrt (2 * ((ℓ : ℝ) + p + 4)))) ^ 2) ∧
    (∃ p : ℝ, (ℓ : ℝ) - 1 < p ∧
      0 < (2 * (p - (ℓ : ℝ) + 1) / (2 * p + 5)) * gs *
          (ρbar * R ^ 2 * |h| - R ^ ((3 : ℝ) / 2) * Δρ2 / Real.sqrt (2 * ((ℓ : ℝ) + p + 4)))) ∧
    (∃ p : ℝ, (ℓ : ℝ) - 1 < p ∧
      0 < ρbar * R ^ 2 * |h| - R ^ 3 * Δρmax / (p + 4)) := by
  sorry

/-- **Theorem 2(c)** (Section 6, general stratified `L^{q'}` strict positivity for
`q' > 1`): Given `g_R, ρ_R, R > 0`, `h ≠ 0`, `Δρ, C₁, C₂ ≥ 0`, and `inv_q = 1/q > 0`,
there exists `δ > 0` making `(g_R - C₁ δ) ρ_R R² |h| - C₂ δ^{1/q} Δρ > 0`. -/
theorem theorem_2_c_stratified_pos
    {gR ρR R h Δρ C₁ C₂ inv_q : ℝ}
    (hgR : 0 < gR) (hρR : 0 < ρR) (hR : 0 < R) (hh : h ≠ 0)
    (hΔ : 0 ≤ Δρ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hinv_q : 0 < inv_q) :
    ∃ δ : ℝ, 0 < δ ∧
      0 < (gR - C₁ * δ) * (ρR * R ^ 2 * |h|) - (C₂ * δ ^ inv_q) * Δρ := by
  sorry

/-- **Theorem 2(c)** (Section 6, combined-mode angular `L¹` bound): On a finite
measure space `(Ω, μ)` of total measure `4π`, any unit-`L²` function `Y` with
integrable `Y²` and `|Y|` satisfies `∫ |Y| dμ ≤ √(4π)`. -/
theorem theorem_2_c_combined_angular_L1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ_vol : (μ Set.univ).toReal = 4 * Real.pi)
    (hμ_fin : IsFiniteMeasure μ)
    {Y : Ω → ℝ} (hY_int : Integrable (fun x => Y x ^ 2) μ)
    (hY_abs_int : Integrable (fun x => |Y x|) μ)
    (hY_L2 : ∫ x, Y x ^ 2 ∂μ = 1) :
    ∫ x, |Y x| ∂μ ≤ Real.sqrt (4 * Real.pi) := by
  sorry

/-- **Theorem 2(c) / Appendix A** (Section 6 & App. A, sharp `L¹` infeasibility
for arbitrary `L¹((0, R); r² dr)` density anomalies): For `ℓ ≥ 1`, `R > 0`,
`ρ_R > 0`, `h ≠ 0`, and any `δρ` with integrable `|δρ(r)| r²` and `r^{ℓ+2} |δρ(r)|`
on `[0, R]` satisfying exact zero-geoid compensation
`ρ_R R^{ℓ+2} h + ∫_0^R r^{ℓ+2} δρ(r) dr = 0`, the radial `L¹` density budget
strictly exceeds `H = ρ_R R² |h|`. -/
theorem theorem_2_c_L1_endpoint
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R ρR h : ℝ} (hR : 0 < R) (hρR : 0 < ρR) (hh : h ≠ 0)
    {δρ : ℝ → ℝ}
    (hint_abs1 : IntervalIntegrable (fun r => |δρ r| * r ^ 2) volume 0 R)
    (hint_abs2 : IntervalIntegrable (fun r => r ^ (ℓ + 2) * |δρ r|) volume 0 R)
    (hQ0 : ρR * R ^ (ℓ + 2) * h + ∫ r in (0 : ℝ)..R, r ^ (ℓ + 2) * δρ r = 0) :
    ρR * R ^ 2 * |h| < ∫ r in (0 : ℝ)..R, |δρ r| * r ^ 2 := by
  sorry

/-- **Appendix A** (outer traction balance and vanishing stress for `B > H`):
(1) Under the Appendix A outer traction identity with `G > 0`, orthogonality
`∫ g₀ φ = 0`, and jump `φ'(R⁻) = 4π G ρ_R h`, exact traction balance
`R² X(R⁻) = -R² ρ_R g_R h` holds; (2) for any `B > H`, `ε_τ > 0`, `C_ρ, C_τ ≥ 0`,
there exists `δ > 0` with `H + C_ρ δ < B` and `C_τ δ < ε_τ`. -/
theorem appendix_A_outer_traction_and_zero_infimum :
    (∀ {ℓ : ℕ} {G R ρR gR h φ'R int_gφ R2XR : ℝ},
      0 < G →
      R2XR = -(R ^ 2 * gR / (4 * Real.pi * G)) * φ'R +
        ((L_ell ℓ - 2) / (4 * Real.pi * G)) * int_gφ →
      int_gφ = 0 →
      φ'R = 4 * Real.pi * G * ρR * h →
      R2XR = -(R ^ 2 * ρR * gR * h)) ∧
    (∀ {H B ε_τ C_ρ C_τ : ℝ},
      H < B → 0 < ε_τ → 0 ≤ C_ρ → 0 ≤ C_τ →
      ∃ δ : ℝ, 0 < δ ∧ H + C_ρ * δ < B ∧ C_τ * δ < ε_τ) := by
  sorry

/-! ### Theorem 3: Support-Radius Depth Bounds and Choquet Monotone Ideal Bodies (Section 7) -/

/-- **Theorem 3(a)** (Section 7, kinematic `L²` Bessel floor): For any orthonormal
family `h : ι → H`, `R_a > 0`, finite index set `s`, and `δρ : H` matching the
normalized multipole moments on `s`, `∑_{i ∈ s} ((2 ℓ_i + 3) / R_a^{2 ℓ_i + 3}) Q_i² ≤ ‖δρ‖²`. -/
theorem theorem_3_a_kinematic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι)
    (deg : ι → ℕ) (h : ι → H) (horth : Orthonormal ℝ h)
    {Ra : ℝ} (hRa : 0 < Ra) (δρ : H) (Q : ι → ℝ)
    (hinner : ∀ i ∈ s,
      @inner ℝ H _ (h i) δρ =
        Real.sqrt ((2 * (deg i : ℝ) + 3) / Ra ^ (2 * deg i + 3)) * Q i) :
    ∑ i ∈ s, ((2 * (deg i : ℝ) + 3) / Ra ^ (2 * deg i + 3)) * Q i ^ 2 ≤ ‖δρ‖ ^ 2 := by
  sorry

/-- **Theorem 3(a)** (Section 7, uniform burial energy scaling): For `ℓ ≥ 2`,
`R > 0`, and `0 ≤ R_a ≤ R`, the uniform-reference Clairaut energy on `[0, R_a]`
scales as `(R_a / R)^{2ℓ - 1}` times the full-sphere energy on `[0, R]`. -/
theorem theorem_3_a_burial_scaling
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R Ra : ℝ} (hR : 0 < R) (hRa0 : 0 ≤ Ra) (hRaR : Ra ≤ R) :
    let u := fun r => (r / R) ^ (ℓ - 1)
    let u' := fun r => ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R
    let v := fun r => (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1)
    let v' := fun r => (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R
    shellEnergy ℓ u u' v v' 0 Ra =
      (Ra / R) ^ (2 * ℓ - 1) * shellEnergy ℓ u u' v v' 0 R := by
  sorry

/-- **Theorem 3(a)** (Section 7, uniform mechanical burial amplification): For
`R > 0`, `R_a > 0`, `ρ̄ > 0`, and any finite set `S` of degrees `ℓ ≥ 2`, the
Clairaut–Cauchy energy bound on `B_{R_a}` implies the amplified RMS von Mises
stress floor with factor `(R / R_a)^{2ℓ + 2}`. -/
theorem theorem_3_a_mechanical_stress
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
  sorry

/-- **Theorem 3(a)** (Section 7, strength-limited mechanical depth ceiling): For
`ℓ ≥ 2`, `R, R_a, ρ̄, g_s, ΔC, σ_Y > 0`, the single-degree mechanical stress bound
bounded above by `σ_Y²` forces `R_a / R ≥ (√(2 ℓ (ℓ-1) / (2ℓ+1)) ρ̄ g_s R ΔC / σ_Y)^{1/(ℓ+1)}`. -/
theorem theorem_3_a_mechanical_ceiling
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
  sorry

/-- **Theorem 3(a)(3)** (Section 7, joint support incompatibility): For `G, R, ρ_R > 0`,
simultaneous tangential fluid equilibrium `δp_R = ρ_R δΦ_R`, vanishing topography
`δp_R = 0`, and exterior potential matching force `δΦ_R = 0` and `Q = 0`. -/
theorem theorem_3_a_incompatibility
    {ℓ : ℕ} {G R ρR δpR δΦR Q : ℝ}
    (hG : 0 < G) (hR : 0 < R) (hρR : 0 < ρR)
    (htang_eq : δpR = ρR * δΦR)
    (hno_topog : δpR = 0)
    (hpot_match : δΦR = (4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ (ℓ + 1))) :
    δΦR = 0 ∧ Q = 0 := by
  sorry

/-- **Theorem 3(b)** (Section 7, unconditional 3D ray-moment bounds): For `ℓ ≥ 1`,
`R > 0`, `ρ_max > 0`, and any radially non-increasing `ρ` on `[0, R]` with
`0 ≤ ρ(r) ≤ ρ_max` and integrable `ρ r²` and `ρ r^{ℓ+2}`, the radial moment `q`
satisfies both the sharp bathtub lower bound and the Chebyshev upper bound. -/
theorem theorem_3_b_ray_bounds
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R ρmax : ℝ} (hR : 0 < R) (hρmax : 0 < ρmax)
    {ρ : ℝ → ℝ}
    (hanti : AntitoneOn ρ (Set.Icc 0 R))
    (hρ_nn : ∀ r ∈ Set.Icc 0 R, 0 ≤ ρ r)
    (hρ_le : ∀ r ∈ Set.Icc 0 R, ρ r ≤ ρmax)
    (hint2 : IntervalIntegrable (fun r => ρ r * r ^ 2) volume 0 R)
    (hintl : IntervalIntegrable (fun r => ρ r * r ^ (ℓ + 2)) volume 0 R) :
    let m := ∫ r in (0 : ℝ)..R, ρ r * r ^ 2
    let q := ∫ r in (0 : ℝ)..R, ρ r * r ^ (ℓ + 2)
    (3 / ((ℓ : ℝ) + 3)) * (3 * m / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ≤ q ∧
    q ≤ (3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m := by
  sorry

/-- **Theorem 3(b)** (Section 7, sharpened monotone multipole ceiling): Given
`R > 0`, `Y_max ≥ 0`, nonnegative ray masses `m` and moments `q` satisfying the
ray upper bound `q ≤ (3/(ℓ+3)) R^ℓ m`, `|Y| ≤ Y_max`, integrability, and total
mass `∫ m = M`, we have `|∫ Y q| ≤ (3/(ℓ+3)) M R^ℓ Y_max`. -/
theorem theorem_3_b_monotone_ceiling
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
  sorry

/-- **Theorem 3(b)** (Section 7, monotone peak-density dual): For `ℓ ≥ 1`, `R > 0`,
`ρ_max > 0`, and nonnegative ray masses `m ≥ 0` with moments satisfying both ray
bounds pointwise and integrable integrands, `∫ Y q` is bounded above by the
sign-split ray integral. -/
theorem theorem_3_b_peak_density_dual
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R ρmax : ℝ} (hR : 0 < R) (hρmax : 0 < ρmax)
    {Y m q : Ω → ℝ}
    (hm_nn : ∀ ω, 0 ≤ m ω)
    (hq_lo : ∀ ω, (3 / ((ℓ : ℝ) + 3)) * (3 * m ω / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ω ≤ q ω)
    (hq_hi : ∀ ω, q ω ≤ (3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω)
    (hYq_int : Integrable (fun ω => Y ω * q ω) μ)
    (hrhs_int : Integrable (fun ω =>
      if 0 ≤ Y ω then Y ω * ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω)
      else Y ω * ((3 / ((ℓ : ℝ) + 3)) * (3 * m ω / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ω)) μ) :
    ∫ ω, Y ω * q ω ∂μ ≤
      ∫ ω, (if 0 ≤ Y ω then Y ω * ((3 / ((ℓ : ℝ) + 3)) * R ^ ℓ * m ω)
            else Y ω * ((3 / ((ℓ : ℝ) + 3)) * (3 * m ω / (ρmax * R ^ 3)) ^ ((ℓ : ℝ) / 3) * R ^ ℓ * m ω)) ∂μ := by
  sorry

/-! ### Theorem 4: Fully Nonlinear 3D Gravitational Self-Energy, MoI, and Virial Pressure (Section 8) -/

/-- **Theorem 4(a)** (Section 8, Brillouin-sphere `(2ℓ + 1)` self-energy splitting):
For `R > 0`, given the orthogonal energy decomposition `W = W_ext + W_harm + W_dir0 + W_res`
with `W_res ≥ 0` and the exterior/harmonic multipole sums, `W` equals
`W₀ + (G M² / (2 R)) ∑ (2ℓ + 1) C_ℓ² + W_res` and is bounded below by the first two terms. -/
theorem theorem_4_a
    {G M R W W_ext W_harm W_dir0 W_res : ℝ}
    {S : Finset ℕ} (Csq : ℕ → ℝ)
    (hR : 0 < R)
    (hsplit : W = W_ext + W_harm + W_dir0 + W_res)
    (hW_ext : W_ext = (G * M ^ 2 / (2 * R)) +
      (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, ((ℓ : ℝ) + 1) * Csq ℓ)
    (hW_harm : W_harm = (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, (ℓ : ℝ) * Csq ℓ)
    (hW_res : 0 ≤ W_res) :
    let W0 := G * M ^ 2 / (2 * R) + W_dir0
    W = W0 + (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) * Csq ℓ + W_res ∧
    W0 + (G * M ^ 2 / (2 * R)) * ∑ ℓ ∈ S, (2 * (ℓ : ℝ) + 1) * Csq ℓ ≤ W := by
  sorry

/-- **Theorem 4(b)(1)** (Section 8, unconditional sharp `MoI` lower bound): For
`G, M, R > 0`, `0 < MoI < 2/3`, and any enclosed-mass profile `M₀ ≤ M` on `[0, R]`
matching the moment-of-inertia integral `∫_0^R r M₀(r) dr = (1/2) M R² (1 - (3/2) MoI)`
with integrable `M₀² / r²` and `r M₀`, `W0_min G M R MoI ≤ |W₀|`. -/
theorem theorem_4_b_universal
    {G M R MoI : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hMoI_pos : 0 < MoI) (hMoI_lt : MoI < 2 / 3)
    {M₀ : ℝ → ℝ}
    (hM₀_le : ∀ r ∈ Set.Icc 0 R, M₀ r ≤ M)
    (hint_sq : IntervalIntegrable (fun r => M₀ r ^ 2 / r ^ 2) volume 0 R)
    (hint_r : IntervalIntegrable (fun r => r * M₀ r) volume 0 R)
    (hCI : ∫ r in (0 : ℝ)..R, r * M₀ r = (1 / 2 : ℝ) * M * R ^ 2 * (1 - (3 / 2 : ℝ) * MoI)) :
    W0_min G M R MoI ≤ G * M ^ 2 / (2 * R) + (G / 2) * ∫ r in (0 : ℝ)..R, M₀ r ^ 2 / r ^ 2 := by
  sorry

/-- **Theorem 4(b)(1)** (Section 8, `R`-cancellation and oblate conservativeness):
For `G, M, R, Ī > 0` and `Ī ≤ C`, replacing `Ī = MoI · M R²` by `C` cancels `R`
identically and lowers or preserves the Regime-1 self-energy lower bound. -/
theorem theorem_4_b_R_cancel_oblate
    {G M R Ibar C : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hIbar : 0 < Ibar) (hIC : Ibar ≤ C) :
    (3 / 5 : ℝ) * Real.sqrt (2 * M / (5 * C)) * (G * M ^ 2) ≤
      (3 / 5 : ℝ) * Real.sqrt (2 / (5 * (Ibar / (M * R ^ 2)))) * (G * M ^ 2 / R) := by
  sorry

/-- **Theorem 4(b)(2)** (Section 8, unconditional two-zone core-mantle sharpening):
For `G, M, R > 0`, `0 < f_m < 1`, `(2/5) f_m < MoI ≤ 2/5`, and any enclosed-mass
profile bounded above by `M (1 - f_m (1 - (r/R)³))` on `[0, R]` matching the `MoI`
integral with integrable `M₀² / r²` and `r M₀`, `W0_twozone G M R f_m MoI ≤ |W₀|`. -/
theorem theorem_4_b_twozone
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
  sorry

/-- **Theorem 4(c)** (Section 8, EOS-free and deviatoric-stress-free virial mean
pressure enclosure): For `G, M, R, Vol > 0`, `0 < MoI < 2/3`, given the virial
identity `3 ∫ p = W - 2 T_rot - W_tide`, `W ≥ W0_min + W_nonsph`, and `p̄ ≤ p_sup`,
the mean pressure satisfies `(W0_min + W_nonsph - 2 T_rot - W_tide) / (3 Vol) ≤ p̄ ≤ p_sup`. -/
theorem theorem_4_c_virial
    {G M R MoI Vol pInt pSup W W_nonsph Trot Wtide : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hMoI_pos : 0 < MoI) (hMoI_lt : MoI < 2 / 3)
    (hVol : 0 < Vol)
    (hvirial : 3 * pInt = W - 2 * Trot - Wtide)
    (hW_lb : W0_min G M R MoI + W_nonsph ≤ W)
    (hpSup : pInt / Vol ≤ pSup) :
    let pbar := pInt / Vol
    (W0_min G M R MoI + W_nonsph - 2 * Trot - Wtide) / (3 * Vol) ≤ pbar ∧
    pbar ≤ pSup := by
  sorry

/-- **Theorem 4(c)** (Section 8, synchronous degree-2 equatorial tidal virial bound):
For `0 ≤ t ≤ Ω₀²` and `M ≥ 0`, setting `A = J₂ + 6 √(C̄₂₂² + S̄₂₂²)`, the tidal
virial term satisfies `W_tide(φ_S) ≤ t M R_ref² A`, `≤ Ω₀² M R_ref² A` when `A ≥ 0`,
and `≤ Ω₀² M R_ref² max(A, 0)` unconditionally. -/
theorem theorem_4_c_synchronous_tidal
    {t Ω₀ M Rref J2 C22 S22 φ_S : ℝ}
    (ht : 0 ≤ t) (ht_le : t ≤ Ω₀ ^ 2) (hM : 0 ≤ M) :
    let A := J2 + 6 * Real.sqrt (C22 ^ 2 + S22 ^ 2)
    let Wtide := t * M * Rref ^ 2 * (J2 + 6 * (C22 * Real.cos (2 * φ_S) + S22 * Real.sin (2 * φ_S)))
    Wtide ≤ t * M * Rref ^ 2 * A ∧
    (0 ≤ A → Wtide ≤ Ω₀ ^ 2 * M * Rref ^ 2 * A) ∧
    Wtide ≤ Ω₀ ^ 2 * M * Rref ^ 2 * max A 0 := by
  sorry

/-! ### Theorem 5: Conditional Nonlinear Residual Enclosure and Core-vs-Shell Allocation (Section 9) -/

/-- **Theorem 5(a)** (Section 9, pointwise symmetric traceless `3 × 3` operator-norm
quadratic bound): For every `D ∈ ℝ^{3×3}_{sym,0}` and every `v ∈ ℝ³`,
`|vᵀ D v| ≤ ‖D‖_op ‖v‖²`. -/
theorem theorem_5_a_quadForm_opNorm (D : SymTraceless3) (v : Fin 3 → ℝ) :
    |v ⬝ᵥ (D.mat *ᵥ v)| ≤ opNorm D * (v ⬝ᵥ v) := by
  sorry

/-- **Theorem 5(a)** (Section 9, conditional non-perturbative residual enclosure):
For `G, R, λ_D > 0`, `D_∞, E_solid, τ_{L²} ≥ 0`, given `D : Ω → SymTraceless3` with
`‖D(x)‖_op ≤ D_∞` a.e., `gradPhi : Ω → ℝ³` with integrable quadratic form and
squared norm satisfying the orthogonal Dirichlet energy bound, the nonlinear
Maxwell–Cauchy identity, and Cauchy–Schwarz bounds on stress and external work,
both the residual bound `eq:T5_res` and the nonlinear `L²` stress enclosure
`eq:T5_cert` hold. -/
theorem theorem_5_a
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G M R lamD Dinf Hext δρL2 work_stress lin_rhs Sext ext_work E_solid τL2 ext_norm : ℝ}
    (hG : 0 < G) (hR : 0 < R) (hlamD : 0 < lamD) (hDinf : 0 ≤ Dinf)
    (hE_nn : 0 ≤ E_solid) (hτ_nn : 0 ≤ τL2)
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
  sorry

/-- **Theorem 5(b)** (Section 9, core-vs-shell allocation inequalities): Given the
domain partition `B_nl = B_m + B_c`, both the `L²` and `L^∞` mantle/shell transfer
bounds hold (including the `W_m = 0` fluid-mantle limit `|B_nl| ≤ σ_{Y,c} W_c`)
together with the reverse core-load upper bound `|B_c| ≤ |B_nl| + σ_{Y,m} W_m`. -/
theorem theorem_5_b_allocation
    {B_nl B_m B_c : ℝ} (hsplit : B_nl = B_m + B_c) :
    (∀ Em Ec τm Tc : ℝ, 0 ≤ Em → 0 ≤ Ec → 0 ≤ τm → 0 ≤ Tc →
      |B_m| ≤ Real.sqrt Em * τm → |B_c| ≤ Real.sqrt Ec * Tc →
      max (|B_nl| - Real.sqrt Ec * Tc) 0 ≤ Real.sqrt Em * τm) ∧
    (∀ Wm Wc σm σYc : ℝ, 0 ≤ Wm → 0 ≤ Wc → 0 ≤ σm → 0 ≤ σYc →
      (Wm = 0 → B_m = 0) →
      |B_m| ≤ Wm * σm → |B_c| ≤ Wc * σYc →
      max (|B_nl| - σYc * Wc) 0 ≤ Wm * σm ∧
      (Wm = 0 → |B_nl| ≤ σYc * Wc)) ∧
    (∀ Wm σYm : ℝ, |B_m| ≤ Wm * σYm → |B_c| ≤ |B_nl| + σYm * Wm) := by
  sorry

/-- **Theorem 5(b)** (Section 9, uniform-reference geometric core capacity fractions):
For `ℓ ≥ 2`, `R > 0`, `0 ≤ η ≤ 1`, and `0 ≤ ξ ≤ 1`, the uniform-reference core
`L^∞` weight fraction equals `η^{ℓ+1}`, the core `L²` weight fraction equals
`η^{(2ℓ-1)/2}`, the disconnected core-ocean-shell capacity fraction equals
`η^{ℓ+1} / (η^{ℓ+1} + 1 - ξ^{ℓ+1})` whenever `η > 0 ∨ ξ < 1`, reducing to `η^{ℓ+1}`
at `ξ = η` and to `1/2` when `1 - ξ^{ℓ+1} = η^{ℓ+1}` with `η > 0`. -/
theorem theorem_5_b_capacity
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R η ξ : ℝ} (hR : 0 < R)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    ((∫ r in (0 : ℝ)..(η * R), r ^ ℓ) / (∫ r in (0 : ℝ)..R, r ^ ℓ) = η ^ (ℓ + 1)) ∧
    (Real.sqrt ((∫ r in (0 : ℝ)..(η * R), r ^ (2 * ℓ - 2)) /
      (∫ r in (0 : ℝ)..R, r ^ (2 * ℓ - 2))) = η ^ ((2 * (ℓ : ℝ) - 1) / 2)) ∧
    ((0 < η ∨ ξ < 1) →
      (∫ r in (0 : ℝ)..(η * R), r ^ ℓ) /
        ((∫ r in (0 : ℝ)..(η * R), r ^ ℓ) + (∫ r in (ξ * R)..R, r ^ ℓ)) =
      η ^ (ℓ + 1) / (η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1))) ∧
    (η ^ (ℓ + 1) / (η ^ (ℓ + 1) + 1 - η ^ (ℓ + 1)) = η ^ (ℓ + 1)) ∧
    (1 - ξ ^ (ℓ + 1) = η ^ (ℓ + 1) → 0 < η →
      η ^ (ℓ + 1) / (η ^ (ℓ + 1) + 1 - ξ ^ (ℓ + 1)) = 1 / 2) := by
  sorry

end Paper
end PlanetaryStressLaws

end
