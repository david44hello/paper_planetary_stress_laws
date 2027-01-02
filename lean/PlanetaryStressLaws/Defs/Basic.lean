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

end
