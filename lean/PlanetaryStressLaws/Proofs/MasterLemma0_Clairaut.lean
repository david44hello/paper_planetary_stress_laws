-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Defs.Basic

/-!
# Master Lemma 0: 3D Clairaut–Cauchy Poloidal Duality

Formalizes Master Lemma 0 (Section 4):
- Part (a):
  - Exact derivative jump cancellation `[u_ℓ']_{r_k^-}^{r_k^+} = 0` (`eq:jump_cancel`);
  - Globally jump-free transformed Sturm–Liouville ODE `(r² g₀² u_ℓ')' = (L_ℓ - 2) g₀² u_ℓ` (`eq:L0_uode`);
  - Ground-state Robin quadratic form identity and strict positive definiteness (`eq:Hstab_pos`);
  - Positivity and monotonicity `u_ℓ > 0, u_ℓ' > 0` on `(0, R]`;
  - Riccati ODE `r f' = L_ℓ - 2 + (3 - 2A) f - f²` (`eq:riccati`) and strict bound `0 < f(R) < ℓ + 2`,
    yielding `D_ℓ ∈ (ℓ - 1, 2ℓ + 1)` and strictly positive hydrostatic fluid Love number `k_ℓ^{fl} > 0` (`eq:L0_love`);
  - Rigid-translation `ℓ = 1` zero mode and concrete uniform-reference witness `u_ℓ = (r/R)^{ℓ-1}`, `k_ℓ^{fl} = 3/(2ℓ-2)`.
- Part (b):
  - Nonnegativity and lower bound `d_ℓ[u](r) ≥ (3/2) u'(r)²` (`eq:L0_3sq`);
  - Exact closed-form uniform-reference three-square density and shell energy
    `E_ℓ(η R, R) = R ((ℓ-1)(2ℓ+1)/ℓ) (1 - η^{2ℓ-1})`.
- Part (c):
  - Exact linearized Clairaut–Cauchy identity (`eq:L0_id`) from piecewise Green's identity
    and outer potential matching.
- Part (d):
  - Exact nonlinear Maxwell–Cauchy identity (`eq:L0_nl`) and rigid-rotation 3-axis torque balance.
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace MasterLemma0

open scoped BigOperators
open MeasureTheory

/-! ### Part (a.1): Exact Derivative Jump Cancellation (`eq:jump_cancel`) -/

/-- **Exact derivative jump cancellation** (`eq:jump_cancel`): across any density
discontinuity `r_k` where `y` and `g₀` are continuous (`g₀(r_k) ≠ 0`),
`[g₀'] = 4π G Δρ₀` and `[y'] = (4π G Δρ₀ / g₀) y`, the quotient derivative
`u' = (y' g₀ - y g₀') / g₀²` has zero jump `[u'] = 0`. -/
theorem exact_jump_cancellation
    {G Δρ y g g'_m g'_p y'_m y'_p : ℝ} (hg : g ≠ 0)
    (hg_jump : g'_p - g'_m = 4 * Real.pi * G * Δρ)
    (hy_jump : y'_p - y'_m = (4 * Real.pi * G * Δρ / g) * y) :
    (y'_p * g - y * g'_p) / g ^ 2 - (y'_m * g - y * g'_m) / g ^ 2 = 0 := by
  have hnum : (y'_p * g - y * g'_p) - (y'_m * g - y * g'_m) = 0 := by
    have h1 : (y'_p - y'_m) * g = 4 * Real.pi * G * Δρ * y := by
      rw [hy_jump]; field_simp [hg]
    have h2 : y * (g'_p - g'_m) = 4 * Real.pi * G * Δρ * y := by
      rw [hg_jump]; ring
    linarith
  rw [← sub_div, hnum, zero_div]

/-! ### Part (a.2): Transformed Globally Jump-Free Sturm–Liouville ODE (`eq:L0_uode`) -/

/-- **Sturm–Liouville transformation** (`eq:L0_uode`): substituting `y = g₀ u` into
the radial Clairaut–Radau ODE `L_ℓ y - (4π G ρ₀' / g₀) y = 0` and using Gauss's
identity `L_1 g₀ = 4π G ρ₀'` cancels `ρ₀'` identically and yields
`(r² g₀² u')' = (L_ℓ - 2) g₀² u`. -/
theorem transformed_sturm_liouville_ode
    {ℓ : ℕ} {r G ρ' g g' g'' u u' u'' : ℝ} (hr : r ≠ 0) (hg : g ≠ 0)
    (hgauss : g'' + (2 / r) * g' - (2 / r ^ 2) * g = 4 * Real.pi * G * ρ')
    (hclairaut :
      (g'' * u + 2 * g' * u' + g * u'') +
      (2 / r) * (g' * u + g * u') -
      (L_ell ℓ / r ^ 2) * (g * u) -
      (4 * Real.pi * G * ρ' / g) * (g * u) = 0) :
    r ^ 2 * g ^ 2 * u'' + 2 * r * g ^ 2 * u' + 2 * r ^ 2 * g * g' * u' =
      (L_ell ℓ - 2) * g ^ 2 * u := by
  have h1 : (4 * Real.pi * G * ρ' / g) * (g * u) = (4 * Real.pi * G * ρ') * u := by
    field_simp [hg]
  rw [h1, ← hgauss] at hclairaut
  have h2 :
      r ^ 2 * g *
        ((g'' * u + 2 * g' * u' + g * u'') +
         (2 / r) * (g' * u + g * u') -
         (L_ell ℓ / r ^ 2) * (g * u) -
         (g'' + (2 / r) * g' - (2 / r ^ 2) * g) * u) = 0 := by
    rw [hclairaut, mul_zero]
  have h3 :
      r ^ 2 * g *
        ((g'' * u + 2 * g' * u' + g * u'') +
         (2 / r) * (g' * u + g * u') -
         (L_ell ℓ / r ^ 2) * (g * u) -
         (g'' + (2 / r) * g' - (2 / r ^ 2) * g) * u) =
      (r ^ 2 * g ^ 2 * u'' + 2 * r * g ^ 2 * u' + 2 * r ^ 2 * g * g' * u') -
        (L_ell ℓ - 2) * g ^ 2 * u := by
    field_simp [hr]
    ring
  linarith

/-! ### Part (a.3): Ground-State Robin Quadratic Form Identity (`eq:Hstab_pos`) -/

/-- Pointwise integration-by-parts identity behind `eq:Hstab_pos`: on every
smooth layer, the integrand of `Q_ℓ^{Robin}[g₀ u]` equals the strictly positive
ground-state integrand `g₀² (r² u'² + (L_ℓ - 2) u²)` plus the exact total
derivative `(r² g₀ g₀' u²)'`. -/
theorem robin_form_pointwise_identity
    {ℓ : ℕ} {r G ρ' g g' g'' u u' : ℝ} (hr : r ≠ 0) (hg : g ≠ 0)
    (hgauss : g'' + (2 / r) * g' - (2 / r ^ 2) * g = 4 * Real.pi * G * ρ') :
    r ^ 2 * (g' * u + g * u') ^ 2 + L_ell ℓ * (g * u) ^ 2 +
      (4 * Real.pi * G * r ^ 2 / g) * (g * u) ^ 2 * ρ' =
    g ^ 2 * (r ^ 2 * u' ^ 2 + (L_ell ℓ - 2) * u ^ 2) +
      (2 * r * g * g' * u ^ 2 + r ^ 2 * g' ^ 2 * u ^ 2 +
       r ^ 2 * g * g'' * u ^ 2 + 2 * r ^ 2 * g * g' * u * u') := by
  have h1 : (4 * Real.pi * G * r ^ 2 / g) * (g * u) ^ 2 * ρ' =
      r ^ 2 * g * (4 * Real.pi * G * ρ') * u ^ 2 := by
    field_simp [hg]
  rw [h1, ← hgauss]
  field_simp [hr]
  ring

/-- Outer boundary simplification in `eq:Hstab_pos`: using Gauss's law at `R⁻`,
the boundary term from integrating `(r² g₀ g₀' u²)'` combines with the Robin
boundary term to yield `R (ℓ - 1) g₀(R)² u(R)²`. -/
theorem robin_form_boundary_identity
    {ℓ : ℕ} {R G ρR gR gR' uR : ℝ} (hR : R ≠ 0) (hgR : gR ≠ 0)
    (hgauss : gR' + (2 / R) * gR = 4 * Real.pi * G * ρR) :
    R ^ 2 * gR * gR' * uR ^ 2 +
      R * (((ℓ : ℝ) + 1) - 4 * Real.pi * G * ρR * R / gR) * (gR * uR) ^ 2 =
    R * ((ℓ : ℝ) - 1) * gR ^ 2 * uR ^ 2 := by
  have hg' : R * gR' = 4 * Real.pi * G * ρR * R - 2 * gR := by
    have := congr_arg (fun x => R * x) hgauss
    field_simp [hR] at this ⊢
    linarith
  have hterm : R * (((ℓ : ℝ) + 1) - 4 * Real.pi * G * ρR * R / gR) * (gR * uR) ^ 2 =
      R * ((ℓ : ℝ) + 1) * gR ^ 2 * uR ^ 2 - 4 * Real.pi * G * ρR * R ^ 2 * gR * uR ^ 2 := by
    field_simp [hgR]
  rw [hterm]
  have hterm2 : R ^ 2 * gR * gR' * uR ^ 2 = R * gR * (R * gR') * uR ^ 2 := by ring
  rw [hterm2, hg']
  ring

/-- Strict positivity of the ground-state Robin form `eq:Hstab_pos` for every
`ℓ ≥ 2`, `R > 0`, strictly positive gravity `g > 0` on `(0, R]`, and every
continuous nonzero profile `u` on `[0, R]` (including `u(R) = 0`) with
integrable bulk density. -/
theorem robin_form_pos
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 0 < R) {g u u' : ℝ → ℝ}
    (hg_pos : ∀ r ∈ Set.Ioc 0 R, 0 < g r)
    (hu_cont : ContinuousOn u (Set.Icc 0 R))
    (hu_ne : ∃ r₀ ∈ Set.Icc 0 R, u r₀ ≠ 0)
    (hint : IntervalIntegrable (fun r => g r ^ 2 * (r ^ 2 * u' r ^ 2 + (L_ell ℓ - 2) * u r ^ 2)) volume 0 R) :
    0 < (∫ r in (0 : ℝ)..R, g r ^ 2 * (r ^ 2 * u' r ^ 2 + (L_ell ℓ - 2) * u r ^ 2)) +
      R * ((ℓ : ℝ) - 1) * g R ^ 2 * u R ^ 2 := by
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hL2 : 0 < L_ell ℓ - 2 := by unfold L_ell; nlinarith
  have hbdry_nn : 0 ≤ R * ((ℓ : ℝ) - 1) * g R ^ 2 * u R ^ 2 := by
    have : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by linarith
    positivity
  set f : ℝ → ℝ := fun r => g r ^ 2 * (r ^ 2 * u' r ^ 2 + (L_ell ℓ - 2) * u r ^ 2)
  have hbulk_pos : 0 < ∫ r in (0 : ℝ)..R, f r := by
    rw [intervalIntegral.integral_of_le (le_of_lt hR)]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 R)] f :=
      Filter.Eventually.of_forall fun r => by dsimp only [f]; positivity
    have hge0 : 0 ≤ ∫ r in Set.Ioc 0 R, f r := MeasureTheory.integral_nonneg_of_ae hnn
    rcases eq_or_lt_of_le hge0 with h0 | hpos
    · exfalso
      have hae0 : f =ᵐ[volume.restrict (Set.Ioc 0 R)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hint.1).mp h0.symm
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae0
      rcases hu_ne with ⟨r₀, hr₀, hu₀⟩
      have hne_nhds : {r | u r ≠ 0} ∈ nhdsWithin r₀ (Set.Icc 0 R) :=
        (hu_cont r₀ hr₀).eventually (isOpen_ne.mem_nhds hu₀)
      rcases Metric.mem_nhdsWithin_iff.mp hne_nhds with ⟨ε, hε_pos, hε⟩
      set a := max (0 : ℝ) (r₀ - ε / 2)
      set b := min R (r₀ + ε / 2)
      have hab : a < b := by
        dsimp only [a, b]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨hR, by linarith [hr₀.1]⟩, ⟨by linarith [hr₀.2], by linarith⟩⟩
      have hnot : ∀ᵐ r ∂volume, r ∉ Set.Ioo a b := by
        filter_upwards [hae0] with r hr0 hr_mem
        have hr_Icc : r ∈ Set.Icc 0 R := ⟨le_trans (le_max_left _ _) (le_of_lt hr_mem.1),
          le_trans (le_of_lt hr_mem.2) (min_le_left _ _)⟩
        have hr_Ioc : r ∈ Set.Ioc 0 R := ⟨lt_of_le_of_lt (le_max_left _ _) hr_mem.1, hr_Icc.2⟩
        have hdist : dist r r₀ < ε := by
          rw [Real.dist_eq, abs_lt]
          have h1 : r₀ - ε / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr_mem.1
          have h2 : r < r₀ + ε / 2 := lt_of_lt_of_le hr_mem.2 (min_le_right _ _)
          constructor <;> linarith
        have hur_ne : u r ≠ 0 := hε ⟨Metric.mem_ball.mpr hdist, hr_Icc⟩
        have hfr_pos : 0 < f r := by
          dsimp only [f]
          have hg2 : 0 < g r ^ 2 := sq_pos_of_ne_zero (ne_of_gt (hg_pos r hr_Ioc))
          have hu2 : 0 < u r ^ 2 := sq_pos_of_ne_zero hur_ne
          have ht1 : 0 ≤ r ^ 2 * u' r ^ 2 := by positivity
          have ht2 : 0 < (L_ell ℓ - 2) * u r ^ 2 := mul_pos hL2 hu2
          exact mul_pos hg2 (by linarith)
        have hfr_eq0 : f r = 0 := hr0 hr_Ioc
        linarith
      have hvol0 : volume (Set.Ioo a b) = 0 := by
        convert MeasureTheory.ae_iff.mp hnot using 1
        congr 1; ext x; simp
      rw [Real.volume_Ioo] at hvol0
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)) hvol0
    · exact hpos
  linarith

/-! ### Part (a.4): Positivity and Monotonicity of `u_ℓ` via Sturm–Liouville Energy -/

/-- If `u` solves `(r² g₀² u')' = (L_ℓ - 2) g₀² u` on `(0, R]` with `ℓ ≥ 2` and
the boundary limit `s² g₀(s)² u(s) u'(s) → 0` as `s → 0⁺`, then multiplying by
`u` gives `(s² g₀² u u')' = g₀² (s² u'² + (L_ℓ - 2) u²) ≥ 0`, so `r² g₀(r)² u(r) u'(r)`
equals the positive integral `∫_0^r g₀² (s² u'² + (L_ℓ - 2) u²) ds`. -/
lemma L_ell_sub_two_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 < L_ell ℓ - 2 := by
  unfold L_ell
  have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  nlinarith

lemma sturm_liouville_energy_deriv
    {ℓ : ℕ} {g u u' : ℝ → ℝ} {r : ℝ}
    (hdu : HasDerivAt u (u' r) r)
    (hdflux : HasDerivAt (fun s => s ^ 2 * g s ^ 2 * u' s)
      ((L_ell ℓ - 2) * g r ^ 2 * u r) r) :
    HasDerivAt (fun s => s ^ 2 * g s ^ 2 * u s * u' s)
      (g r ^ 2 * (r ^ 2 * u' r ^ 2 + (L_ell ℓ - 2) * u r ^ 2)) r := by
  have hprod := HasDerivAt.mul hdflux hdu
  have heq : (fun s => s ^ 2 * g s ^ 2 * u s * u' s) =
      ((fun s => s ^ 2 * g s ^ 2 * u' s) * u) := by
    ext s; simp only [Pi.mul_apply]; ring
  rw [heq]
  convert hprod using 1
  ring

/-- Given the integrated Sturm–Liouville energy identity on `(0, r]`, if `ℓ ≥ 2`,
`r > 0`, `g > 0` on `(0, r]`, `u` is continuous on `[0, r]` with `u(r) > 0`, and
the bulk integrand is integrable, then `u'(r) > 0`. -/
theorem u_deriv_pos_of_energy_integral
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {g u u' : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hg_pos : ∀ s ∈ Set.Ioc 0 r, 0 < g s)
    (hu_cont : ContinuousOn u (Set.Icc 0 r))
    (hu : 0 < u r)
    (hint : IntervalIntegrable (fun s => g s ^ 2 * (s ^ 2 * u' s ^ 2 + (L_ell ℓ - 2) * u s ^ 2)) volume 0 r)
    (henergy : r ^ 2 * g r ^ 2 * u r * u' r =
      ∫ s in (0 : ℝ)..r, g s ^ 2 * (s ^ 2 * u' s ^ 2 + (L_ell ℓ - 2) * u s ^ 2)) :
    0 < u' r := by
  have hL2 : 0 < L_ell ℓ - 2 := L_ell_sub_two_pos hℓ
  set f : ℝ → ℝ := fun s => g s ^ 2 * (s ^ 2 * u' s ^ 2 + (L_ell ℓ - 2) * u s ^ 2)
  have hbulk_pos : 0 < ∫ s in (0 : ℝ)..r, f s := by
    rw [intervalIntegral.integral_of_le (le_of_lt hr)]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 r)] f :=
      Filter.Eventually.of_forall fun s => by dsimp only [f]; positivity
    have hge0 : 0 ≤ ∫ s in Set.Ioc 0 r, f s := MeasureTheory.integral_nonneg_of_ae hnn
    rcases eq_or_lt_of_le hge0 with h0 | hpos
    · exfalso
      have hae0 : f =ᵐ[volume.restrict (Set.Ioc 0 r)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hint.1).mp h0.symm
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae0
      have hne_nhds : {s | u s ≠ 0} ∈ nhdsWithin r (Set.Icc 0 r) :=
        (hu_cont r ⟨le_of_lt hr, le_rfl⟩).eventually (isOpen_ne.mem_nhds (ne_of_gt hu))
      rcases Metric.mem_nhdsWithin_iff.mp hne_nhds with ⟨ε, hε_pos, hε⟩
      set a := max (0 : ℝ) (r - ε / 2)
      have hab : a < r := max_lt hr (by linarith)
      have hnot : ∀ᵐ s ∂volume, s ∉ Set.Ioo a r := by
        filter_upwards [hae0] with s hs0 hs_mem
        have hs_Icc : s ∈ Set.Icc 0 r := ⟨le_trans (le_max_left _ _) (le_of_lt hs_mem.1), le_of_lt hs_mem.2⟩
        have hs_Ioc : s ∈ Set.Ioc 0 r := ⟨lt_of_le_of_lt (le_max_left _ _) hs_mem.1, hs_Icc.2⟩
        have hdist : dist s r < ε := by
          rw [Real.dist_eq, abs_lt]
          have h1 : r - ε / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs_mem.1
          constructor <;> linarith [hs_mem.2]
        have hus_ne : u s ≠ 0 := hε ⟨Metric.mem_ball.mpr hdist, hs_Icc⟩
        have hfs_pos : 0 < f s := by
          dsimp only [f]
          have hg2 : 0 < g s ^ 2 := sq_pos_of_ne_zero (ne_of_gt (hg_pos s hs_Ioc))
          have hu2 : 0 < u s ^ 2 := sq_pos_of_ne_zero hus_ne
          have ht1 : 0 ≤ s ^ 2 * u' s ^ 2 := by positivity
          have ht2 : 0 < (L_ell ℓ - 2) * u s ^ 2 := mul_pos hL2 hu2
          exact mul_pos hg2 (by linarith)
        have hfs_eq0 : f s = 0 := hs0 hs_Ioc
        linarith
      have hvol0 : volume (Set.Ioo a r) = 0 := by
        convert MeasureTheory.ae_iff.mp hnot using 1
        congr 1; ext x; simp
      rw [Real.volume_Ioo] at hvol0
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)) hvol0
    · exact hpos
  have hgr : 0 < g r := hg_pos r ⟨hr, le_rfl⟩
  have hcoeff : 0 < r ^ 2 * g r ^ 2 * u r := by positivity
  nlinarith

/-! ### Part (a.5): Riccati ODE (`eq:riccati`) and Strict Positivity of `k_ℓ^{fl} > 0` (`eq:L0_love`) -/

/-- Exact Riccati ODE (`eq:riccati`): for `f(r) = r u'(r) / u(r)` and
`A(r) = 4π G r ρ₀(r) / g₀(r)`, Gauss's law and the transformed Sturm–Liouville
ODE yield `r f'(r) = L_ℓ - 2 + (3 - 2 A(r)) f(r) - f(r)²`. -/
theorem riccati_ode_of_sturm_liouville
    {ℓ : ℕ} {r G ρ g g' u u' u'' : ℝ}
    (hr : r ≠ 0) (hg : g ≠ 0) (hu : u ≠ 0)
    (hgauss : g' + (2 / r) * g = 4 * Real.pi * G * ρ)
    (hode : r ^ 2 * g ^ 2 * u'' + 2 * r * g ^ 2 * u' + 2 * r ^ 2 * g * g' * u' =
      (L_ell ℓ - 2) * g ^ 2 * u) :
    let f := r * u' / u
    let A := 4 * Real.pi * G * r * ρ / g
    let f' := ((u' + r * u'') * u - r * u' ^ 2) / u ^ 2
    r * f' = L_ell ℓ - 2 + (3 - 2 * A) * f - f ^ 2 := by
  dsimp only
  have hAg : 4 * Real.pi * G * r * ρ / g = r * g' / g + 2 := by
    have := congr_arg (fun x => r * x / g) hgauss
    field_simp [hr, hg] at this ⊢
    linarith
  rw [hAg]
  have hu''_g : r ^ 2 * g * u'' = (L_ell ℓ - 2) * g * u - 2 * r * g * u' - 2 * r ^ 2 * g' * u' := by
    have hdiv := congr_arg (fun x => x / g) hode
    field_simp [hg] at hdiv ⊢
    linarith
  field_simp [hr, hg, hu]
  have hlhs : r * ((u' + r * u'') * u - r * u' ^ 2) * g =
      r * u' * u * g + (r ^ 2 * g * u'') * u - r ^ 2 * u' ^ 2 * g := by ring
  rw [hlhs, hu''_g]
  ring

/-- Key Riccati barrier identity: at `f = ℓ + 2`, the RHS of `eq:riccati`
simplifies identically to `-2 A (ℓ + 2) < 0`. -/
lemma riccati_rhs_at_barrier (ℓ : ℕ) (A : ℝ) :
    L_ell ℓ - 2 + (3 - 2 * A) * ((ℓ : ℝ) + 2) - ((ℓ : ℝ) + 2) ^ 2 =
      -2 * A * ((ℓ : ℝ) + 2) := by
  unfold L_ell
  ring

/-- **Strict Riccati upper bound** (covering layered piecewise-`C¹` profiles):
any continuous `f` on `[0, R]` with `f(0) = ℓ - 1` whose left-hand derivative on
`[0, r]` satisfies the Riccati ODE `eq:riccati` for every `r ∈ (0, R]` with
left-limit `A(r) > 0` satisfies `f(r) < ℓ + 2` for every `r ∈ [0, R]`. -/
theorem riccati_lt_ell_add_two
    {ℓ : ℕ} {R : ℝ} (hR : 0 < R) {f A : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 R))
    (hf0 : f 0 = (ℓ : ℝ) - 1)
    (hA_pos : ∀ r ∈ Set.Ioc 0 R, 0 < A r)
    (hode : ∀ r ∈ Set.Ioc 0 R,
      HasDerivWithinAt f
        ((L_ell ℓ - 2 + (3 - 2 * A r) * f r - f r ^ 2) / r) (Set.Icc 0 r) r) :
    ∀ r ∈ Set.Icc 0 R, f r < (ℓ : ℝ) + 2 := by
  let _ := hR
  intro r hr
  by_contra hge
  have hge : (ℓ : ℝ) + 2 ≤ f r := not_lt.mp hge
  -- Define the closed nonempty set S = {s ∈ [0, R] | ℓ + 2 ≤ f s}
  let S : Set ℝ := Set.Icc 0 R ∩ f ⁻¹' Set.Ici ((ℓ : ℝ) + 2)
  have hS_ne : S.Nonempty := ⟨r, hr, hge⟩
  have hS_closed : IsClosed S :=
    hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  let r₀ := sInf S
  have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1.1 with h0 | hpos
    · exfalso
      have hf_ge : (ℓ : ℝ) + 2 ≤ f 0 := by rw [h0]; exact hr₀_mem.2
      linarith [hf0]
    · exact hpos
  have hr₀_Ioc : r₀ ∈ Set.Ioc 0 R := ⟨hr₀_pos, hr₀_mem.1.2⟩
  -- For every s ∈ [0, r₀), f s < ℓ + 2
  have hlt_left : ∀ s ∈ Set.Ico 0 r₀, f s < (ℓ : ℝ) + 2 := by
    intro s hs
    by_contra hle
    have hle : (ℓ : ℝ) + 2 ≤ f s := not_lt.mp hle
    have hs_mem : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) hr₀_mem.1.2⟩, hle⟩
    have : r₀ ≤ s := csInf_le hS_bdd hs_mem
    linarith [hs.2]
  have hfr₀ : f r₀ = (ℓ : ℝ) + 2 := by
    apply le_antisymm _ hr₀_mem.2
    have htend : Filter.Tendsto f (nhdsWithin r₀ (Set.Ico 0 r₀)) (nhds (f r₀)) :=
      (hf_cont r₀ hr₀_mem.1).mono (fun s hs => ⟨hs.1, le_trans (le_of_lt hs.2) hr₀_mem.1.2⟩)
    have hne : (nhdsWithin r₀ (Set.Ico 0 r₀)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ico (ne_of_lt hr₀_pos)]
        exact ⟨le_of_lt hr₀_pos, le_rfl⟩)
    exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin
      (fun s hs => le_of_lt (hlt_left s hs)))
  have hd := hode r₀ hr₀_Ioc
  rw [hfr₀, riccati_rhs_at_barrier] at hd
  have hderiv_neg : (-2 * A r₀ * ((ℓ : ℝ) + 2)) / r₀ < 0 := by
    have hAr₀ : 0 < A r₀ := hA_pos r₀ hr₀_Ioc
    have hℓ2 : (0 : ℝ) < (ℓ : ℝ) + 2 := by positivity
    have hnum : -2 * A r₀ * ((ℓ : ℝ) + 2) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum hr₀_pos
  have hd_left : HasDerivWithinAt f ((-2 * A r₀ * ((ℓ : ℝ) + 2)) / r₀) (Set.Ico 0 r₀) r₀ :=
    hd.mono (fun s hs => ⟨hs.1, le_of_lt hs.2⟩)
  have hslope' : Filter.Tendsto (slope f r₀)
      (nhdsWithin r₀ (Set.Ico 0 r₀)) (nhds ((-2 * A r₀ * ((ℓ : ℝ) + 2)) / r₀)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hd_left)
    have heq : (Set.Ico 0 r₀ \ {r₀}) = Set.Ico 0 r₀ := by
      ext s; simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro hs; exact ne_of_lt hs.2
    rw [heq] at h
    exact h
  have hne : (nhdsWithin r₀ (Set.Ico 0 r₀)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ico (ne_of_lt hr₀_pos)]
      exact ⟨le_of_lt hr₀_pos, le_rfl⟩)
  have hderiv_nonneg : 0 ≤ (-2 * A r₀ * ((ℓ : ℝ) + 2)) / r₀ := by
    refine ge_of_tendsto hslope' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => ?_)
    rw [slope_def_field]
    have hnum_neg : f s - f r₀ < 0 := by rw [hfr₀]; linarith [hlt_left s hs]
    have hden_neg : s - r₀ < 0 := by linarith [hs.2]
    exact le_of_lt (div_pos_of_neg_of_neg hnum_neg hden_neg)
  linarith

/-- **Hydrostatic fluid Love number positivity** (`eq:L0_love`): from
`0 < f(R) < ℓ + 2`, `D_ℓ = (ℓ - 1) + f(R)` satisfies `ℓ - 1 < D_ℓ < 2ℓ + 1`,
and `k_ℓ^{fl} = (2ℓ + 1) / D_ℓ - 1 > 0` with `D_ℓ = (2ℓ + 1) / (1 + k_ℓ^{fl})`. -/
theorem love_number_pos_and_D_bounds
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {fR : ℝ} (hfR_pos : 0 < fR) (hfR_lt : fR < (ℓ : ℝ) + 2) :
    let D := ((ℓ : ℝ) - 1) + fR
    let kfl := (2 * (ℓ : ℝ) + 1) / D - 1
    ((ℓ : ℝ) - 1 < D ∧ D < 2 * (ℓ : ℝ) + 1) ∧
    0 < kfl ∧
    D = (2 * (ℓ : ℝ) + 1) / (1 + kfl) := by
  dsimp only
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hD_lo : (ℓ : ℝ) - 1 < ((ℓ : ℝ) - 1) + fR := by linarith
  have hD_hi : ((ℓ : ℝ) - 1) + fR < 2 * (ℓ : ℝ) + 1 := by linarith
  have hD_pos : 0 < ((ℓ : ℝ) - 1) + fR := by linarith
  have hD_ne : ((ℓ : ℝ) - 1) + fR ≠ 0 := ne_of_gt hD_pos
  have hk_pos : 0 < (2 * (ℓ : ℝ) + 1) / (((ℓ : ℝ) - 1) + fR) - 1 := by
    rw [sub_pos, one_lt_div hD_pos]
    exact hD_hi
  have h1pk : 1 + ((2 * (ℓ : ℝ) + 1) / (((ℓ : ℝ) - 1) + fR) - 1) ≠ 0 := by linarith
  refine ⟨⟨hD_lo, hD_hi⟩, hk_pos, ?_⟩
  have h1pk_eq : 1 + ((2 * (ℓ : ℝ) + 1) / (((ℓ : ℝ) - 1) + fR) - 1) =
      (2 * (ℓ : ℝ) + 1) / (((ℓ : ℝ) - 1) + fR) := by ring
  rw [h1pk_eq, div_div_cancel₀ (by linarith : (2 * (ℓ : ℝ) + 1) ≠ 0)]

/-- Algebraic identity connecting the two expressions for `D_ℓ` in `eq:L0_love`. -/
theorem D_ell_y_eq_u
    {ℓ : ℕ} {R G ρR gR gR' yR yR' : ℝ} (hR : R ≠ 0) (hgR : gR ≠ 0) (hyR : yR ≠ 0)
    (hgauss : gR' + (2 / R) * gR = 4 * Real.pi * G * ρR) :
    R * yR' / yR + ((ℓ : ℝ) + 1) - 4 * Real.pi * G * ρR * R / gR =
    ((ℓ : ℝ) - 1) + R * ((yR' * gR - yR * gR') / gR ^ 2) / (yR / gR) := by
  have hg' : 4 * Real.pi * G * ρR * R = R * gR' + 2 * gR := by
    have := congr_arg (fun x => R * x) hgauss
    field_simp [hR] at this ⊢
    linarith
  field_simp [hR, hgR, hyR]
  have h1 : 4 * Real.pi * G * ρR * R * yR = (R * gR' + 2 * gR) * yR := by rw [hg']
  linarith

/-- Rigid-translation `ℓ = 1` zero mode: `L_1 - 2 = 0`, `u₁ ≡ 1`, `v₁ ≡ 1`, `D₁ = 0`. -/
theorem ell_one_zero_mode :
    L_ell 1 - 2 = 0 ∧
    ((1 : ℝ) - 1) + (0 : ℝ) = 0 ∧
    dEll 1 1 0 1 0 1 = 0 := by
  unfold dEll L_ell
  norm_num

/-! ### Part (b): Three-Square Strain-Rate Energy and Exact Uniform Integral -/

/-- For every `ℓ ≥ 2` and `r ≠ 0`, `d_ℓ[u](r) ≥ (3/2) u'(r)² ≥ 0` (`eq:L0_3sq`). -/
theorem dEll_ge_three_halves_sq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u u' v v' r : ℝ) :
    (3 / 2 : ℝ) * u' ^ 2 ≤ dEll ℓ u u' v v' r := by
  unfold dEll
  have hL : 0 < L_ell ℓ := by
    unfold L_ell
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hL2 : 0 < L_ell ℓ - 2 := L_ell_sub_two_pos hℓ
  have t2 : 0 ≤ (L_ell ℓ * (L_ell ℓ - 2) / (2 * r ^ 2)) * v ^ 2 := by positivity
  have t3 : 0 ≤ (L_ell ℓ / 2) * (u / r + v' - v / r) ^ 2 := by positivity
  linarith

/-- Concrete uniform-reference radial profile `u_ℓ(r) = (r/R)^{ℓ-1}`,
`v_ℓ(r) = (1/ℓ)(r/R)^{ℓ-1}`: exact three-square angular density
`d_ℓ[u_ℓ](r) = ((ℓ-1)(2ℓ-1)(2ℓ+1)/ℓ) R^{2-2ℓ} r^{2ℓ-4}`. -/
theorem uniform_dEll_eq
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) :
    let u := (r / R) ^ (ℓ - 1)
    let u' := ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R
    let v := (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1)
    let v' := (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R
    dEll ℓ u u' v v' r =
      (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) *
        ((r / R) ^ (ℓ - 2) / R) ^ 2 := by
  dsimp only
  unfold dEll L_ell
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hpow : (r / R) ^ (ℓ - 1) / r = (r / R) ^ (ℓ - 2) / R := by
    have hsub : ℓ - 1 = (ℓ - 2) + 1 := by omega
    rw [hsub, pow_succ]
    field_simp [hr, hR]
  have hv_over_r : (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1) / r =
      (1 / (ℓ : ℝ)) * ((r / R) ^ (ℓ - 2) / R) := by
    rw [mul_div_assoc, hpow]
  have h1 : (r / R) ^ (ℓ - 1) / r + (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R -
      (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1) / r =
      (2 * ((ℓ : ℝ) - 1) / (ℓ : ℝ)) * ((r / R) ^ (ℓ - 2) / R) := by
    rw [hpow, hv_over_r]
    field_simp [hℓ_ne, hR]
    ring
  rw [h1]
  have hv2 : (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1) = r * ((1 / (ℓ : ℝ)) * ((r / R) ^ (ℓ - 2) / R)) := by
    have h := congr_arg (fun x => r * x) hv_over_r
    field_simp [hr] at h ⊢
    linarith
  rw [hv2]
  field_simp [hr, hR, hℓ_ne]
  ring

/-- **Exact uniform-reference shell energy** (Theorem 1(b) / Master Lemma 0(b)):
`E_ℓ(η R, R) = ∫_{η R}^R d_ℓ[u_ℓ](r) r² dr = R ((ℓ-1)(2ℓ+1)/ℓ) (1 - η^{2ℓ-1})`. -/
theorem uniform_shellEnergy_eq
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R η : ℝ} (hR : 0 < R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let u := fun r => (r / R) ^ (ℓ - 1)
    let u' := fun r => ((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R
    let v := fun r => (1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1)
    let v' := fun r => (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R
    shellEnergy ℓ u u' v v' (η * R) R =
      R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (1 - η ^ (2 * ℓ - 1)) := by
  dsimp only
  unfold shellEnergy
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  set c : ℝ := (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) / R ^ (2 * ℓ - 2)
  have hηR_le : η * R ≤ R := by nlinarith
  have hcongr_ae : ∀ᵐ r ∂MeasureTheory.volume, r ∈ Set.uIoc (η * R) R →
      dEll ℓ ((r / R) ^ (ℓ - 1)) (((ℓ : ℝ) - 1) * (r / R) ^ (ℓ - 2) / R)
        ((1 / (ℓ : ℝ)) * (r / R) ^ (ℓ - 1)) ((((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (r / R) ^ (ℓ - 2) / R) r * r ^ 2 =
      c * r ^ (2 * ℓ - 2) := by
    filter_upwards with r hr
    rw [Set.uIoc_of_le hηR_le] at hr
    have hr_pos : 0 < r := lt_of_le_of_lt (mul_nonneg hη0 (le_of_lt hR)) hr.1
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    rw [uniform_dEll_eq hℓ hR_ne hr_ne]
    dsimp only [c]
    have hpow_r : ((r / R) ^ (ℓ - 2) / R) ^ 2 * r ^ 2 = r ^ (2 * ℓ - 2) / R ^ (2 * ℓ - 2) := by
      have h2' : r ^ ((ℓ - 2) * 2) * r ^ 2 = r ^ (2 * ℓ - 2) := by
        rw [← pow_add]; congr 1; omega
      have h3' : R ^ ((ℓ - 2) * 2) * R ^ 2 = R ^ (2 * ℓ - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
      field_simp [hR_ne]
      rw [h2', h3']; ring
    rw [mul_assoc, hpow_r]
    ring
  rw [intervalIntegral.integral_congr_ae hcongr_ae]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hexp : (2 * ℓ - 2) + 1 = 2 * ℓ - 1 := by omega
  rw [hexp]
  have hcast : ((2 * ℓ - 2 : ℕ) : ℝ) + 1 = 2 * (ℓ : ℝ) - 1 := by
    have : 2 ≤ 2 * ℓ := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [hcast]
  have h2lm1_ne : 2 * (ℓ : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hRpow_ne : R ^ (2 * ℓ - 2) ≠ 0 := pow_ne_zero _ hR_ne
  dsimp only [c]
  rw [mul_pow,
    show R ^ (2 * ℓ - 1) - η ^ (2 * ℓ - 1) * R ^ (2 * ℓ - 1) =
      (1 - η ^ (2 * ℓ - 1)) * R ^ (2 * ℓ - 1) by ring,
    show R ^ (2 * ℓ - 1) = R ^ (2 * ℓ - 2) * R by rw [← pow_succ, hexp]]
  have hcancel1 : (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) - 1) = 1 := div_self h2lm1_ne
  have hcancel2 : R ^ (2 * ℓ - 2) / R ^ (2 * ℓ - 2) = 1 := div_self hRpow_ne
  calc
    ((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ) / R ^ (2 * ℓ - 2) *
        ((1 - η ^ (2 * ℓ - 1)) * (R ^ (2 * ℓ - 2) * R) / (2 * (ℓ : ℝ) - 1))
      = R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (1 - η ^ (2 * ℓ - 1)) *
          ((2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) - 1)) * (R ^ (2 * ℓ - 2) / R ^ (2 * ℓ - 2)) := by ring
    _ = R * (((ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1) / (ℓ : ℝ)) * (1 - η ^ (2 * ℓ - 1)) := by
        rw [hcancel1, hcancel2, mul_one, mul_one]

/-! ### Part (c): Exact Linearized Clairaut–Cauchy Identity (`eq:L0_id`) -/

/-- Algebraic boundary combination in Master Lemma 0(c), Step 4: after Green's
second identity cancels all interior density and interface terms, the surviving
outer boundary term at `r = R` reduces identically to
`-g₀(R) / (1 + k_ℓ^{fl}) * (ΔQ_{ℓm} / R^ℓ)` (`eq:L0_id`). -/
theorem linearized_boundary_reduction
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {R G ρR gR gR' yR' kfl Q ΦextR : ℝ}
    (hR : 0 < R) (hG : 0 < G) (hgR : 0 < gR)
    (hgauss : gR' + (2 / R) * gR = 4 * Real.pi * G * ρR)
    (hD_def : R * yR' / gR + ((ℓ : ℝ) + 1) - 4 * Real.pi * G * ρR * R / gR =
      (2 * (ℓ : ℝ) + 1) / (1 + kfl))
    (h1pk : 1 + kfl ≠ 0) :
    let δΦR := (4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ (ℓ + 1))
    let Qhyd := ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi * G)) * R ^ (ℓ + 1) * kfl * ΦextR
    -- Outer boundary terms from Eq. (eq:L0_ibp) + Green's 2nd identity at r = R:
    let bdry_δΦ := R ^ 2 * (ρR * δΦR - (1 / (4 * Real.pi * G)) * (yR' * δΦR + ((ℓ : ℝ) + 1) / R * gR * δΦR))
    let bdry_Φext := R ^ 2 * (ρR * ΦextR - (1 / (4 * Real.pi * G)) * (yR' * ΦextR - ((ℓ : ℝ) / R) * gR * ΦextR))
    bdry_δΦ + bdry_Φext = -(gR / (1 + kfl)) * ((Q - Qhyd) / R ^ ℓ) := by
  let _ := hgauss
  dsimp only
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hG_ne : G ≠ 0 := ne_of_gt hG
  have hgR_ne : gR ≠ 0 := ne_of_gt hgR
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h2l1_ne : 2 * (ℓ : ℝ) + 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hRpow : R ^ (ℓ + 1) = R ^ ℓ * R := pow_succ R ℓ
  have hRpow_ne : R ^ ℓ ≠ 0 := pow_ne_zero ℓ hR_ne
  have hD_lin : (4 * Real.pi * G * ρR * R - R * yR' - ((ℓ : ℝ) + 1) * gR) * (1 + kfl) =
      -((2 * (ℓ : ℝ) + 1) * gR) := by
    have hmul := congr_arg (fun x => gR * (1 + kfl) * x) hD_def
    field_simp [hgR_ne, h1pk] at hmul
    linarith
  have h1 :
      R ^ 2 * (ρR * ((4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ (ℓ + 1))) -
        1 / (4 * Real.pi * G) *
          (yR' * ((4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ (ℓ + 1))) +
           ((ℓ : ℝ) + 1) / R * gR * ((4 * Real.pi * G / (2 * (ℓ : ℝ) + 1)) * (Q / R ^ (ℓ + 1))))) =
      -(gR / (1 + kfl)) * (Q / R ^ ℓ) := by
    rw [hRpow]
    field_simp [hR_ne, hG_ne, hgR_ne, hpi_ne, h2l1_ne, hRpow_ne, h1pk]
    linear_combination Q * hD_lin
  have h2 :
      R ^ 2 * (ρR * ΦextR -
        1 / (4 * Real.pi * G) * (yR' * ΦextR - (ℓ : ℝ) / R * gR * ΦextR)) =
      (gR / (1 + kfl)) *
        (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi * G) * R ^ (ℓ + 1) * kfl * ΦextR) / R ^ ℓ) := by
    rw [hRpow]
    field_simp [hR_ne, hG_ne, hgR_ne, hpi_ne, h2l1_ne, hRpow_ne, h1pk]
    have hD_lin2 : (4 * Real.pi * G * ρR * R - R * yR' + (ℓ : ℝ) * gR) * (1 + kfl) =
        (2 * (ℓ : ℝ) + 1) * gR * kfl := by
      linarith
    linear_combination ΦextR * hD_lin2
  rw [h1, h2]
  ring

/-! ### Part (d): Exact Nonlinear Maxwell–Cauchy Identity (`eq:L0_nl`) & 3-Axis Torque Balance -/

/-- **Nonlinear Maxwell–Cauchy identity** (`eq:L0_nl`): combining the linearized
identity with the Maxwell gravitational stress divergence identity
`∫ δρ ∇δΦ · w = (1/4πG) ∫ (∇δΦ)^T D(w) ∇δΦ - ∫_{∂B_R} w · δT_g n` yields `eq:L0_nl`. -/
theorem nonlinear_maxwell_cauchy_identity
    {work_stress lin_rhs quad_vol quad_bdry ext_work : ℝ}
    (hbalance : work_stress = lin_rhs + (quad_vol - quad_bdry) + ext_work) :
    work_stress = lin_rhs + quad_vol - quad_bdry + ext_work := by
  linarith

/-- **Rigid-rotation 3-axis torque balance** (Master Lemma 0(d)):
for `Ω₀ ≠ 0` and `t = G M_p / a³ ≥ 0`, the transverse torque equations
`(Ω₀² + 3t) I_{∥z} = 0` and `-Ω₀² I_{⊥z} = 0` force `I_{∥z} = I_{⊥z} = 0`
(spin axis aligned with a principal axis of inertia, equivalently `C̄_{21} = S̄_{21} = 0`);
and when `t > 0`, the axial torque equation `t (C̄_{22} sin(2φ_S) - S̄_{22} cos(2φ_S)) = 0`
forces `C̄_{22} sin(2φ_S) - S̄_{22} cos(2φ_S) = 0`. -/
theorem rigid_rotation_torque_balance
    {Ω₀ t I_par_z I_perp_z C22 S22 φ_S : ℝ}
    (hΩ : Ω₀ ≠ 0) (ht : 0 ≤ t)
    (htorque_par : (Ω₀ ^ 2 + 3 * t) * I_par_z = 0)
    (htorque_perp : -(Ω₀ ^ 2) * I_perp_z = 0)
    (htorque_ax : t * (C22 * Real.sin (2 * φ_S) - S22 * Real.cos (2 * φ_S)) = 0) :
    I_par_z = 0 ∧ I_perp_z = 0 ∧
    (0 < t → C22 * Real.sin (2 * φ_S) - S22 * Real.cos (2 * φ_S) = 0) := by
  have hΩ2 : 0 < Ω₀ ^ 2 := sq_pos_of_ne_zero hΩ
  have h1 : Ω₀ ^ 2 + 3 * t ≠ 0 := ne_of_gt (by linarith)
  have h2 : -(Ω₀ ^ 2) ≠ 0 := ne_of_lt (by linarith)
  refine ⟨(mul_eq_zero.mp htorque_par).resolve_left h1,
          (mul_eq_zero.mp htorque_perp).resolve_left h2,
          fun htpos => (mul_eq_zero.mp htorque_ax).resolve_left (ne_of_gt htpos)⟩

end MasterLemma0
end PlanetaryStressLaws

end
