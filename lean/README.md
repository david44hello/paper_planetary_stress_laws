<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given explicit continuum-mechanics and potential-theory hypotheses (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check in Lean's own kernel | passed |
| nanoda | an independent proof checker | passed |
| Comparator | the 48 proved theorems are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_planetary_stress_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization — A Planet's Gravity Field Sets an Exact Floor for the Stress Inside It, Whatever Its Material Law

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_planetary_stress_laws).

## What is proved

This Lean 4 (`v4.37.1`) package formalizes Lemma 1, Master Lemma 0, Theorems 1–5, and Appendix A in 48 compared statements collected in [`PlanetaryStressLaws/Paper/Statements.lean`](PlanetaryStressLaws/Paper/Statements.lean) and mirrored in [`RegistryChallenge.lean`](RegistryChallenge.lean).

- **Lemma 1** (Section 3.3, unconditional): exact von Mises–Tresca equivalence with explicit uniaxial and pure-shear equality witnesses, and exact dual norms `√(2/3) ‖D‖_F` and `2 ‖D‖_op` proved via a self-contained `3 × 3` real symmetric von Neumann trace inequality.
- **Master Lemma 0** (Section 4): exact derivative jump cancellation across internal density discontinuities, reduction to the jump-free Sturm–Liouville ODE, ground-state Robin form positivity, radial derivative positivity, Riccati upper barrier `f(r) < ℓ + 2` and strict fluid Love number positivity `k_ℓ^{fl} > 0`, `ℓ = 1` rigid-translation zero mode, three-square strain-rate density lower bound, exact uniform-reference shell energy `E_ℓ(η R, R)`, linearized outer boundary reduction, and rigid-rotation 3-axis torque balance.
- **Theorem 1** (Section 5): Hilbert-space Gram–Schur stress floor and SPD Gram matrix under linear independence; diagonalized spherical-shell `L²` floor, closed-form uniform-shell geodesy law, and quadrupole recovery `(2/5) ρ̄ g_s R |ΔJ₂|`; Wronskian boundary value, monotone-density non-attainment (`A(R⁻) ≤ 3` and strictly nonzero surface shear factor), Cauchy–Schwarz equality rigidity for finite orthogonal families, and Ricci surface-stress fallback; exact `L^∞` von Mises and Tresca peak stress bounds and fixed-reference shell-thickness no-go (`C₀ / (R - r_c)` divergence and strictly positive minimum thickness, covering all degrees `ℓ ≥ 2` and layered piecewise-`C¹` profiles).
- **Theorem 2 & Appendix A** (Section 6 & Appendix A): adjoint-buoyancy convex dual trade-off inequality and uncompensated topographic support; exact power-law shell energy `E_ℓ[u_p]`, uniform `L²` and `L^∞` zero-geoid floors with strict positivity for all `h ≠ 0`, general stratified `q' > 1` asymptotic positivity, combined-mode angular `L¹` bound `≤ √(4π)`, sharp `L¹` strict infeasibility (`ρ₀(R⁻) R² |h| < ∫ |δρ| r² dr`) for arbitrary `L¹((0, R); r² dr)` density anomalies, and Appendix A outer traction cancellation and vanishing stress at every budget `B > H`.
- **Theorem 3** (Section 7): kinematic `L²` Bessel density-support floor, uniform burial energy scaling `(R_a / R)^{2ℓ-1}`, mechanical burial amplification `(R / R_a)^{2ℓ+2}`, strength-limited depth ceiling, joint support incompatibility; direct unconditional proof of both 3D ray-moment inequalities (Chebyshev + bathtub rearrangement, without assuming Choquet's theorem), sharpened `3 / (ℓ + 3)` monotone multipole ceiling, and monotone peak-density dual.
- **Theorem 4** (Section 8): Brillouin-sphere `(2ℓ + 1)` self-energy splitting; direct unconditional KKT variational proofs of both regimes (`0 < MoI ≤ 2/5` and `2/5 < MoI < 2/3`) of the universal `MoI` lower bound, `R`-cancellation and oblate conservativeness, and the two-zone core-mantle sharpening; EOS-free virial mean-pressure enclosure and synchronous degree-2 equatorial tidal virial bound.
- **Theorem 5** (Section 9): pointwise `3 × 3` symmetric operator-norm quadratic bound, conditional nonlinear Maxwell–Cauchy residual bound and `L²` stress enclosure, core-vs-shell `L²` and `L^∞` allocation (including the fluid-mantle limit), and uniform-reference geometric core capacity fractions `η^{ℓ+1}`, `η^{(2ℓ-1)/2}`, and `η^{ℓ+1} / (η^{ℓ+1} + 1 - ξ^{ℓ+1})`.

Compiled non-vacuous witnesses in [`PlanetaryStressLaws/Witnesses.lean`](PlanetaryStressLaws/Witnesses.lean) confirm that the reference-planet, Riccati/Love-number, and moment-of-inertia hypotheses hold on concrete profiles.

## What is assumed

No custom Lean axioms are declared; every theorem depends only on Lean's three standard axioms.

Where the paper connects 3D continuum mechanics and potential theory to the radial, algebraic, or Hilbert-space identities proved here, those classical identities enter as explicit hypotheses of the corresponding statements (detailed in [`WHAT_TO_READ.md`](WHAT_TO_READ.md) and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv)):

- 3D Cauchy equilibrium, poloidal spherical-harmonic integration by parts, Green's second identity, and Maxwell gravitational stress divergence (entering Master Lemma 0(c)–(d) including the fluid Love-number boundary relation, Theorem 2(a)–(b), Appendix A outer traction identity, tangential fluid equilibrium and zero outer pressure perturbation in Theorem 3(a)(3), and the nonlinear Maxwell–Cauchy identity and orthogonal Dirichlet energy bound in Theorem 5(a), from which Lean proves the residual upper bound directly);
- Clairaut ODE existence, regularity, and boundary positivity: piecewise integration by parts yielding the transformed Robin form, the integrated Sturm–Liouville energy identity in `master_lemma_0_a_u_deriv_pos`, existence, continuity, `f(0) = ℓ - 1`, and `f(R) > 0` for the left-differentiable Riccati solution `f` in Master Lemma 0(a) (and `0 < f(R) < ℓ + 2` in `theorem_1_c_monotone_nonattainment`, `u'(R) > 0`, `v(R) > 0`, `E > 0` in `theorem_1_c_ricci_fallback`), and the trial-field scaling estimates in the stratified `q' > 1` part of Theorem 2(c) and the `B > H` construction of Appendix A;
- the 3D orthogonal Brillouin-sphere potential energy splitting entering Theorem 4(a) and the scalar virial identity entering Theorem 4(c);
- spherical-harmonic multipole orthogonality and Gauss's law connecting 3D fields to their radial modal moments in Theorems 1(b), 3(a)–(b), and 4(b).

## What is not formalized

- 3D Sobolev / PDE derivations of the continuum-mechanics, ODE, and potential-theory hypotheses listed above, countable infinite mode sets in `theorem_1_c_equality_rigidity` (only finite orthogonal families are formalized), and the explicit Green's-function mollification constructing near-optimal stress tensors in Theorem 1(c) and Appendix A.
- Solar System planetary applications, numerical evaluations, direct 3D finite-element consistency tests, figures, and tables (Section 10, Appendix B, Section 11).

[`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) lists every compared statement with its place in the paper, and [`WHAT_TO_READ.md`](WHAT_TO_READ.md) gives a complete reading guide.

## How to verify

Install [elan](https://github.com/leanprover/elan) (it selects the exact Lean version from `lean-toolchain`). Then run in this directory:

```bash
lake exe cache get && lake build PlanetaryStressLaws RegistryChallenge RegistrySolution && lake env lean PrintAxioms.lean
```

Expected: `Build completed successfully`, and then for each of the 48 statements its type and its axioms, which are only Lean's three standard axioms. `RegistryChallenge.lean` states the theorems without proofs, so the build reports `declaration uses 'sorry'` for that file and for no other. To compare the proved theorems with these statements, run `lake comparator` with `comparator.json`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation. See `LICENSE` in the top folder.
