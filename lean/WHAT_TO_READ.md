# Reading guide

Theorem numbers as in version 1 of the paper, *A Planet's Gravity Field Sets an Exact Floor for the Stress Inside It, Whatever Its Material Law*.

## Where to start

Read [`RegistryChallenge.lean`](RegistryChallenge.lean): it holds every definition and all 48 compared statements in one file. [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) puts each statement beside the printed claim, section, equation label, and scope note.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Files

- [`PlanetaryStressLaws/Defs/Basic.lean`](PlanetaryStressLaws/Defs/Basic.lean): all definitions used by the compared statements (`SymTraceless3`, Frobenius/von Mises/Tresca/operator norms, `L_ell`, geodesy conversions, `dEll`, `shellEnergy`, `P_poly`, `RefPlanet`, `W0_min`, `W0_twozone`).
- [`PlanetaryStressLaws/Paper/Statements.lean`](PlanetaryStressLaws/Paper/Statements.lean): all 48 compared theorem statements.
- [`RegistryChallenge.lean`](RegistryChallenge.lean): self-contained challenge file depending only on Mathlib with all definitions and the 48 statements (with open proof bodies).
- [`RegistrySolution.lean`](RegistrySolution.lean): solution entry point importing `PlanetaryStressLaws`.
- [`PlanetaryStressLaws/Witnesses.lean`](PlanetaryStressLaws/Witnesses.lean): compiled non-vacuous witnesses (`unitUniformPlanet`, `uniform_ell2_love_number_witness`, `uniform_sphere_moi_witness`) confirming that the reference-planet, Riccati/Love-number, and moment-of-inertia hypotheses are jointly satisfiable on concrete planetary profiles.
- [`PlanetaryStressLaws/Proofs/Lemma1_StressDuals.lean`](PlanetaryStressLaws/Proofs/Lemma1_StressDuals.lean): Lemma 1(i)–(ii), including a self-contained proof of the `3 × 3` real symmetric von Neumann trace inequality and explicit attaining stress tensors.
- [`PlanetaryStressLaws/Proofs/MasterLemma0_Clairaut.lean`](PlanetaryStressLaws/Proofs/MasterLemma0_Clairaut.lean): Master Lemma 0(a)–(d): derivative jump cancellation, jump-free Sturm–Liouville ODE, Robin form positivity, Riccati barrier `f(r) < ℓ + 2` and `k_ℓ^{fl} > 0`, `ℓ = 1` zero mode, three-square density lower bound, uniform shell energy, linearized boundary reduction, and rigid-rotation torque balance.
- [`PlanetaryStressLaws/Proofs/Theorem1_StressFloors.lean`](PlanetaryStressLaws/Proofs/Theorem1_StressFloors.lean): Theorem 1(a)–(d): Gram–Schur law, SPD Gram matrix, diagonalized shell floor, uniform-shell geodesy law, quadrupole recovery, Wronskian boundary value, monotone `A(R⁻) ≤ 3` and surface shear nonvanishing, equality rigidity, Ricci fallback, exact `L^∞` von Mises/Tresca peak bounds, and fixed-reference shell-thickness no-go.
- [`PlanetaryStressLaws/Proofs/Theorem2_TopographyTradeoff.lean`](PlanetaryStressLaws/Proofs/Theorem2_TopographyTradeoff.lean): Theorem 2(a)–(c) and Appendix A: adjoint-buoyancy trade-off, uncompensated support, power-law shell energy `E_ℓ[u_p]`, uniform `L²` and `L^∞` zero-geoid floors and strict positivity, general stratified `q' > 1` positivity, combined-mode angular `L¹` bound, sharp `L¹` strict infeasibility, and Appendix A outer traction balance and vanishing stress for budgets `B > H`.
- [`PlanetaryStressLaws/Proofs/Theorem3_DepthAndIdealBody.lean`](PlanetaryStressLaws/Proofs/Theorem3_DepthAndIdealBody.lean): Theorem 3(a)–(b): kinematic `L²` Bessel floor, uniform burial energy scaling, mechanical burial amplification, strength-limited depth ceiling, joint support incompatibility, direct unconditional proof of the 3D ray-moment bounds (via Chebyshev's integral inequality and bathtub rearrangement, without assuming Choquet's theorem), sharpened `3/(ℓ+3)` monotone multipole ceiling, and monotone peak-density dual.
- [`PlanetaryStressLaws/Proofs/Theorem4_SelfEnergyVirial.lean`](PlanetaryStressLaws/Proofs/Theorem4_SelfEnergyVirial.lean): Theorem 4(a)–(c): Brillouin-sphere `(2ℓ+1)` self-energy splitting, direct unconditional KKT variational proofs of both regimes of the universal `MoI` lower bound and the two-zone core-mantle sharpening, `R`-cancellation and oblate conservativeness, virial mean-pressure enclosure, and synchronous degree-2 equatorial tidal virial bound.
- [`PlanetaryStressLaws/Proofs/Theorem5_NonlinearResidual.lean`](PlanetaryStressLaws/Proofs/Theorem5_NonlinearResidual.lean): Theorem 5(a)–(b): pointwise `3 × 3` symmetric operator-norm quadratic bound, conditional nonlinear residual enclosure, core-vs-shell `L²` and `L^∞` allocation, and uniform-reference geometric core capacity fractions.

## How the statements compare with the paper

This formalization declares zero custom Lean axioms; every theorem depends only on Lean's three standard axioms.

**Unconditionally proved results (no external PDE or potential-theory identity assumed):**
- **Lemma 1(i)–(ii):** full matrix-norm equivalence, witnesses, `3 × 3` von Neumann trace inequality, and exact von Mises and Tresca dual norms.
- **Master Lemma 0(a)–(b):** jump cancellation, Sturm–Liouville reduction, strict positivity of the transformed ground-state Robin form (for every continuous nonzero `u` on `[0, R]`, including `u(R) = 0`), Riccati upper barrier `f(r) < ℓ + 2` and `k_ℓ^{fl} > 0` for layered piecewise-`C¹` profiles (given any continuous left-differentiable Riccati solution on `[0, R]` with `f(0) = ℓ - 1`, `f(R) > 0`, and left-limit `A > 0`), `ℓ = 1` zero mode, three-square density lower bound (`r > 0`), and uniform-reference shell energy.
- **Theorem 1(a)–(d):** Gram–Schur law, SPD under linear independence, diagonalized shell floor, uniform-shell geodesy law, quadrupole recovery, Wronskian boundary value, monotone `A(R⁻) ≤ 3`, equality rigidity for finite orthogonal families (`Fin n`), exact `L^∞` von Mises and Tresca peak bounds, and fixed-reference shell-thickness no-go (covering all degrees `ℓ ≥ 2` including `d(0) = 0` and layered piecewise-`C¹` profiles).
- **Theorem 2(c) & Appendix A:** exact power-law shell energy `E_ℓ[u_p]`, uniform `L²` and `L^∞` zero-geoid floors and strict positivity, general stratified `q' > 1` asymptotic positivity, combined-mode angular `L¹` bound, sharp `L¹` strict infeasibility (`H < ∫ |δρ| r² dr`) for arbitrary `L¹((0, R); r² dr)` density anomalies, and vanishing stress for any `L¹` budget `B > H`.
- **Theorem 3(a)–(b):** kinematic Bessel floor, uniform burial energy scaling, mechanical burial amplification, depth ceiling, both 3D ray-moment inequalities (proved directly by Chebyshev and bathtub rearrangement without an external Choquet axiom), sharpened `3/(ℓ+3)` multipole ceiling, and monotone peak-density dual (`ℓ ≥ 1`, `m ≥ 0`).
- **Theorem 4(b)–(c):** both regimes of the sharp `MoI` lower bound and the two-zone core-mantle lower bound (proved directly by KKT variational optimality), `R`-cancellation and oblate conservativeness, and synchronous degree-2 equatorial tidal virial bound.
- **Theorem 5(a)–(b):** pointwise `3 × 3` symmetric operator-norm quadratic bound, core-vs-shell `L²` and `L^∞` allocation, and uniform-reference geometric core capacity fractions.

**Classical continuum-mechanics, ODE, and 3D potential-theory identities taken as explicit hypotheses:**
Where the paper invokes 3D vector-calculus, spherical-harmonic, ODE existence, or PDE continuum-mechanics steps (rather than proving 3D Sobolev PDE theory from scratch), those identities enter as explicit hypotheses of the corresponding statements:
- **3D Cauchy equilibrium, poloidal integration by parts, Green's second identity, and Maxwell gravitational stress divergence:** the outer boundary pairing identity and fluid Love-number boundary relation (`R y'(R⁻)/g₀(R) + (ℓ + 1) - 4π G ρ₀(R⁻) R / g₀(R) = (2ℓ + 1) / (1 + k_ℓ^{fl})`) entering Master Lemma 0(c); the three rigid-rotation torque equations entering Master Lemma 0(d); the adjoint-buoyancy identity and multipole split entering Theorem 2(a)–(b); the Appendix A Step 4 outer traction identity; tangential fluid equilibrium (`δp_R = ρ_R δΦ_R`) and zero outer pressure perturbation (`δp_R = 0`) entering Theorem 3(a)(3); and the nonlinear Maxwell–Cauchy identity and orthogonal Dirichlet energy bound on `(1 / (4π G)) ∫ |∇δΦ|²` entering Theorem 5(a) (from which Lean proves the residual bound `eq:T5_res` directly via `theorem_5_a_quadForm_opNorm`).
- **Clairaut ODE existence, regularity, and boundary positivity:** the piecewise integration by parts transforming `Q_ℓ^{Robin}[g₀ u]` into the transformed Robin form; the integrated Sturm–Liouville energy identity entering `master_lemma_0_a_u_deriv_pos`; existence, continuity, `f(0) = ℓ - 1`, and `f(R) > 0` for the left-differentiable Riccati solution `f` in Master Lemma 0(a) (and `0 < f(R) < ℓ + 2` in `theorem_1_c_monotone_nonattainment`, where the upper bound is proved for layered profiles by `master_lemma_0_a_love_number_pos` and `f(R) > 0` is taken as a hypothesis); `u'(R) > 0`, `v(R) > 0`, and `E > 0` in `theorem_1_c_ricci_fallback`; the boundary-layer trial-field scaling estimates in the stratified part of Theorem 2(c); and the two-scale budget/stress estimates in Appendix A.
- **3D orthogonal potential splitting and scalar virial identity:** the exterior/interior orthogonal gravitational self-energy decomposition entering Theorem 4(a) and the scalar virial identity `3 ∫ p = W - 2 T_rot - W_tide` entering Theorem 4(c).
- **Classical spherical-harmonic normalization and Gauss's law:** the modal inner-product representation connecting 3D density/stress fields to their radial modal moments in Theorems 1(b), 3(a), 3(b), and 4(b). Countable infinite mode sets in `theorem_1_c_equality_rigidity` are not formalized (only finite orthogonal families `Fin n`).

**Default values.** In Lean, division by zero, square roots of negative reals, and non-convergent real integrals evaluate to `0`. Every compared statement includes explicit positivity, nonnegativity, or integrability hypotheses (`R > 0`, `G > 0`, `ρ > 0`, `E_u ≥ 0`, `0 < MoI < 2/3`, `IntervalIntegrable` / `Integrable`, etc.) excluding degenerate default evaluations on the compared quantities.

## Not formalized

- **3D Sobolev / PDE existence and vector-calculus derivations:** weak-form existence of Clairaut ODE solutions, 3D spherical-harmonic orthogonality, divergence-theorem / Green's-second-identity reductions from 3D Cauchy equilibrium, and the Green's-function mollification constructing the near-optimal sequence in Theorem 1(c) and the two-scale stress tensor in Appendix A.
- **Outside the theorems:** Solar System planetary tables and numerical evaluations (Section 10, Tables 1–4, Appendix B), direct 3D finite-element / numerical consistency tests, figures, and Section 11 discussion.

## Checks

- `lake build PlanetaryStressLaws RegistryChallenge RegistrySolution` compiles with zero errors and zero warnings outside the intentional open proofs in `RegistryChallenge.lean`.
- `lake env lean PrintAxioms.lean` confirms all 48 compared statements depend only on Lean's three standard axioms (zero custom axioms, zero `sorry`).
- Comparator checks that the 48 proved theorems in `RegistrySolution` match the declarations stated in `RegistryChallenge.lean` (`comparator.json`), and `nanoda` independently verifies the exported proof terms.
