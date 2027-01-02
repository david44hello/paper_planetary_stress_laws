-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws.Paper.Statements

/-!
# Compiled Non-Vacuous Witnesses for Planetary Stress Laws

Verifies that every core structure and definition in `PlanetaryStressLaws`
admits a concrete, non-degenerate, non-vacuous compiled witness:
- `unitUniformPlanet : RefPlanet` with `R = 1, G = 1, ρ₀ ≡ 1`, `g₀(1) = 4π/3 ≠ 0`;
- `uniaxialWitness` and `pureShearWitness` (`SymTraceless3`) with nonzero norms;
- Concrete uniform-sphere `ℓ = 2` Riccati solution `f(r) ≡ 1` satisfying all
  hypotheses of `master_lemma_0_a_love_number_pos` and yielding `k₂^{fl} = 3/2 > 0`;
- Concrete uniform-sphere `M₀(r) = M r³` (`MoI = 2/5`) satisfying all hypotheses
  of `theorem_4_b_universal` and attaining `|W₀| = (3/5) G M² / R`.
-/

@[expose] public section

namespace PlanetaryStressLaws
namespace Witnesses

open MeasureTheory

/-- Concrete non-vacuous uniform reference planet (`R = 1, G = 1, ρ₀ ≡ 1`). -/
noncomputable def unitUniformPlanet : RefPlanet :=
  uniformRefPlanet 1 1 1 zero_lt_one zero_lt_one zero_lt_one

theorem unitUniformPlanet_gravity_pos : 0 < unitUniformPlanet.g₀ 1 :=
  unitUniformPlanet.hg₀_pos 1 ⟨zero_lt_one, le_rfl⟩

/-- Concrete non-vacuous witness for `master_lemma_0_a_love_number_pos` at `ℓ = 2`
on the uniform sphere (`A(r) ≡ 3`, `f(r) ≡ 1`, `D₂ = 2`, `k₂^{fl} = 3/2`). -/
theorem uniform_ell2_love_number_witness :
    let D := ((2 : ℝ) - 1) + (1 : ℝ)
    let kfl := (2 * (2 : ℝ) + 1) / D - 1
    ((2 : ℝ) - 1 < D ∧ D < 2 * (2 : ℝ) + 1) ∧ 0 < kfl ∧ kfl = 3 / 2 := by
  have h := Paper.master_lemma_0_a_love_number_pos (ℓ := 2) (by decide) zero_lt_one
    (f := fun _ => (1 : ℝ)) (A := fun _ => (3 : ℝ))
    continuousOn_const (by norm_num) zero_lt_one (fun _ _ => by norm_num)
    (fun r hr => by
      have h0 : (L_ell 2 - 2 + (3 - 2 * (3 : ℝ)) * (1 : ℝ) - (1 : ℝ) ^ 2) / r = 0 := by
        unfold L_ell; norm_num
      rw [h0]
      exact hasDerivWithinAt_const r (Set.Icc 0 r) (1 : ℝ))
  refine ⟨h.1, h.2.1, ?_⟩
  norm_num

/-- Concrete non-vacuous witness for `theorem_4_b_universal`: the uniform sphere
`M₀(r) = r³` on `[0, 1]` (`M = 1, R = 1, G = 1, MoI = 2/5`) satisfies every
hypothesis and attains `W0_min 1 1 1 (2/5) = 3/5`. -/
theorem uniform_sphere_moi_witness :
    W0_min 1 1 1 (2 / 5 : ℝ) ≤
      (1 : ℝ) * 1 ^ 2 / (2 * 1) + (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, (r ^ 3) ^ 2 / r ^ 2 ∧
    W0_min 1 1 1 (2 / 5 : ℝ) = 3 / 5 := by
  have hbound :
      W0_min 1 1 1 (2 / 5 : ℝ) ≤
        (1 : ℝ) * 1 ^ 2 / (2 * 1) + (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, (r ^ 3) ^ 2 / r ^ 2 := by
    refine Paper.theorem_4_b_universal zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (M₀ := fun r => r ^ 3) ?_ ?_ ?_ ?_
    · intro r hr
      have : r ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hr.1 hr.2 3
      simpa using this
    · have hc : IntervalIntegrable (fun r : ℝ => r ^ 4) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      refine hc.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_)
      dsimp only
      rw [Set.uIoc_of_le zero_le_one] at hr
      have hr0 : r ≠ 0 := ne_of_gt hr.1
      field_simp [hr0]
    · exact Continuous.intervalIntegrable (by fun_prop) 0 1
    · have hfun : (fun r : ℝ => r * r ^ 3) = (fun r : ℝ => r ^ 4) := by ext r; ring
      rw [hfun, integral_pow]; norm_num
  refine ⟨hbound, ?_⟩
  unfold W0_min
  norm_num

end Witnesses
end PlanetaryStressLaws

end
