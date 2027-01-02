-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryStressLaws

/-!
Type checks and axiom printouts of all compared paper statements.
Each depends only on Lean's three standard axioms.
-/

#check @PlanetaryStressLaws.Paper.lemma_1_i
#print axioms PlanetaryStressLaws.Paper.lemma_1_i
#check @PlanetaryStressLaws.Paper.lemma_1_ii
#print axioms PlanetaryStressLaws.Paper.lemma_1_ii
#check @PlanetaryStressLaws.Paper.master_lemma_0_a_jump_cancellation
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_a_jump_cancellation
#check @PlanetaryStressLaws.Paper.master_lemma_0_a_sturm_liouville
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_a_sturm_liouville
#check @PlanetaryStressLaws.Paper.master_lemma_0_a_robin_pos
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_a_robin_pos
#check @PlanetaryStressLaws.Paper.master_lemma_0_a_u_deriv_pos
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_a_u_deriv_pos
#check @PlanetaryStressLaws.Paper.master_lemma_0_a_love_number_pos
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_a_love_number_pos
#check @PlanetaryStressLaws.Paper.master_lemma_0_a_ell_one_zero
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_a_ell_one_zero
#check @PlanetaryStressLaws.Paper.master_lemma_0_b_three_square_lb
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_b_three_square_lb
#check @PlanetaryStressLaws.Paper.master_lemma_0_b_uniform_energy
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_b_uniform_energy
#check @PlanetaryStressLaws.Paper.master_lemma_0_c_linearized_identity
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_c_linearized_identity
#check @PlanetaryStressLaws.Paper.master_lemma_0_d_nonlinear_and_torque
#print axioms PlanetaryStressLaws.Paper.master_lemma_0_d_nonlinear_and_torque
#check @PlanetaryStressLaws.Paper.theorem_1_a
#print axioms PlanetaryStressLaws.Paper.theorem_1_a
#check @PlanetaryStressLaws.Paper.theorem_1_b_shell
#print axioms PlanetaryStressLaws.Paper.theorem_1_b_shell
#check @PlanetaryStressLaws.Paper.theorem_1_b_uniform
#print axioms PlanetaryStressLaws.Paper.theorem_1_b_uniform
#check @PlanetaryStressLaws.Paper.theorem_1_b_quadrupole
#print axioms PlanetaryStressLaws.Paper.theorem_1_b_quadrupole
#check @PlanetaryStressLaws.Paper.theorem_1_c_wronskian
#print axioms PlanetaryStressLaws.Paper.theorem_1_c_wronskian
#check @PlanetaryStressLaws.Paper.theorem_1_c_monotone_nonattainment
#print axioms PlanetaryStressLaws.Paper.theorem_1_c_monotone_nonattainment
#check @PlanetaryStressLaws.Paper.theorem_1_c_equality_rigidity
#print axioms PlanetaryStressLaws.Paper.theorem_1_c_equality_rigidity
#check @PlanetaryStressLaws.Paper.theorem_1_c_ricci_fallback
#print axioms PlanetaryStressLaws.Paper.theorem_1_c_ricci_fallback
#check @PlanetaryStressLaws.Paper.theorem_1_d_peak_bounds
#print axioms PlanetaryStressLaws.Paper.theorem_1_d_peak_bounds
#check @PlanetaryStressLaws.Paper.theorem_1_d_shell_nogo
#print axioms PlanetaryStressLaws.Paper.theorem_1_d_shell_nogo
#check @PlanetaryStressLaws.Paper.theorem_2_a
#print axioms PlanetaryStressLaws.Paper.theorem_2_a
#check @PlanetaryStressLaws.Paper.theorem_2_b
#print axioms PlanetaryStressLaws.Paper.theorem_2_b
#check @PlanetaryStressLaws.Paper.theorem_2_c_power_law_energy
#print axioms PlanetaryStressLaws.Paper.theorem_2_c_power_law_energy
#check @PlanetaryStressLaws.Paper.theorem_2_c_uniform_zero_geoid
#print axioms PlanetaryStressLaws.Paper.theorem_2_c_uniform_zero_geoid
#check @PlanetaryStressLaws.Paper.theorem_2_c_stratified_pos
#print axioms PlanetaryStressLaws.Paper.theorem_2_c_stratified_pos
#check @PlanetaryStressLaws.Paper.theorem_2_c_combined_angular_L1
#print axioms PlanetaryStressLaws.Paper.theorem_2_c_combined_angular_L1
#check @PlanetaryStressLaws.Paper.theorem_2_c_L1_endpoint
#print axioms PlanetaryStressLaws.Paper.theorem_2_c_L1_endpoint
#check @PlanetaryStressLaws.Paper.appendix_A_outer_traction_and_zero_infimum
#print axioms PlanetaryStressLaws.Paper.appendix_A_outer_traction_and_zero_infimum
#check @PlanetaryStressLaws.Paper.theorem_3_a_kinematic
#print axioms PlanetaryStressLaws.Paper.theorem_3_a_kinematic
#check @PlanetaryStressLaws.Paper.theorem_3_a_burial_scaling
#print axioms PlanetaryStressLaws.Paper.theorem_3_a_burial_scaling
#check @PlanetaryStressLaws.Paper.theorem_3_a_mechanical_stress
#print axioms PlanetaryStressLaws.Paper.theorem_3_a_mechanical_stress
#check @PlanetaryStressLaws.Paper.theorem_3_a_mechanical_ceiling
#print axioms PlanetaryStressLaws.Paper.theorem_3_a_mechanical_ceiling
#check @PlanetaryStressLaws.Paper.theorem_3_a_incompatibility
#print axioms PlanetaryStressLaws.Paper.theorem_3_a_incompatibility
#check @PlanetaryStressLaws.Paper.theorem_3_b_ray_bounds
#print axioms PlanetaryStressLaws.Paper.theorem_3_b_ray_bounds
#check @PlanetaryStressLaws.Paper.theorem_3_b_monotone_ceiling
#print axioms PlanetaryStressLaws.Paper.theorem_3_b_monotone_ceiling
#check @PlanetaryStressLaws.Paper.theorem_3_b_peak_density_dual
#print axioms PlanetaryStressLaws.Paper.theorem_3_b_peak_density_dual
#check @PlanetaryStressLaws.Paper.theorem_4_a
#print axioms PlanetaryStressLaws.Paper.theorem_4_a
#check @PlanetaryStressLaws.Paper.theorem_4_b_universal
#print axioms PlanetaryStressLaws.Paper.theorem_4_b_universal
#check @PlanetaryStressLaws.Paper.theorem_4_b_R_cancel_oblate
#print axioms PlanetaryStressLaws.Paper.theorem_4_b_R_cancel_oblate
#check @PlanetaryStressLaws.Paper.theorem_4_b_twozone
#print axioms PlanetaryStressLaws.Paper.theorem_4_b_twozone
#check @PlanetaryStressLaws.Paper.theorem_4_c_virial
#print axioms PlanetaryStressLaws.Paper.theorem_4_c_virial
#check @PlanetaryStressLaws.Paper.theorem_4_c_synchronous_tidal
#print axioms PlanetaryStressLaws.Paper.theorem_4_c_synchronous_tidal
#check @PlanetaryStressLaws.Paper.theorem_5_a_quadForm_opNorm
#print axioms PlanetaryStressLaws.Paper.theorem_5_a_quadForm_opNorm
#check @PlanetaryStressLaws.Paper.theorem_5_a
#print axioms PlanetaryStressLaws.Paper.theorem_5_a
#check @PlanetaryStressLaws.Paper.theorem_5_b_allocation
#print axioms PlanetaryStressLaws.Paper.theorem_5_b_allocation
#check @PlanetaryStressLaws.Paper.theorem_5_b_capacity
#print axioms PlanetaryStressLaws.Paper.theorem_5_b_capacity
