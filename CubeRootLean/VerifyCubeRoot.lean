module

import Collision

-- Final statements in the full algorithm model.
#print Collision.Algorithm
#print Collision.Query
#print Collision.collisionSuccess
#check Collision.collision_tilde
#check Collision.collision_space_tilde
#check Collision.collision_space_exponent
#print axioms Collision.collision_space_exponent
#check Collision.collision_optimal_space
#check Collision.collision_success_estimate
#check Collision.collision_tradeoff
#print axioms Collision.collision_tilde
#print axioms Collision.collision_space_tilde
#print axioms Collision.collision_optimal_space
#print axioms Collision.collision_success_estimate
#print axioms Collision.collision_tradeoff

-- Simulation, decoder, and physical comparison.
#print axioms Collision.CubeRoot.Simulation.gadget
#print axioms Collision.CubeRoot.xor_simulation_report
#print axioms Collision.CubeRoot.xor_simulation
#print axioms Collision.CubeRoot.xor_tilde
#print axioms Collision.CubeRoot.xor_tradeoff
#print axioms Collision.CubeRoot.xor_fits
#print axioms Collision.CubeRoot.has_decoder
#print axioms Collision.CubeRoot.Physical.decodes
#print axioms Collision.CubeRoot.Physical.Decodes.early
#print axioms Collision.CubeRoot.Physical.Early.physical
#print axioms Collision.CubeRoot.Physical.Early.records_physical
#print axioms Collision.CubeRoot.Physical.early_choice
#print axioms Collision.CubeRoot.Physical.twin_cost
#print axioms Collision.CubeRoot.Physical.input_bound
#print axioms Collision.CubeRoot.Physical.endpoint_bound
#print axioms Collision.CubeRoot.Physical.own_bound
#print axioms Collision.CubeRoot.Physical.other_bound

-- Old records on the full interval and the return to physical columns.
#print axioms Collision.CubeRoot.phaseRows_mixture
#print axioms Collision.CubeRoot.Records.trajectoryPrefix_mass
#print axioms Collision.CubeRoot.Records.trajectory_record_budget
#print axioms Collision.CubeRoot.Records.trajectory_sign_budget
#print axioms Collision.CubeRoot.LocalFit.sampled_forget
#print axioms Collision.CubeRoot.LocalFit.sampled_sectorRelative
#print axioms Collision.CubeRoot.LocalFit.sampled_groups
#print axioms Collision.CubeRoot.LocalFit.refit_bound
#print axioms Collision.CubeRoot.LocalFit.pool_refit_bound
#print axioms Collision.CubeRoot.LocalFit.groupFit_action
#print axioms Collision.CubeRoot.Physical.tag_gram
#print axioms Collision.CubeRoot.Physical.fitted_caps
#print axioms Collision.CubeRoot.Physical.target_leave
#print axioms Collision.CubeRoot.Physical.group_correct
#print axioms Collision.CubeRoot.Physical.all_records
#print axioms Collision.CubeRoot.Physical.all_tags
#print axioms Collision.CubeRoot.Physical.decodes_of_slice

-- Independent budgets with logarithmic overhead. Check the hypotheses
-- explicitly alongside the axioms in the proof terms.
#print Collision.CubeRoot.TildeTime
#print Collision.CubeRoot.TildeSpace
#check Collision.CubeRoot.tilde_of_success_bound
#print axioms Collision.CubeRoot.tilde_of_success_bound
#check Collision.CubeRoot.tilde_of_paper
#check Collision.CubeRoot.space_tilde_of_paper
#print Collision.CubeRoot.RecordData
#print Collision.CubeRoot.RecordData.Physical
#print Collision.CubeRoot.HasRecords
#check Collision.CubeRoot.tilde_of_records
#check Collision.CubeRoot.space_tilde_of_records
#print axioms Collision.CubeRoot.time_tilde_le_sqrt
#print axioms Collision.CubeRoot.block_tilde
#print axioms Collision.CubeRoot.space_tilde_of_tradeoff
#print axioms Collision.CubeRoot.space_tilde_of_paper
#print axioms Collision.CubeRoot.space_tilde_of_changes
#print axioms Collision.CubeRoot.space_tilde_of_fits
#print axioms Collision.CubeRoot.tilde_of_paper
#print axioms Collision.CubeRoot.RecordData.fits
#print axioms Collision.CubeRoot.fits_of_record_data
#print axioms Collision.CubeRoot.space_tilde_of_records
#print axioms Collision.CubeRoot.tilde_of_records

-- Simultaneous partner estimates, including the singular-state limit.
#print Collision.CubeRoot.Kernel.PartnerFit
#check Collision.CubeRoot.Kernel.partners
#check Collision.CubeRoot.Kernel.fits_of_records
#print axioms Collision.CubeRoot.Kernel.Dmap_shift
#print axioms Collision.CubeRoot.Kernel.partner_estimate
#print axioms Collision.CubeRoot.Kernel.hs_expand_blocks_scale
#print axioms Collision.CubeRoot.Kernel.hs_expand_blocks_inv
#print axioms Collision.CubeRoot.Kernel.collapse_DU
#print axioms Collision.CubeRoot.Kernel.collapse_DV
#print axioms Collision.CubeRoot.Kernel.collapse_LU
#print axioms Collision.CubeRoot.Kernel.collapse_LV
#print axioms Collision.CubeRoot.Kernel.energy_regroup
#print axioms Collision.CubeRoot.Kernel.comparison_energy
#print axioms Collision.CubeRoot.Kernel.transport_energy
#print axioms Collision.CubeRoot.Kernel.transport_bound
#print axioms Collision.CubeRoot.Kernel.block_mass_right
#print axioms Collision.CubeRoot.Kernel.block_mass_left
#print axioms Collision.CubeRoot.Kernel.residual_energy
#print axioms Collision.CubeRoot.Kernel.moments_exists
#print axioms Collision.CubeRoot.Kernel.expandVec_skew
#print axioms Collision.CubeRoot.Kernel.sequence_interpolation
#print axioms Collision.CubeRoot.Kernel.weighted_residual
#print axioms Collision.CubeRoot.Kernel.window_mass
#print axioms Collision.CubeRoot.Kernel.window_root
#print axioms Collision.CubeRoot.Kernel.window_recovered
#print axioms Collision.CubeRoot.Kernel.partner_mass
#print axioms Collision.CubeRoot.Kernel.embedRows_error
#print axioms Collision.CubeRoot.Kernel.window_operator
#print axioms Collision.CubeRoot.Kernel.correction_sum
#print axioms Collision.CubeRoot.Kernel.pd_partners
#print axioms Collision.CubeRoot.Kernel.entropy_smooth_tendsto
#print axioms Collision.CubeRoot.Kernel.coinLoss_smooth_tendsto
#print axioms Collision.CubeRoot.Kernel.isCompact_caps
#print axioms Collision.CubeRoot.Kernel.costs_limit
#print axioms Collision.CubeRoot.Kernel.psd_partners
#print axioms Collision.CubeRoot.Kernel.transfer
#print axioms Collision.CubeRoot.Kernel.partners
#print axioms Collision.CubeRoot.Kernel.draw_trace
#print axioms Collision.CubeRoot.Kernel.fits_of_records

-- Physical columns and the exact local discrepancy of a query.
#print axioms Collision.CubeRoot.physicalColumns_purifies
#print axioms Collision.CubeRoot.PhaseBasis.stepError_sq
#print axioms Collision.CubeRoot.PhaseBasis.stepError_mass

-- Physical interval estimates with no record or tradeoff hypothesis.
#check Collision.CubeRoot.xor_physical_partners
#print axioms Collision.CubeRoot.physical_partners
#print axioms Collision.CubeRoot.xor_physical_partners
#print axioms Collision.Circuit.corrected_runError_of_matches
#print axioms Collision.Circuit.corrected_runError
#print axioms Collision.Circuit.runError_split
#print axioms Collision.Circuit.otherRunError_support
#print axioms Collision.CubeRoot.RunFamily.last
#print axioms Collision.CubeRoot.Comparison.cost_le_retained
#print axioms Collision.CubeRoot.RecordData.physical_of_samples

-- A separate, stronger question without logarithms. Its reduction assumes FewProgress.
#print Collision.CubeRoot.ExactSpace
#print Collision.CubeRoot.FewProgress
#check Collision.CubeRoot.many_progress_intervals
#print axioms Collision.CubeRoot.many_progress_intervals
#print axioms Collision.CubeRoot.CountProgress.slots
#check Collision.CubeRoot.exact_of_few_progress
#print axioms Collision.CubeRoot.exact_of_few_progress
#print axioms Collision.CubeRoot.ExactSpace.family

-- Numerical separation and a limitation of uniform kernel recovery.
#check Collision.CubeRoot.log_separation
#print axioms Collision.CubeRoot.log_separation
#check Collision.CubeRoot.Kernel.recovery_obstruction
#print axioms Collision.CubeRoot.Kernel.recovery_obstruction
#print axioms Collision.CubeRoot.Kernel.no_uniform_recovery

-- The two spectral inequalities are proved for positive definite states.
#print axioms Collision.CubeRoot.Kernel.relative_spectral
#print axioms Collision.CubeRoot.Kernel.log_drop
#print axioms Collision.CubeRoot.Kernel.pinching_forms
#print axioms Collision.CubeRoot.Kernel.pinching_norm
#check Collision.CubeRoot.Kernel.pinching_estimate
#print axioms Collision.CubeRoot.Kernel.pinching_estimate

-- The algorithmic query lower bound has no tradeoff assumption.
#check Collision.collision_query_cube_root
#print axioms Collision.collision_query_cube_root
#check Collision.CubeRoot.query_omega
#print axioms Collision.CubeRoot.query_omega

-- The shared budget case and the comparison needed for distinct budgets.
#check Collision.collision_equal_budget
#print axioms Collision.collision_equal_budget
#check Collision.CubeRoot.balanced_omega
#print axioms Collision.CubeRoot.balanced_omega

-- Real kernels for the simultaneous change of state.
#print axioms Collision.CubeRoot.Kernel.integral_K
#print axioms Collision.CubeRoot.Kernel.integral_H
#print axioms Collision.CubeRoot.Kernel.H_negative_type
#print axioms Collision.CubeRoot.Kernel.K_positive_type
#print axioms Collision.CubeRoot.Kernel.H_K_log
#print axioms Collision.CubeRoot.Kernel.H_split
#check Collision.CubeRoot.Kernel.cross_bound
#print axioms Collision.CubeRoot.Kernel.cross_bound
#print axioms Collision.CubeRoot.Kernel.gramGG
#print axioms Collision.CubeRoot.Kernel.gramGF
#print axioms Collision.CubeRoot.Kernel.gramFF
#check Collision.CubeRoot.Kernel.mixed_exists
#print axioms Collision.CubeRoot.Kernel.mixed_exists
#print axioms Collision.CubeRoot.Kernel.Mixed.real_part
#print axioms Collision.CubeRoot.Kernel.Mixed.commutator
#print axioms Collision.CubeRoot.Kernel.w_skew
#print axioms Collision.CubeRoot.Kernel.w_diag_le
#print axioms Collision.CubeRoot.Kernel.deriv_growth_zero
#print axioms Collision.CubeRoot.Kernel.skew_interpolation_log
#check Collision.CubeRoot.Kernel.Mixed.partner
#print axioms Collision.CubeRoot.Kernel.Mixed.partner
#print axioms Collision.CubeRoot.Kernel.recover_expand
#print axioms Collision.CubeRoot.Kernel.kernel_partner
#print axioms Collision.CubeRoot.Kernel.K_exp_tail
#print axioms Collision.CubeRoot.Kernel.window_error
#print axioms Collision.CubeRoot.Kernel.window_sum
#print axioms Collision.CubeRoot.Kernel.exists_functional
#print axioms Collision.CubeRoot.Kernel.window_vector
#check Collision.CubeRoot.Kernel.window_partner
#print axioms Collision.CubeRoot.Kernel.window_partner

-- The numerical tradeoff from Section 4 is an explicit hypothesis.
#check Collision.collision_optimal_space_of_paper_tradeoff
#print axioms Collision.collision_optimal_space_of_paper_tradeoff
#check Collision.CubeRoot.space_omega_of_paper
#print axioms Collision.CubeRoot.space_omega_of_paper
#check Collision.CubeRoot.space_exponent_of_paper
#print axioms Collision.CubeRoot.space_exponent_of_paper

-- Walsh signs for a reindexed XOR query and its two bounded readouts.
#check Collision.CubeRoot.xorBasisFin
#print axioms Collision.CubeRoot.xorBasisFin
#check Collision.CubeRoot.PhaseBasis.decode_bound
#print axioms Collision.CubeRoot.PhaseBasis.decode_bound
#print axioms Collision.CubeRoot.tagDiff_wrong_sq

-- Both information budgets hold on an actual interval with a sign basis.
#check Collision.CubeRoot.circuit_budget
#print axioms Collision.CubeRoot.circuit_budget

-- Three stability estimates for the same local multiplier.
#print axioms Collision.CubeRoot.LocalFit.norm_average_le
#print axioms Collision.CubeRoot.LocalFit.norm_average_sub_le
#print axioms Collision.CubeRoot.LocalFit.average_equal
#print axioms Collision.CubeRoot.LocalFit.average_tag
#print axioms Collision.CubeRoot.LocalFit.average_forget_pool
#print axioms Collision.CubeRoot.LocalFit.average_forget_info
#print axioms Collision.CubeRoot.LocalFit.wrong_ensemble

-- Sampled record budgets, clipping, and the actual executed prefix.
#print axioms Collision.CubeRoot.LocalFit.record_fit_scaled
#print axioms Collision.CubeRoot.LocalFit.record_tag_scaled
#print axioms Collision.CubeRoot.LocalFit.sampled_fit
#print axioms Collision.CubeRoot.LocalFit.sampled_loss
#print axioms Collision.CubeRoot.LocalFit.sampled_tag
#print axioms Collision.CubeRoot.LocalFit.sample_tag
#print axioms Collision.CubeRoot.Records.prefix_exceptional_mass
#print axioms Collision.CubeRoot.Records.recordBadMass_scaled
#check Collision.CubeRoot.Records.prefix_record_fit_scaled
#print axioms Collision.CubeRoot.Records.prefix_record_fit_scaled

#print axioms Collision.CubeRoot.Records.prefix_fit_budget
#print axioms Collision.CubeRoot.Records.prefix_sector_budget
#print axioms Collision.CubeRoot.Records.prefix_tag_budget
#check Collision.CubeRoot.algorithm_prefix_fit
#print axioms Collision.CubeRoot.algorithm_prefix_fit

-- Single changes, the common inverse, and the explicit residual.
#print axioms Collision.CubeRoot.midpoint_family
#print axioms Collision.CubeRoot.partner_compare
#print axioms Collision.CubeRoot.MidpointFamily.partner
#check Collision.CubeRoot.LocalFit.single_partner
#print axioms Collision.CubeRoot.LocalFit.single_partner
#print Collision.CubeRoot.LocalFit.PartnerBound
#check Collision.CubeRoot.LocalFit.simultaneous_residual
#print axioms Collision.CubeRoot.LocalFit.simultaneous_residual
#check Collision.CubeRoot.LocalFit.simultaneous_commuting
#print axioms Collision.CubeRoot.LocalFit.simultaneous_commuting

-- XOR access and pointwise changes of actual circuit states.
#print axioms Collision.CubeRoot.xor_interval_basis
#print axioms Collision.CubeRoot.circuit_partner
#print axioms Collision.CubeRoot.circuit_partner_budget
#check Collision.CubeRoot.xor_partner_estimates
#print axioms Collision.CubeRoot.xor_partner_estimates
#print axioms Collision.CubeRoot.assemble_costs
#print axioms Collision.CubeRoot.fits_of_partner_bound

-- Intermediate deductions with explicit hypotheses, discharged above.
#print Collision.CubeRoot.HasFits
#print Collision.CubeRoot.HasChanges
#check Collision.CubeRoot.optimal_space_of_fits
#print axioms Collision.CubeRoot.optimal_space_of_fits
#check Collision.CubeRoot.tradeoff_of_changes
#print axioms Collision.CubeRoot.tradeoff_of_changes
#check Collision.CubeRoot.optimal_space_of_changes
#print axioms Collision.CubeRoot.optimal_space_of_changes
