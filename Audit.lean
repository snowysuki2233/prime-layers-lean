import Layers

/-! Check both mathematical premises and axioms. In particular, the first
argument of ten_and_above is not constructed in this development. -/
#check Layers.Bridge.ten_and_above
#check Layers.Bridge.AnalyticInputs.mk
#check Layers.Bridge.fixed_bands_count
#check Layers.Thresholds.paper_153
#check Layers.Thresholds.upstream_obstruction
#check Layers.Actual.actual_u3
#check Layers.Transfer.trace_decay
#check Layers.Endpoint.boxes_decay
#print Layers.Sparse.CofactorExpansion
#print axioms Layers.Thresholds.paper_463
#print axioms Layers.Thresholds.paper_153
#print axioms Layers.Thresholds.lower_for_paper_budget
#print axioms Layers.Thresholds.upstream_obstruction
#print axioms Layers.Thresholds.seven_falls_short
#print axioms Layers.Grid.card_det_le
#print axioms Layers.Grid.card_paths_of_det
#print axioms Layers.Paths.u3
#print axioms Layers.Domain.closed_comparison_le
#print axioms Layers.Supported.weighted_trace_subpower
#print axioms Layers.Actual.supported_of_closed
#print axioms Layers.Actual.actual_u3
#print axioms Layers.Trace.moment_subpower
#print axioms Layers.Moments.middle
#print axioms Layers.Moments.budget
#print axioms Layers.Transfer.trace_decay
#print axioms Layers.Endpoint.windows_card_le
#print axioms Layers.Endpoint.register_mass
#print axioms Layers.Endpoint.boxes_decay
#print axioms Layers.Sparse.typeII_littleO
#print axioms Layers.Powers.eventually_prime_card
#print axioms Layers.Counting.count_by_bands
#print axioms Layers.Counting.infinite_squarefree_layer
#print axioms Layers.Bridge.discrepancy
#print axioms Layers.Bridge.fixed_bands_count
#print axioms Layers.Bridge.layer_if
#print axioms Layers.Bridge.ten_and_above
#check Layers.Uniform.loglog_count
#print axioms Layers.Uniform.separated
#print axioms Layers.Uniform.admissible_indices
#print axioms Layers.Uniform.loglog_count
