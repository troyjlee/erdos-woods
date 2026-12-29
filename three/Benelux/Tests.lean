import Benelux.Range
import Benelux.Reference

/-! Check the pristine build against Mathlib-only statements. -/

open ErdosWoods.Three.Benelux
set_option exponentiation.threshold 5000

example : MeanScaleReference.abc_bound_strong := abc_bound_strong
example : MeanScaleReference.witness := witness
example : MeanScaleReference.reduced_gap_lt := reduced_gap_lt
example : MeanScaleReference.exception_bound := exception_bound
example : MeanScaleReference.above_cutoff := above_cutoff
example : MeanScaleReference.finite_exceptions := finite_exceptions
example : MeanScaleReference.remaining := remaining

example : MeanScaleReference.abc_power := abc_power
example : MeanScaleReference.upper_cutoff := upper_cutoff
example : MeanScaleReference.upper_size_iff := upper_size_iff

example : MeanScaleReference.witness_scaled := witness_scaled
example : MeanScaleReference.scaled_gap := scaled_gap
example : MeanScaleReference.allowance_large := allowance_large
example : MeanScaleReference.allowance_interval := allowance_interval
