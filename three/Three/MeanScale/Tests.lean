import Three.BeneluxGap
import Three.BeneluxInitial
import Three.BeneluxPowers
import Three.Blocks.Catalogue
import Three.MeanScale.Reference
import Three.MeanScale.Main

/-! # Checking the statements against a separate Mathlib-only import -/

example : MeanScaleReference.radical := ErdosWoods.Three.MeanScale.radical

example : MeanScaleReference.inclusion := ErdosWoods.Three.MeanScale.inclusion

example : MeanScaleReference.counterexample := ErdosWoods.Three.MeanScale.counterexample

example : MeanScaleReference.centres := ErdosWoods.Three.MeanScale.centres

example : MeanScaleReference.natural := ErdosWoods.Three.MeanScale.natural

example : MeanScaleReference.finite := ErdosWoods.Three.MeanScale.finite

example : MeanScaleReference.certificate_floor := ErdosWoods.Three.Decoupled.certificate_floor

example : MeanScaleReference.optimal := ErdosWoods.Three.Grouped.Catalogue.optimal

example : MeanScaleReference.gap_dvd := ErdosWoods.Three.Benelux.gap_dvd

example : MeanScaleReference.determinant := ErdosWoods.Three.Benelux.determinant

example : MeanScaleReference.obstruction := ErdosWoods.Three.Benelux.obstruction

example : MeanScaleReference.sufficient := ErdosWoods.Three.Benelux.sufficient

example : MeanScaleReference.dependent_iff := ErdosWoods.Three.Benelux.dependent_iff

example : MeanScaleReference.dependent_bound := ErdosWoods.Three.Benelux.dependent_bound

example : MeanScaleReference.search_bound := ErdosWoods.Three.Benelux.search_bound

example : MeanScaleReference.initial_bound := ErdosWoods.Three.Benelux.initial_bound
