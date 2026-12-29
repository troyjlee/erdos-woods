import Three.Blocks.Catalogue
import Three.MeanScale.Reference
import Three.MeanScale.Main

/-! # Checking the six statements against a separate Mathlib-only import -/

example : MeanScaleReference.radical := ErdosWoods.Three.MeanScale.radical

example : MeanScaleReference.inclusion := ErdosWoods.Three.MeanScale.inclusion

example : MeanScaleReference.counterexample := ErdosWoods.Three.MeanScale.counterexample

example : MeanScaleReference.centres := ErdosWoods.Three.MeanScale.centres

example : MeanScaleReference.natural := ErdosWoods.Three.MeanScale.natural

example : MeanScaleReference.finite := ErdosWoods.Three.MeanScale.finite

example : MeanScaleReference.certificate_floor := ErdosWoods.Three.Decoupled.certificate_floor

example : MeanScaleReference.optimal := ErdosWoods.Three.Grouped.Catalogue.optimal
