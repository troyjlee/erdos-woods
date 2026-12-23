import Three.Cutoff.Reference
import Three.Cutoff.Main

/-! # Checking the six statements against a separate Mathlib-only import -/

example : CutoffReference.radical := ErdosWoods.Three.Cutoff.radical

example : CutoffReference.inclusion := ErdosWoods.Three.Cutoff.inclusion

example : CutoffReference.counterexample := ErdosWoods.Three.Cutoff.counterexample

example : CutoffReference.centres := ErdosWoods.Three.Cutoff.centres

example : CutoffReference.natural := ErdosWoods.Three.Cutoff.natural

example : CutoffReference.finite := ErdosWoods.Three.Cutoff.finite
