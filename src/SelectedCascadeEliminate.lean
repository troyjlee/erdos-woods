import SelectedCascadeWeave
/-! Resolving a finite collection of simultaneous residue readings by strict attenuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open ProbeCalculus Sensor Profile Filter
namespace Ledger
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.I → Type} {A : ∀ k : L.ι, Env (X k.1)}
  {I : Sector} {W : World L.series} {x : W.Val (fun k => X k.1)}
  {u : ℝ → ℝ} {a b : Raw L X} {q r : L.I → L.B} {d e : ℝ}


namespace Weave
variable {J : Type} {z : J → Raw L X} {s : Finset J} {free : Raw L X → Prop}
    (safe : ∀ {x q}, free x → Faint L q → free (amplify L q x))
include safe

theorem remove {i : J} (sol : Weave free z (insert i s) (z i))
    (h : Weave free z (insert i s) a) : Weave free z s a := by
  obtain ⟨u,b,hu,hb,he⟩ := sol.split
  have he' : z i = b + amplify L (u/(1-u)) b := by
    funext j k
    have h₀ : z i j k = u j * z i j k + b j k := congrFun (congrFun he j) k
    change z i j k = b j k + (u j/(1-u j)) * b j k
    have hn : 1-u j ≠ 0 := hu.safety.ne_zero j
    field_simp
    linear_combination h₀
  have hzi : Weave free z s (z i) := he'.symm ▸ hb.add (scale safe hb hu.solve)
  obtain ⟨c,w,hc,hw,ha⟩ := h.split
  rw [ha]
  exact (scale safe hzi hc).add hw

theorem remove_all (sol : ∀ i ∈ s, Weave free z s (z i))
    (h : Weave free z s a) : Weave free z ∅ a := by
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert i s _ ih =>
    have hs := sol i (mem_insert_self ..)
    exact ih (fun j hj => remove safe hs (sol _ (mem_insert_of_mem hj)))
      (remove safe hs h)

omit safe in
theorem no_input [∀ m, Finite (X m)] (h : Weave (Heard A W x I u) z ∅ a) :
    Heard A W x I u a := by
  induction h with
  | zero => exact .zero
  | ready h => exact h
  | add _ _ ih ik => exact ih.add ik
  | use i h _ => exact (notMem_empty _ h).elim

omit safe in
theorem resolve [∀ m, Finite (X m)] [L.WindowLaws] (hu : Radial 0 u)
    (sol : ∀ i ∈ s, Weave (Heard A W x I u) z s (z i))
    {i : J} (hi : i ∈ s) : Heard A W x I u (z i) := by
  refine no_input (remove_all ?_ sol (sol i hi))
  rintro a q h ⟨d,hd,hq⟩
  exact Heard.along hq hd hu hu (fun _ hr =>
    le_add_of_nonneg_right (div_nonneg hd.le hr.le)) h

#print axioms resolve
end Weave
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
