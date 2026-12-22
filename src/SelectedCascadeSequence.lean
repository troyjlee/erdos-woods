import SelectedCascadeFragment
/-! The recursion is well founded by transmission levels, even if the
    column orders permute from page to page. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}
namespace Plot
open Tape


theorem ordered {α : Type} [Finite α] (m : α → ℝ) (p : α → Prop)
    (h : ∀ i, (∀ j, m j < m i → p j) → p i) (a : α) : p a := by
  let := Fintype.ofFinite α
  by_contra ha
  let w := univ.filter fun j => ¬p j
  obtain ⟨b,hb,hu⟩ := exists_min_image w m
    (show w.Nonempty from ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
  apply (mem_filter.mp hb).2
  apply h b
  intro j hj
  by_contra hn
  exact hj.not_ge (hu j (mem_filter.mpr ⟨mem_univ _,hn⟩))

variable {C : Plot S T Δ} {z : Wave R Δ}

omit [NumberField K] [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
theorem step_precede {d e : Δ} {i j : Fin N}
    (h : P.start d - i.val = P.start e - j.val) :
    step P e j.succ < step P d i.castSucc := by
  simp only [step,Fin.val_succ,Fin.val_castSucc]
  push_cast
  linarith

omit [Finite X] [Nonempty X] in
theorem Train.clean (h : C.Train R z) (d : Δ) (j) :
    Clean L R.env (P.sector d) (z d j) := by
  refine ordered (α := Δ × Fin (N+1)) (fun a => step P a.1 a.2)
    (fun a => Clean L R.env (P.sector a.1) (z a.1 a.2)) ?_ (d,j)
  rintro ⟨e,k⟩
  cases k using Fin.lastCases with
  | last =>
    intro _
    change Clean L R.env (P.sector e) (z e (Fin.last N))
    rw [h.tail]
    exact clean_input ..
  | cast i =>
    intro hk
    obtain ⟨a,ha,he⟩ := h.send e i
    change Clean L R.env (P.sector e) (z e i.castSucc)
    rw [he]
    exact (clean_input ..).add (ha.clean (fun q l hl =>
      hk (q,l.succ) (step_precede (d:=e) (e:=q) (i:=i) (j:=l) hl))
      (fun q hq => hk (q,0) (by simp [step] at hq ⊢;linarith)))

#print axioms Train.clean
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
