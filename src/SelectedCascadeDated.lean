import SelectedCascadePageRoute
/-! The common age assignment and sector constraints of packed sheets. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)

variable [Fintype E] [Fintype J] (g : Factor) (n : ℕ)


abbrev gridAt := (mount B Q hk).grid g n

theorem age_int (l : Lane B E n) (j : Fin (n+2)) :
    ∃ z : ℤ, (z:ℝ) = step (gridAt B Q hk g n) l j := by
  let s := line l.1 (0, l.2)
  refine ⟨(n:ℤ)+1+1+(∑ i, ((n:ℤ)+1-(s i).val)) - j.val,?_⟩
  change _ = gridOffset s - j.val
  unfold gridOffset
  push_cast
  rfl

theorem ages : Separated (gridAt B Q hk g n) (active B E n) := by
  intro l m i j
  obtain ⟨x,hx⟩ := age_int B Q hk g n l i
  obtain ⟨y,hy⟩ := age_int B Q hk g n m j
  rw [←hx,←hy]
  exact_mod_cast Int.add_one_le_of_lt

theorem fit : Dedicated (gridAt B Q hk g n) (active B E n) where
  one := induction fun _ _ => rfl
  free := induction fun _ _ => rfl
  delta := induction fun _ _ => rfl
  ages := ages B Q hk g n

theorem age (p : Σ i, Room B E n i) :
    (board (gridAt B Q hk g n) (active B E n)).age (src (route p)) = gridOffset p.1.2 := by
  have hs := (gridAt B Q hk g n).page_off (route p).1 (route p).2
  rw [←route_page p]
  exact hs.symm

def atlas : Atlas (gridAt B Q hk g n) (active B E n) (Room B E n) where
  key := route
  timed i x y := (age B Q hk g n ⟨i,x⟩).trans (age B Q hk g n ⟨i,y⟩).symm
  based _ _ _ := rfl

#print axioms atlas
end Pack
end ErdosWoods.Comparison.Orders.Cascade
