import OrdersTiled
import OrdersFillWidths

/-!
# Nested completion steps for a single leaf and a single label

For symbol t the initial reserve and the first t groups are used in
the completion period. Remaining groups can be added one site at a time.
The selected sets may vary arbitrarily with t.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}


def residual (M : Mesh ι) (P : Fin (k+1) → Finset ι) (r : Fin (k+1) → ℝ) (i : Fin (k+1)) :=
  r i - M.payment (P i)

/-- Elements following the initial reserve are indexed by unramified
prime runs. -/
structure Ladder (K : Type) [Field K] [NumberField K] (D : ℕ) (M : Mesh ι)
    (P : Fin (k+1) → Finset ι) (r : Fin (k+1) → ℝ) (δ : ℝ) where
  first : M.high < residual M P r 0
  R : Fin k → Runs K D
  nz (i) : 1 < (R i).multiplier
  below (i) : ∑ x, (R i).length x ≤ residual M P r i.succ - residual M P r i.castSucc
  above (i) : residual M P r i.succ - residual M P r i.castSucc ≤
    (∑ x, (R i).length x) + δ

namespace Ladder

variable (A : Ladder K D M P r δ)

abbrev Piece := Option ((i : Fin k) × (A.R i).Index)

def base : A.Piece → Band
  | none => segment _ (sub_pos.mpr A.first)
  | some j => segment ((A.R j.1).length j.2)
      ((log_pos (by norm_num : (1:ℝ)<2)).trans_le
        (((A.R j.1).atIndex j.2.1).digits.lower j.2.2))

def active (i : Fin (k+1)) : Finset A.Piece :=
  univ.filter (fun j => match j with | none => True | some p => p.1.succ ≤ i)

@[simp] theorem none_mem (i : Fin (k+1)) : none ∈ A.active i := by simp [active]

@[simp] theorem some_mem (i : Fin (k+1)) {j : Fin k} {x : (A.R j).Index} :
    some ⟨j,x⟩ ∈ A.active i ↔ j.succ ≤ i := by simp [active]

def block (j : Fin k) : Finset A.Piece :=
  univ.image (fun x : (A.R j).Index => some ⟨j,x⟩)

theorem in_block (j : Fin k) (z : A.Piece) :
    z ∈ A.block j ↔ ∃ x : (A.R j).Index, some ⟨j,x⟩ = z := by simp [block]

theorem active_zero : A.active 0 = {none} := by
  ext (_|⟨j,x⟩)
  · simp
  simp

theorem active_succ (i : Fin k) :
    A.active i.succ = A.active i.castSucc ∪ A.block i := by
  ext (_|⟨j,x⟩)
  · simp
  rw [mem_union,A.some_mem,A.some_mem,A.in_block]
  by_cases h : i = j
  · subst j
    simp
  have he : ¬∃ x' : (A.R i).Index, (some ⟨i,x'⟩ : A.Piece) = some ⟨j,x⟩ := by
    rintro ⟨z,hz⟩
    exact h (congrArg Sigma.fst (Option.some.inj hz))
  rw [or_iff_left he]
  change j.val+1 ≤ i.val+1 ↔ j.val+1 ≤ i.val
  omega

theorem apart (i : Fin k) : Disjoint (A.active i.castSucc) (A.block i) := by
  rw [disjoint_left]
  intro x hx h
  obtain ⟨a,rfl⟩ := (A.in_block _ _).mp h
  rw [A.some_mem] at hx
  exact Nat.not_succ_le_self i.val hx

def length (i : Fin (k+1)) := ∑ x ∈ A.active i, (A.base x).len

theorem length_zero : A.length 0 = residual M P r 0 - M.high := by
  simp [length,A.active_zero,base]

theorem length_succ (i : Fin k) :
    A.length i.succ = A.length i.castSucc + ∑ x, (A.R i).length x := by
  rw [length,A.active_succ,sum_union (A.apart _),length]
  congr 1
  have hi : Function.Injective (fun x : (A.R i).Index => (some ⟨i,x⟩ : A.Piece)) :=
    by intro x y h; simpa using h
  simp [block,sum_image hi.injOn,base]

#print axioms length_succ
end Ladder
end ErdosWoods.Comparison.Orders.Tree.Tiling
