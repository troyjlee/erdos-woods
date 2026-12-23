import Three.Simultaneous.Size

/-! # Bounded sums whose terms distribute order between three loci -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

structure Tests (R : Type*) [CommRing R] where
  deg : Size R
  grid : Order R
  origin : Order R
  flag : Order R

/-- Each summand may use its own allocation of the required order. -/
inductive Pieces (E : Tests R) (d k : ℕ) : R → Prop
  | term {x : R} {u v w : ℕ} (size : E.deg.le d x)
      (grid : E.grid.ge u x) (origin : E.origin.ge v x) (flag : E.flag.ge w x)
      (enough : k ≤ u+v+w) : Pieces E d k x
  | add {x y : R} (left : Pieces E d k x) (right : Pieces E d k y) : Pieces E d k (x+y)

namespace Pieces
variable {E : Tests R}

theorem small (s : E.deg.le d x) : Pieces E d 0 x :=
  .term s (E.grid.trivial _) (E.origin.trivial _) (E.flag.trivial _) le_rfl

theorem grid (s : E.deg.le d x) (t : E.grid.ge k x) : Pieces E d k x :=
  .term s t (E.origin.trivial _) (E.flag.trivial _) le_rfl

theorem origin (s : E.deg.le d x) (t : E.origin.ge k x) : Pieces E d k x :=
  .term s (E.grid.trivial _) t (E.flag.trivial _) (by omega)

theorem flag (s : E.deg.le d x) (t : E.flag.ge k x) : Pieces E d k x :=
  .term s (E.grid.trivial _) (E.origin.trivial _) t (by omega)

theorem zero (E : Tests R) (d k : ℕ) : Pieces E d k 0 :=
  .grid (E.deg.zero_at _) (E.grid.zero _)

theorem one (E : Tests R) : Pieces E 0 0 1 := small E.deg.one

theorem mono (hx : Pieces E d k x) (up : d ≤ a) (down : b ≤ k) : Pieces E a b x := by
  induction hx with
  | term s u v w l => exact .term (E.deg.mono s up) u v w (down.trans l)
  | add _ _ ih jh => exact .add ih jh

theorem cost (hx : Pieces E d k x) : E.deg.le d x := by
  induction hx with
  | term s => exact s
  | add _ _ ih jh => exact E.deg.add ih jh

theorem neg (hx : Pieces E d k x) : Pieces E d k (-x) := by
  induction hx with
  | term s u v w l =>
    exact .term (E.deg.neg s) (E.grid.neg u) (E.origin.neg v) (E.flag.neg w) l
  | add _ _ ih jh => rw [neg_add]; exact .add ih jh

theorem sub (hx : Pieces E d k x) (hy : Pieces E d k y) : Pieces E d k (x-y) := by
  rw [sub_eq_add_neg];exact hx.add hy.neg

theorem mul (hx : Pieces E a i x) (hy : Pieces E b j y) :
    Pieces E (a+b) (i+j) (x*y) := by
  induction hx with
  | add _ _ ih jh => rw [add_mul];exact .add ih jh
  | term s u v w l =>
    induction hy with
    | add _ _ ih jh => rw [mul_add];exact .add ih jh
    | term t q r z m =>
      exact .term (E.deg.mul s t) (E.grid.mul u q) (E.origin.mul v r) (E.flag.mul w z)
        (by omega)

theorem pow (hx : Pieces E d k x) (n : ℕ) : Pieces E (n*d) (n*k) (x^n) := by
  induction n with
  | zero => rw [zero_mul,zero_mul,pow_zero];exact one _
  | succ n ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ];exact ih.mul hx

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (t : ∀ i ∈ s, Pieces E d k (f i)) :
    Pieces E d k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero _ _ _
  | @insert i s u ih =>
    rw [sum_insert u]
    exact (t _ (mem_insert_self ..)).add (ih fun j m => t j (mem_insert_of_mem m))

/-- If the sum of three cutoffs is strictly below the available order,
grouping the terms gives one member of each of the three spaces. -/
theorem separate (hx : Pieces E d k x) (budget : a+b+c < k) :
    ∃ u v w, x = u+v+w ∧ E.deg.le d u ∧ E.deg.le d v ∧ E.deg.le d w ∧
      E.grid.ge (a+1) u ∧ E.origin.ge (b+1) v ∧ E.flag.ge (c+1) w := by
  induction hx with
  | @term z i j l s t u v q =>
    by_cases g : a+1 ≤ i
    · exact ⟨z,0,0,by simp,s,E.deg.zero_at _,E.deg.zero_at _,E.grid.mono t g,
        E.origin.zero _,E.flag.zero _⟩
    by_cases o : b+1 ≤ j
    · exact ⟨0,z,0,by simp,E.deg.zero_at _,s,E.deg.zero_at _,E.grid.zero _,
        E.origin.mono u o,E.flag.zero _⟩
    exact ⟨0,0,z,by simp,E.deg.zero_at _,E.deg.zero_at _,s,E.grid.zero _,
      E.origin.zero _,E.flag.mono v (by omega)⟩
  | add _ _ ih jh =>
    obtain ⟨u,v,w,h,s,t,z,m,n,r⟩ := ih
    obtain ⟨u',v',w',h',s',t',z',m',n',r'⟩ := jh
    refine ⟨u+u',v+v',w+w',?_,E.deg.add s s',E.deg.add t t',E.deg.add z z',
      E.grid.add m m',E.origin.add n n',E.flag.add r r'⟩
    rw [h,h'];ring

end Pieces
#print axioms Pieces.separate
end ErdosWoods.Three.Simultaneous
