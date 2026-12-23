import Three.Simultaneous.Pieces

/-!
# Counting the carry only once

A term can reserve a power of D until all the factors have been
multiplied. At the end fewer than p copies need to be discarded.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

/-- D costs m per copy. A copy earns one unit of order provided the
extraction is postponed until the end. -/
inductive Reserve (E : Tests R) (D : R) (m d k : ℕ) : R → Prop
  | term {x : R} {a b i : ℕ} (parts : Pieces E a b x)
      (cost : a+i*m ≤ d) (credit : k ≤ b+i) : Reserve E D m d k (x*D^i)
  | add {x y : R} (left : Reserve E D m d k x) (right : Reserve E D m d k y) :
      Reserve E D m d k (x+y)

namespace Reserve
variable {E : Tests R} {D : R} {m : ℕ}

theorem lift (hx : Pieces E d k x) : Reserve E D m d k x := by
  simpa only [pow_zero,mul_one] using
    (term (D:=D) (m:=m) (i:=0) (d:=d) (k:=k) hx (by simp) (by simp))

theorem small (s : E.deg.le d x) : Reserve E D m d 0 x := lift (Pieces.small s)

theorem self (E : Tests R) (D : R) (m : ℕ) : Reserve E D m m 1 D := by
  simpa only [pow_one,one_mul] using
    (term (D:=D) (m:=m) (i:=1) (d:=m) (k:=1) (Pieces.one E) (by simp) (by simp))

theorem mono (hx : Reserve E D m d k x) (up : d ≤ a) (down : b ≤ k) :
    Reserve E D m a b x := by
  induction hx with
  | term s u v => exact .term s (u.trans up) (down.trans v)
  | add _ _ ih jh => exact .add ih jh

theorem neg (hx : Reserve E D m d k x) : Reserve E D m d k (-x) := by
  induction hx with
  | term s u v => rw [← neg_mul];exact .term s.neg u v
  | add _ _ ih jh => rw [neg_add];exact .add ih jh

theorem sub (hx : Reserve E D m d k x) (hy : Reserve E D m d k y) :
    Reserve E D m d k (x-y) := by rw [sub_eq_add_neg];exact hx.add hy.neg

theorem mul (hx : Reserve E D m a i x) (hy : Reserve E D m b j y) :
    Reserve E D m (a+b) (i+j) (x*y) := by
  induction hx with
  | add _ _ ih jh => rw [add_mul];exact .add ih jh
  | term s u v =>
    induction hy with
    | add _ _ ih jh => rw [mul_add];exact .add ih jh
    | term t q r =>
      rw [mul_mul_mul_comm,← pow_add]
      exact .term (s.mul t) (by rw [Nat.add_mul];omega) (by omega)

theorem pow (hx : Reserve E D m d k x) (n : ℕ) :
    Reserve E D m (n*d) (n*k) (x^n) := by
  induction n with
  | zero => rw [zero_mul,zero_mul,pow_zero];exact lift (Pieces.one _)
  | succ n ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ];exact ih.mul hx

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R}
    (t : ∀ i ∈ s, Reserve E D m d k (f i)) : Reserve E D m d k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact lift (Pieces.zero ..)
  | @insert i s u ih =>
    rw [sum_insert u]
    exact (t _ (mem_insert_self ..)).add (ih fun j h => t j (mem_insert_of_mem h))

theorem collect (hx : Reserve E D m d k x) (hp : 0 < p)
    (size : E.deg.le m D) (extract : Pieces E (p*m) p (D^p))
    (room : n+p ≤ k) : Pieces E d n x := by
  induction hx with
  | add _ _ ih jh => exact .add ih jh
  | @term z a b i s u v =>
    have e : i = (i/p)*p + i%p := by rw [Nat.div_add_mod']
    have lt := Nat.mod_lt i hp
    have r : Pieces E (i*m) ((i/p)*p) (D^i) := by
      have h := (extract.pow (i/p)).mul (Pieces.small (E:=E) (E.deg.pow size (i%p)))
      rwa [add_zero,← pow_mul,Nat.mul_comm p (i/p),← pow_add,← e,← Nat.mul_assoc,
        ← Nat.add_mul,← e] at h
    exact (s.mul r).mono u (by omega)

end Reserve
#print axioms Reserve.collect
end ErdosWoods.Three.Simultaneous
