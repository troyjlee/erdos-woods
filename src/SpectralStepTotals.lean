import SpectralContactSum

/-!
# Weighted integrals of arbitrary step data on the trace layout

Use the same multiplicative fold for a scalar datum and for its
linear multiple. Their coefficients are respectively the reciprocal
width and logarithmic length of each interval.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Haar
open scoped Classical
variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)
  {p : Nat.Primes} {u : ℝ} {i : ℕ}

def average (f : A.Piece → ℝ) := ∑ I, f I * I.val.width
def logarithmic (f : A.Piece → ℝ) := ∑ I, f I * I.val.len

theorem step_total {b : ℝ} (hb : A.domain.hi ≤ b) (f : A.Piece → ℝ) :
    Total 1 b (A.step f) (A.average f) := by
  refine Total.sum univ (fun (I : A.Piece) z => if z ∈ I.val then f I else 0)
    _ fun I _ => ?_
  obtain ⟨ha,he⟩ := Band.le_iff.mp (A.cells.under _ I.property)
  rw [A.start] at ha
  have h := Total.pulse zero_lt_one (ha.trans (I.val.lt.le.trans (he.trans hb)))
    ha (he.trans hb) (f I)
  rw [ite_eq_left I.val.lt] at h
  exact h.replace fun z => by split <;> split <;> first | rfl | contradiction

theorem linear_total {b : ℝ} (hb : A.domain.hi ≤ b) (f : A.Piece → ℝ) :
    Total 1 b (fun z => A.step f z * z) (A.logarithmic f) := by
  let w (I : A.Piece) (z : ℝ) := if z ∈ I.val then f I * z else 0
  have h (I : A.Piece) : Total 1 b (w I) (f I * I.val.len) := by
    obtain ⟨ha,he⟩ := Band.le_iff.mp (A.cells.under _ I.property)
    rw [A.start] at ha
    have hI := (Total.linear I.val).scale (f I)
    rw [← hI.value]
    refine (Total.window hI.integrable ha I.val.lt.le (he.trans hb)).replace fun z => ?_
    unfold w
    split <;> split <;> first | rfl | contradiction
  refine (Total.sum univ w _ (fun I _ => h I)).replace fun z => ?_
  simp only [w,step,sum_mul,ite_mul,zero_mul]

def periodic (f : A.Piece → ℝ) (p : Nat.Primes) (u : ℝ) :=
  ∑ i ∈ range A.last, A.step f ((p.val:ℝ)^i*u) / (p.val:ℝ)^i

def ordinary (f : A.Piece → ℝ) (p : Nat.Primes) (u : ℝ) :=
  ∑ i ∈ range A.last, A.step f ((p.val:ℝ)^i*u)

theorem periodic_total (f : A.Piece → ℝ) (p : Nat.Primes) :
    Total 1 p.val (A.periodic f p) (A.average f) := by
  have h := A.step_total (A.last_le p) f
  rw [← pow_zero (p.val:ℝ)] at h
  exact Total.fold (by exact_mod_cast p.prop.one_le) 0 A.last h

theorem ordinary_total (f : A.Piece → ℝ) (p : Nat.Primes) :
    Total 1 p.val (fun u => A.ordinary f p u * u) (A.logarithmic f) := by
  have h := A.linear_total (A.last_le p) f
  rw [← pow_zero (p.val:ℝ)] at h
  apply (Total.fold (by exact_mod_cast p.prop.one_le : 1 ≤ (p.val:ℝ)) 0 A.last h).replace
  intro u
  rw [ordinary,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  rw [Nat.add_zero]
  field_simp

theorem estimate_periodic (f : A.Piece → ℝ) (p : Nat.Primes) {C : Finset ℝ}
    (Y : Division (base p) C) (sub : A.panelCuts p ⊆ C) :
    Y.estimate (A.periodic f p) = A.average f := by
  refine Y.estimate_exact (A.periodic_total f p) ?_
  intro B hB x hx y hy
  have eq := A.step_const (Y.clean B hB) sub hx hy (Y.under _ hB hx).1 (Y.under _ hB hy).1 f
  simp only [periodic,eq]

#print axioms estimate_periodic
#print axioms ordinary_total
end ErdosWoods.Comparison.Orders.Discount.Layout
