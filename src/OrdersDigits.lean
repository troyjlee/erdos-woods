import OrdersC3

/-!
# Truncated uniformizer rings and carried digits

In the quotient modulo π^N, the j-th prefix is read by multiplication
by π^(N−1−j). This lets us evaluate every request in one additive group.
The last digit is a genuine copy of the additive group of the residue
field, even when the residue lift itself is not additive.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree

open scoped Classical
variable {F D : Type} [Field F] [CommRing D] {N : ℕ}

structure Digit (D F : Type) [CommRing D] [Field F] (N : ℕ) where
  pi : D
  red : D →+* F
  lift : F → D
  lift_zero : lift 0 = 0
  section_eq : ∀ x, red (lift x) = x
  kernel : ∀ x, red x = 0 ↔ pi ∣ x
  zero : pi^N = 0
  live : pi^(N-1) ≠ 0

namespace Digit

variable (p : Digit D F N)

theorem edge_ann {x : D} (h : p.red x = 0) : p.pi^(N-1)*x = 0 := by
  obtain ⟨c,rfl⟩ := (p.kernel _).mp h
  rw [← mul_assoc,← pow_succ]
  cases N with
  | zero => exact (p.live p.zero).elim
  | succ d => rw [Nat.succ_sub_one,p.zero,zero_mul]

theorem edge_congr {x y : D} (h : p.red x = p.red y) :
    p.pi^(N-1)*x = p.pi^(N-1)*y := by
  rw [← sub_eq_zero,← mul_sub]
  exact p.edge_ann (by rw [map_sub,h,sub_self])

def embed : F →+ D where
  toFun x := p.pi^(N-1)*p.lift x
  map_zero' := p.edge_ann (p.section_eq 0)
  map_add' x y := by
    rw [← mul_add]
    exact p.edge_congr (by rw [map_add,p.section_eq,p.section_eq,p.section_eq])

theorem embed_red (x : D) : p.embed (p.red x) = p.pi^(N-1) * x :=
  p.edge_congr (p.section_eq _)

theorem embed_one : p.embed 1 = p.pi^(N-1) := by
  simpa using p.embed_red 1

theorem embed_times (x : F) (y : D) : p.embed (x*p.red y) = p.embed x * y := by
  rw [← p.section_eq x, ← map_mul, p.embed_red, p.embed_red,mul_assoc]

theorem inj : Function.Injective p.embed := by
  intro a b hab
  by_contra hne
  let x := a-b
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  have h : p.embed x = 0 := by rw [show x=a-b from rfl,map_sub,hab,sub_self]
  have h' := p.embed_times x (p.lift x⁻¹)
  rw [p.section_eq,mul_inv_cancel₀ hx,p.embed_one,h,zero_mul] at h'
  exact p.live h'

def front (j : ℕ) : D →+ D where
  toFun x := p.pi^(N-1-j)*x
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem front_last : p.front (N-1) = AddMonoidHom.id D := by
  ext x
  simp [front]

theorem front_top {j : ℕ} (hj : j < N) (x : D) :
    p.front j (p.pi^j * x) = p.embed (p.red x) := by
  change p.pi^(N-1-j) * _ = _
  rw [← mul_assoc,← pow_add,show N-1-j+j = N-1 by omega,p.embed_red]

theorem front_high {j r : ℕ} (hj : j < N) (hr : j < r) (x : D) :
    p.front j (p.pi^r * x) = 0 := by
  change p.pi^(N-1-j) * _ = _
  rw [← mul_assoc,← pow_add,show N-1-j+r = N+(r-(j+1)) by omega,
    pow_add,p.zero,zero_mul,zero_mul]

theorem lead {j a b : ℕ} (hj : j < N) (he : a+b=j) (x y : F) :
    p.front j (p.pi^a*p.lift x * (p.pi^b*p.lift y)) = p.embed (x*y) := by
  rw [mul_mul_mul_comm,← pow_add,he,p.front_top hj,map_mul,p.section_eq,p.section_eq]

theorem high {j a b : ℕ} (hj : j < N) (he : j<a+b) (x y : F) :
    p.front j (p.pi^a*p.lift x * (p.pi^b*p.lift y)) = 0 := by
  rw [mul_mul_mul_comm,← pow_add,p.front_high hj he]

#print axioms inj
end Digit
end ErdosWoods.Comparison.Orders.Tree
