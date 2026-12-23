import Three.Orders.Generated

/-!
# Small-degree solutions can be normalized at the evaluation point

Instead of reducing a polynomial basis we use a stationary pair of
specialization spaces. The corresponding K[X] span contains a
nonzero element independent of Y, by cancellation in positive
characteristic. Saturation gives a unit at the chosen point.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p q b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

variable {x : K} {M : Rows K}

namespace Generated

theorem constant [CharP K p] (pq : p ≤ q) (s : Stable M x p f) (hp : 2 ≤ p)
    (hf : f ≠ 0) (deg : f.natDegree ≤ 3)
    (flat : layer M x q (h+2) ≤ layer M x q h)
    (g : Generated M q h P) (nz : P ≠ 0) (low : P.natDegree < p) :
    ∃ a : K[X], a ≠ 0 ∧ Generated M q h (C a) := by
  classical
  have ex : ∃ n, ∃ A : K[X][Y], Generated M q h A ∧ A ≠ 0 ∧ A.natDegree < p ∧
      A.natDegree = n := ⟨_,P,g,nz,low,rfl⟩
  obtain ⟨A,m,n,l,e⟩ := Nat.find_spec ex
  have z : A.natDegree = 0 := by
    by_contra! bad
    have pos := Nat.pos_of_ne_zero bad
    have b := drop_degree p f pos
    have d := m.closed pq s flat (by omega) deg
    have u : Generated M q h (drop p f A) :=
      (scale _ d).sub (scale _ m)
    have := Nat.find_min' ex (show ∃ B : K[X][Y], Generated M q h B ∧ B ≠ 0 ∧
        B.natDegree < p ∧ B.natDegree = (drop p f A).natDegree from
      ⟨_,u,drop_ne hp hf pos l,b.trans l,rfl⟩)
    omega
  obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp z
  exact ⟨a,C_ne_zero.mp n,m⟩

theorem unit (s : Stable M x p f) (a : K[X]) (nz : a ≠ 0)
    (g : Generated M q h (C a)) : 1 ∈ layer M x q h := by
  classical
  have ex : ∃ n, ∃ b : K[X], b ≠ 0 ∧ Generated M q h (C b) ∧ b.natDegree = n :=
    ⟨_,a,nz,g,rfl⟩
  obtain ⟨b,nb,gb,eq⟩ := Nat.find_spec ex
  have reg : b.eval x ≠ 0 := by
    intro zero
    obtain ⟨c,e⟩ := dvd_iff_isRoot.mpr (show IsRoot b x from zero)
    have nc : c ≠ 0 := by rintro rfl; simp [nb] at e
    rw [e,map_mul] at gb
    have w := gb.cancel s
    have minimal := Nat.find_min' ex (show ∃ z : K[X], z ≠ 0 ∧ Generated M q h (C z) ∧
        z.natDegree = c.natDegree from ⟨_,nc,w,rfl⟩)
    rw [e,natDegree_mul (X_sub_C_ne_zero x) nc,natDegree_X_sub_C] at eq
    omega
  have v := gb.specialize x
  rw [atX_C] at v
  have t := (layer M x q h).smul_mem (b.eval x)⁻¹ v
  rwa [smul_eq_C_mul,← map_mul,inv_mul_cancel₀ reg,map_one] at t

end Generated

theorem normalize [CharP K p] (s : Stable M x p f) (hp : 2 ≤ p)
    (hf : f ≠ 0) (deg : f.natDegree ≤ 3)
    (small : b < p) (fit : h+2*(b+2) < p*(b+1))
    (mem : P ∈ M) (ne : P ≠ 0) (bound : Bound p h P) :
    ∃ A ∈ M, Bound p (h+2*(b+1)) A ∧ atX x A = 1 := by
  obtain ⟨k,lo,hi,flat⟩ := plateau M x fit
  have u : P.natDegree < p := by
    suffices P.natDegree < b+1 by omega
    by_contra! a
    have := bound.total ne
    have := Nat.mul_le_mul_left p a
    omega
  have g := Generated.low mem (bound.mono lo)
  obtain ⟨a,nz,c⟩ := Generated.constant le_rfl s hp hf deg flat g ne u
  obtain ⟨A,m,v,e⟩ := Generated.unit s a nz c
  exact ⟨A,m,v.mono hi,e⟩

#print axioms normalize
end ErdosWoods.Three.Orders
