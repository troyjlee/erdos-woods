import Three.Bridge.Fibres

/-!
# Moving the extra factor without changing the long coordinates

Fix S, Y and the three X coordinates. At any new parameter j with
1 + Sj a unit, the first base can absorb the change of factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Bridge.Fibre
open Ambient
open ErdosWoods.Three.Grouped (Slot)

variable {R : Type} [CommRing R] {w : Slot → ℕ}
  {u v : Fin 6 → R}

structure Fixed (w : Slot → ℕ) (u v : Fin 6 → R) : Prop where
  s : S₀ v = S₀ u
  y : Y w v = Y w u
  x : coord w v = coord w u
  last : V w v = V w u

theorem Fixed.refl (w : Slot → ℕ) (u : Fin 6 → R) : Fixed w u u := ⟨rfl,rfl,rfl,rfl⟩

theorem Fixed.long (h : Fixed w u v) (i : Axis) (hi : depth i ≠ 1) :
    site w u i = site w v i := by
  cases i <;> simp [site,assemble,depth,h.s,h.y,h.x] at *

theorem adjust (w : Slot → ℕ) (hs : IsUnit (S₀ u)) (j : R)
    (hj : IsUnit (1 + S₀ u * j)) :
    ∃ v : Fin 6 → R, v 3 = j ∧ Fixed w u v := by
  obtain ⟨a,ha⟩ := hs.exists_right_inv
  obtain ⟨r,hr⟩ := (hs.pow 10).exists_right_inv
  obtain ⟨c,hc⟩ := hj.exists_right_inv
  let γ := a * (coord w u 1 * c - 1)
  let z := jet (S₀ u) ![γ,u 2,j] 9 (factors (wp w))
  let v : Fin 6 → R := ![u 0, γ, u 2, j, u 4, r*(V w u - z)]
  have hs : S₀ v = S₀ u := rfl
  have hz : base v 0 = coord w u 1 * c := by
    change 1 + S₀ u * (a * (coord w u 1 * c - 1)) = _
    rw [← mul_assoc,ha]
    ring
  have ht : base v 2 = 1 + S₀ u * j := rfl
  have hx : base v 0 * base v 2 = base u 0 * base u 2 := by
    rw [hz,ht,mul_assoc,mul_comm c,hc,mul_one]
    rfl
  have hb : B w v = B w u := by
    have e (t : Fin 6 → R) : B w t =
        (base t 0 * base t 2)^w 1 * (base t 1)^w 2 := by
      simp [B,Grouped.monomial,bp,Fin.prod_univ_three,mul_pow]
      ring
    rw [e,e,hx]
    rfl
  have hy : Y w v = Y w u := by rw [Y,Y,hb]; rfl
  have hv : V w v = V w u := by
    change z + S₀ u ^ 10 * (r * (V w u - z)) = _
    rw [← mul_assoc,hr]; ring
  refine ⟨v,rfl,hs,hy,?_,hv⟩
  ext i
  fin_cases i
  · change X₀ w v = X₀ w u
    rw [X₀,X₀,hy]
    rfl
  · exact hx
  rfl

theorem Fixed.product (h : Fixed w u v) (hb : 2 ≤ w 1) :
    base v 2 * W w v = base u 2 * W w u := by
  have e (t : Fin 6 → R) :
      base t 2 * W w t = coord w t 1 ^ (w 1-1) * coord w t 2 ^ (w 2-1) := by
    change _ = (base t 0 * base t 2) ^ (w 1-1) * base t 1 ^ (w 2-1)
    rw [mul_pow,show w 1-1 = w 1-2+1 by omega, pow_succ (base t 2)]
    simp [W,Grouped.monomial,wp,Fin.prod_univ_three,show w 1-1 = w 1-2+1 by omega]
    ring
  rw [e,e,h.x]

#print axioms adjust
end ErdosWoods.Three.Bridge.Fibre
