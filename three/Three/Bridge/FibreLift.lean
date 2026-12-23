import Three.Bridge.Fibres

/-!
# Solving for the parameters when s and the noninitial monomial are units
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Bridge.Fibre
open Simultaneous Threshold Ambient
open Blocks (Slot Row)
variable {R : Type} [CommRing R]

theorem covers (w : Slot → ℕ) (hw : w 0 = 1) (x : Slot → R) (s y t v : R)
    (h₁ : y^3 = y*s^110 + Blocks.monomial w x)
    (h₂ : s*t + Blocks.monomial (fun i => w i - 1) x * v = 1)
    (hs : IsUnit s) (hx : IsUnit (Blocks.monomial w x)) :
    ∃ u, site w u = assemble w x s y t v := by
  let A := ∏ i ∈ tail, x i ^ w i
  rw [monomial w hw] at hx h₁
  have ha : IsUnit A := isUnit_of_mul_isUnit_right hx
  obtain ⟨a,he⟩ := ha.exists_right_inv
  obtain ⟨r,hr⟩ := hs.exists_right_inv
  let z : Slot → R := fun i => if i = 0 then a*y else r*(x i - 1)
  let b : Fin 2 → R := ![s - 1, r*(v - 1)]
  let u : Fin 8 → R := Fin.append z b
  have us : S₀ u = s := by
    change 1 + (s - 1) = s
    ring
  have uv : V u = v := by
    rw [V,us]
    change 1 + s * (r * (v - 1)) = v
    rw [← mul_assoc,hr]
    ring
  have ux (i : Slot) (hi : i ∈ tail) : base u i = x i := by
    rw [base,us,show u (Fin.castAdd 2 i) = z i from Fin.append_left z b i]
    simp only [z,(Finset.mem_erase.mp hi).1,↓reduceIte,← mul_assoc,hr]
    ring
  have ub : B w u = A := Finset.prod_congr rfl fun i hi => by rw [ux i hi]
  have uy : Y w u = y := by
    rw [Y,ub]
    change A * (a*y) = y
    rw [←mul_assoc,he,one_mul]
  have uk : coord w u = x := by
    ext i
    by_cases h : i = 0
    · subst i
      apply ha.mul_right_cancel
      have hz := (vanishes w hw u).1
      rw [site,assemble,uy,us,primary w hw,ub] at hz
      rw [show coord w u 0 = X₀ w u by simp [coord]]
      exact (sub_eq_zero.mp hz).symm.trans
        (sub_eq_iff_eq_add'.mpr h₁)
    · simpa [coord,h] using ux i (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  have ut : T w u = t := by
    apply hs.mul_left_cancel
    have hz := (vanishes w hw u).2
    rw [site,assemble,us,uv,uk,sub_eq_zero] at hz
    exact add_right_cancel (hz.trans h₂.symm)
  exact ⟨u,by rw [site,uk,us,uy,ut,uv]⟩

end ErdosWoods.Three.Bridge.Fibre
