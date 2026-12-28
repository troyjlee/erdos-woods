import Three.Bridge.Fibres

/-!
# Solving for the parameters when s and the noninitial monomial are units
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Bridge.Fibre
open Simultaneous Threshold Ambient
open Grouped (Slot Row)
variable {R : Type} [CommRing R]

theorem covers (w : Slot → ℕ) (hw : w 0 = 1) (hb : 2 ≤ w 1) (hc : 1 ≤ w 2)
    (x z : Slot → R) (s y t v d : R)
    (h₁ : y^3 = y*s^110 + Grouped.monomial w x)
    (h₂ : s^10*t + d*v = 1)
    (h₃ : ∀ j, Grouped.monomial (Grouped.remove w j) x = d * z j)
    (hs : IsUnit s) (hx : IsUnit (Grouped.monomial w x)) :
    ∃ u, site w u = assemble x z s y t v d := by
  let A := x 1 ^ w 1 * x 2 ^ w 2
  rw [monomial w hw] at hx h₁
  have ha : IsUnit A := isUnit_of_mul_isUnit_right hx
  have h₀ : A = d * z 0 := by
    simpa [A,Grouped.monomial,Grouped.remove,Fin.prod_univ_three,hw] using h₃ 0
  have hd : IsUnit d := isUnit_of_mul_isUnit_left (h₀ ▸ ha : IsUnit (d * z 0))
  have hz : IsUnit (z 0) := isUnit_of_mul_isUnit_right (h₀ ▸ ha : IsUnit (d * z 0))
  have h1 : IsUnit (x 1) := (isUnit_pow_iff (show w 1 ≠ 0 by omega)).mp
    (isUnit_of_mul_isUnit_left (x:=x 1 ^ w 1) ha)
  have h2 : IsUnit (x 2) := (isUnit_pow_iff (show w 2 ≠ 0 by omega)).mp
    (isUnit_of_mul_isUnit_right (y:=x 2 ^ w 2) ha)
  obtain ⟨a,he⟩ := ha.exists_right_inv
  obtain ⟨b,hf⟩ := (h1.mul h2).exists_right_inv
  obtain ⟨r,hr⟩ := hs.exists_right_inv
  obtain ⟨f,hf₁₀⟩ := (hs.pow 10).exists_right_inv
  let ψ := z 0 * b
  have hψ : ψ * (x 1 * x 2) = z 0 := by unfold ψ; rw [ mul_assoc, mul_comm b, hf,mul_one]
  have hψu : IsUnit ψ := isUnit_of_mul_isUnit_left (hψ.symm ▸ hz : IsUnit (ψ * (x 1*x 2)))
  obtain ⟨c,hg⟩ := hψu.exists_right_inv
  let q := jet s ![r*(x 1*c-1),r*(x 2-1),r*(ψ-1)] 9 (factors (wp w))
  let u : Fin 6 → R := ![a*y,r*(x 1*c-1),r*(x 2-1),r*(ψ-1),s-1,f*(v-q)]
  have us : S₀ u = s := by
    change 1 + (s - 1) = s
    ring
  have eq (k : R) : 1 + S₀ u * (r*(k-1)) = k := by
    rw [us,← mul_assoc,hr]; ring
  have u₀ : base u 0 = x 1 * c := eq _
  have u₁ : base u 1 = x 2 := eq _
  have u₂ : base u 2 = ψ := eq _
  have uv : V w u = v := by
    rw [V,us]
    change q + s^10 * (f * (v-q)) = _
    rw [← mul_assoc,hf₁₀]; ring
  have ub₁ : coord w u 1 = x 1 := by
    change base u 0 * base u 2 = x 1
    rw [u₀,u₂,mul_assoc,mul_comm c,hg,mul_one]
  have ub₂ : coord w u 2 = x 2 := u₁
  have ub : B w u = A := by
    change B w u = x 1 ^ w 1 * x 2 ^ w 2
    rw [← ub₁,← ub₂]
    simp [coord,B,Grouped.monomial,bp,Fin.prod_univ_three,mul_pow]
    ring
  have uy : Y w u = y := by
    rw [Y,ub]
    change A * (a*y) = y
    rw [←mul_assoc,he,one_mul]
  have uk : coord w u = x := by
    ext i
    fin_cases i
    · apply ha.mul_right_cancel
      have ht := vanishes w hw u
      rw [uy,us,primary w hw,ub] at ht
      exact (sub_eq_zero.mp ht).symm.trans (sub_eq_iff_eq_add'.mpr h₁)
    · exact ub₁
    exact ub₂
  have uz : complement w u 0 = z 0 := by
    change base u 2 * (coord w u 1 * coord w u 2) = z 0
    rw [u₂,uk,hψ]
  have ud : W w u = d := by
    apply hz.mul_right_cancel
    have hh := cofactors w hw hb hc u 0
    rw [uk,uz,h₃] at hh
    exact hh.symm
  have uz' : complement w u = z := by
    ext j
    apply hd.mul_left_cancel
    have hh := cofactors w hw hb hc u j
    rw [uk,ud,h₃] at hh
    exact hh.symm
  have ut : T w u = t := by
    apply (hs.pow 10).mul_left_cancel
    have ht := unit w u
    rw [us,uv,ud] at ht
    exact add_right_cancel (ht.trans h₂.symm)
  exact ⟨u,by rw [site,uk,uz',us,uy,ut,uv,ud]⟩

#print axioms covers
end ErdosWoods.Three.Bridge.Fibre
