import LocalFrame
import SelectedLift
import SelectedScale

/-!
# Integral arithmetic matrices representing the marks

Complete a nonzero row over E to a determinant-one pair and clear
both rows by the same rational integer. Every inverse Galois pullback
therefore has the same square determinant. Reading the pulled pair
at its own automorphism recovers the original integral pair.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {E : Type*} [Field E] [NumberField E]

namespace FlagBasis

omit [NumberField E] in
theorem complete (x : Fin 2 → E) (h : x ≠ 0) :
    ∃ B : FlagBasis E, B.direct 0 = x := by
  have base (B : FlagBasis E) (ha : B.a = x 0) (hb : B.b = x 1) : B.direct 0 = x := by
    ext i
    fin_cases i <;> assumption
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro e
      apply h
      ext i
      fin_cases i <;> assumption
    exact ⟨⟨x 0,x 1,-(x 1)⁻¹,0,by simp [h₁]⟩,base _ rfl rfl⟩
  exact ⟨⟨x 0,x 1,0,(x 0)⁻¹,by simp [h₀]⟩,base _ rfl rfl⟩

end FlagBasis

/-- One pair and its common integral multiplier. -/
structure IntegralPair (x : Fin 2 → E) where
  basis : FlagBasis E
  first : basis.direct 0 = x
  scale : ℤ
  scale_ne : scale ≠ 0
  rows : Pairing (𝓞 E)
  value (i j : Fin 2) : (rows i j:E) = (scale:E) * basis.direct i j

namespace IntegralPair
variable {x : Fin 2 → E}

theorem exists_pair (hx : x ≠ 0) : Nonempty (IntegralPair x) := by
  obtain ⟨B,hB⟩ := FlagBasis.complete x hx
  let f (a : Fin 2 × Fin 2) := B.direct a.1 a.2
  have : Algebra.IsAlgebraic ℤ E :=
    (IsFractionRing.comap_isAlgebraic_iff (K:=ℚ)).mpr (NumberField.isAlgebraic E)
  obtain ⟨m,hm,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image f)
  have hint (i j : Fin 2) : IsIntegral ℤ ((m:E)*B.direct i j) := by
    rw [← zsmul_eq_mul]
    exact h (f (i,j)) (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  exact ⟨B,hB,m,hm,Matrix.of fun i j => ⟨_,hint i j⟩,fun _ _ => rfl⟩

def make (hx : x ≠ 0) : IntegralPair x := (exists_pair hx).some

variable (C : IntegralPair x)
theorem scale_cast : (C.scale:E) ≠ 0 := Int.cast_ne_zero.mpr C.scale_ne

omit [NumberField E] in
theorem first_value (j : Fin 2) : (C.rows 0 j:E) = (C.scale:E) * x j := by
  rw [C.value,C.first]

theorem det : C.rows.det = (C.scale:𝓞 E)^2 := by
  have ht := C.basis.det_direct
  rw [Matrix.det_fin_two] at ht ⊢
  apply (IsFractionRing.injective (𝓞 E) E)
  rw [map_sub,map_mul,map_mul,map_pow,map_intCast]
  change (C.rows 0 0:E) * (C.rows 1 1:E) - (C.rows 0 1:E) * (C.rows 1 0:E) = _
  simp only [C.value]
  linear_combination (C.scale:E)^2 * ht

def pull (g : Gal(E/ℚ)) : Pairing (𝓞 E) :=
  (RingOfIntegers.mapRingHom g.symm.toRingEquiv.toRingHom).mapMatrix C.rows

theorem pull_det (g : Gal(E/ℚ)) : (C.pull g).det = (C.scale:𝓞 E)^2 := by
  rw [pull,← RingHom.map_det,C.det,map_pow,map_intCast]

theorem pull_value (g : Gal(E/ℚ)) (i j : Fin 2) :
    g (C.pull g i j:E) = (C.rows i j:E) := g.apply_symm_apply _

theorem pull_ne (g : Gal(E/ℚ)) : (C.pull g).det ≠ 0 := by
  rw [C.pull_det]
  exact pow_ne_zero _ (Int.cast_ne_zero.mpr C.scale_ne)

theorem pull_first (g : Gal(E/ℚ)) (j : Fin 2) :
    (C.pull g 0 j:E) = (C.scale:E) * g.symm (x j) := by
  apply g.injective
  rw [C.pull_value,C.first_value,map_mul,map_intCast,g.apply_symm_apply]

theorem pull_height (g : Gal(E/ℚ)) {z : E} (hz : z⁻¹-z ≠ 0) (hx : x ≠ 0) :
    Selected.height z (fun j => (C.pull g 0 j:E)) =
      Selected.height z (fun j => g.symm (x j)) := by
  simp only [C.pull_first g]
  apply Selected.height_scale hz _ C.scale_cast
  intro he
  apply hx
  ext i
  exact g.symm.injective ((congrFun he i).trans (map_zero _).symm)

#print axioms pull_det
#print axioms pull_height
end IntegralPair
end ErdosWoods.Comparison.Orders
