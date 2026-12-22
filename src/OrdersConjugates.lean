import OrdersEscape

/-!
# Progressions meeting only free Galois orbits outside a finite set
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

open Finset

namespace Progression
variable (v : FinPlace K) {n j i : ℕ}

open Filter

theorem generator (K : Type) [Field K] [NumberField K] :
    ∃ z : 𝓞 K, Function.Injective (fun τ : Gal(K/ℚ) => τ • z) := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ K
  have hz' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ z)
  obtain ⟨d,hd,hi⟩ := hz'.exists_integral_multiple
  refine ⟨⟨_,hi⟩,fun σ τ h => ?_⟩
  have h' : σ (d • z) = τ (d • z) := congrArg Subtype.val h
  rw [zsmul_eq_mul,map_mul,map_mul,map_intCast,map_intCast] at h'
  have h₀ := mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) h'
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {z} := by rw [hz];trivial
  refine IntermediateField.adjoin_induction ℚ (p:=fun y _ => σ y = τ y)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (rfl : y = z); exact h₀
  · intro y; rw [AlgEquiv.commutes,AlgEquiv.commutes]
  · intro _ _ _ _ h₁ h₂; rw [map_add,map_add,h₁,h₂]
  · intro _ _ h; rw [map_inv₀,map_inv₀,h]
  · intro _ _ _ _ h₁ h₂; rw [map_mul,map_mul,h₁,h₂]

def Unmixed (v : FinPlace K) (z : 𝓞 K) : Prop :=
  ∀ g : Gal(K/ℚ), g ≠ 1 → g • z - z ∉ v.asIdeal

variable {z : 𝓞 K}

theorem good (hz : Function.Injective (fun τ : Gal(K/ℚ) => τ • z)) :
    ∀ᶠ v : FinPlace K in cofinite, Unmixed v z := by
  apply eventually_all.mpr
  intro g
  by_cases hg : g = 1
  · exact Eventually.of_forall fun _ h => (h hg).elim
  have hn : g • z - z ≠ 0 := sub_ne_zero.mpr (by simpa using hz.ne hg)
  have hx : ((g • z - z : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hn
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hx)] with w hw
  exact fun _ => (w.abv_eq_one_iff _).mp hw

theorem free {v : FinPlace K} (hv : Unmixed v z)
    (h : (i:𝓞 K)-z ∈ v.asIdeal) :
    Function.Injective (fun τ : Gal(K/ℚ) => τ • v) := by
  intro a b he
  change a • v = b • v at he
  have he' : (b⁻¹*a : Gal(K/ℚ)) • v = v := by rw [mul_smul,he,inv_smul_smul]
  suffices b⁻¹ * a = 1 from inv_mul_eq_one.mp this |>.symm
  by_contra hne
  have he'' : (b⁻¹*a : Gal(K/ℚ))⁻¹ • v = v :=
    inv_smul_eq_iff.mpr he'.symm
  have hs : (i:𝓞 K)-z ∈ ((b⁻¹*a : Gal(K/ℚ))⁻¹ • v).asIdeal := he''.symm ▸ h
  change (b⁻¹*a : Gal(K/ℚ))⁻¹⁻¹ • ((i:𝓞 K)-z) ∈ v.asIdeal at hs
  have hn (g : Gal(K/ℚ)) : g • (i:𝓞 K) = i := by
    apply RingOfIntegers.ext
    change g ((i:𝓞 K) : K) = ((i:𝓞 K):K)
    simp
  rw [inv_inv,smul_sub,hn] at hs
  exact hv _ hne (by simpa using v.asIdeal.sub_mem h hs)

#print axioms generator
#print axioms free
end Progression
end ErdosWoods.Comparison.Orders.Tree
