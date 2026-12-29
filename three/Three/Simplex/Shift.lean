import Three.Simplex.Zone

/-!
# Moving one simplex window to the next

Use the coordinate transport of P.M43350. Subtracting the new
offset leaves the entire vector of displacements unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Simplex
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w478944)
open w357961.w560388.w846893 (v973332)
open private w962067 from P.M43350

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem carry (Z : w404550 p dep) (P : w478944) (D : Finset (v973332 dep))
    (I : Finset (v973332 dep)) (β : v973332 dep) (hβ : β ∉ I) :
    (Z.G.v121055 (lattice p P D (offset P I))).v945542 (Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ≤
      Z.G.v121055 (lattice p P D (offset P (insert β I))) := by
  let h := ⌈P.N⌉₊
  refine (Z.G.w651474 (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.w020777 ?_)
  · rw [w962067, mul_assoc, w962067, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ -
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    let t' := t + (p ^ β.1.2 * h) • Pi.single β 1
    have e : ∀ i, w614340 p t' i - offset P (insert β I) i = w614340 p t i - offset P I i := by
      intro i
      rcases eq_or_ne i β with rfl | hn
      · have hx : w614340 p t' i = w614340 p t i + h := by
          simp only [t',w614340, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          push_cast
          field_simp
        simp only [hx, offset,h,Finset.mem_insert_self, hβ, ite_true, ite_false,
          sub_zero,add_sub_cancel_right]
      · simp [offset,t',w614340,hn]
    change w614340 p t' ∈ zone P 3 (offset P (insert β I)) D
    change w614340 p t ∈ zone P 3 (offset P I) D at ht
    simp only [zone,Set.mem_ofPred_eq,e]
    exact ht

end ErdosWoods.Three.Simplex
