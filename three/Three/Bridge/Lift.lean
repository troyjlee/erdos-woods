import Three.Bridge.Target
import Three.Bridge.FibreLift
import P.M51259

/-!
# An integral parameter with the target Witt coordinates

Avoiding the cubic product makes all three monomial factors units
modulo p². Together with the inverse of q this supplies integer
representatives of the six parameters.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open Simultaneous Threshold Ambient WittVector
open Blocks.Data
open Grouped (Data level weight)

variable {K : Type} [Field K] {p N q : ℕ} [Fact p.Prime] {t : ℤ}

theorem covered (a : Data N) (hq : 1 < q) (hn : 2 ≤ N)
    (avoid : ¬p ∣ Grouped.cubic N) (ht : Inverse q p t) :
    ∃ u : Fin 6 → ZMod (p^2), IsUnit (Fibre.S₀ u) ∧ IsUnit (Fibre.base u 2) ∧
      ∀ i, (special a q t i : ZMod (p^2)) = Fibre.site (weight a.row) u i := by
  let R := ZMod (p^2)
  let y : R := t
  let w := weight a.row
  have he : (q : R) * y = 1 := by
    have h : (q:ℤ)*t ≡ 1 [ZMOD ((p^2:ℕ):ℤ)] := by rw [Nat.cast_pow]; exact ht
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff _ _ _).2 h
  have hy : IsUnit y := IsUnit.of_mul_eq_one_right q he
  have hs : IsUnit (S q N y) := hy.pow _
  have hx : IsUnit (Grouped.monomial w (Grouped.X a q y)) := by
    have h : IsUnit (Grouped.monomial (Grouped.coins a.row) (a.X q y)) := by
      unfold X
      erw [Grouped.change_base y (Grouped.coins a.row) (a.exponent q) a.B]
      refine IsUnit.mul ?_ (hy.pow _)
      change IsUnit ((Grouped.bucket.primary a.row a.B):R)
      rw [a.prod]
      exact ((ZMod.isUnit_iff_coprime _ _).2
        (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr avoid).symm.pow_right 2))
    exact (Grouped.gather_full a.row (a.X q y)).symm ▸ h
  obtain ⟨u,h⟩ := Fibre.covers w (Grouped.valid a.row).1 (Grouped.ranges a.row).2.1.1
    (Grouped.positive a.row 2) (Grouped.X a q y) (Grouped.Z a q y) (S q N y) (Y q N y)
    (Grouped.T a q y) (Grouped.V a q y) (a.W q y) (Grouped.primary_eq a hq hn y)
    (Grouped.unit_eq a y he) (Grouped.remove_eq a q y) hs hx
  have hs' : Fibre.S₀ u = S q N y := congrFun h .s
  have h1 : IsUnit (Grouped.X a q y 1) := by
    rw [Fibre.monomial w (Grouped.valid a.row).1] at hx
    exact (isUnit_pow_iff (Grouped.positive a.row 1).ne').mp
      (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hx))
  have ux : Fibre.base u 0 * Fibre.base u 2 = Grouped.X a q y 1 := congrFun h (.x 1)
  have h2 : IsUnit (Fibre.base u 2) :=
    isUnit_of_mul_isUnit_right (ux.symm ▸ h1 : IsUnit (Fibre.base u 0 * Fibre.base u 2))
  refine ⟨u,hs'.symm ▸ hs,h2,fun i => ?_⟩
  change _ = Fibre.site w u i
  rw [h]
  cases i with
  | x j =>
    change _ = Grouped.monomial (Grouped.face j) (a.X q y)
    rw [Grouped.raw_eq]
    simp [special,num,den,R,y]
  | z j =>
    change _ = Grouped.monomial (Grouped.back j) (a.X q y)
    rw [Grouped.raw_eq]
    simp [special,num,den,R,y]
  | _ => simp [special,num,den,assemble,S,Y,W,Grouped.T,Grouped.V,y,R]

private theorem represented (a : Data N) (hq : 1 < q) (hn : 2 ≤ N)
    (avoid : ¬p ∣ Grouped.cubic N) (ht : Inverse q p t) :
    ∃ z : Params, ∀ i, (special a q t i : ZMod (p^2)) =
      identify (graph (weight a.row)) z i := by
  let R := ZMod (p^2)
  let w := weight a.row
  obtain ⟨u,_,_,h⟩ := covered a hq hn avoid ht
  let z : Params := fun j => (u j).val
  have hz : Int.castRingHom R ∘ z = u := by
    ext j
    simp [z,R]
  refine ⟨z,fun i => ?_⟩
  rw [identify_graph]
  change _ = Int.castRingHom R (Fibre.site w z i)
  rw [Fibre.site_map,hz]
  exact h i


theorem exists_lift [CharP K p] (a : Data N) (hq : 1 < q) (hn : 2 ≤ N)
    (avoid : ¬p ∣ Grouped.cubic N) (ht : Inverse q p t) :
    ∃ z : Params, ∀ i, truncate (depth i) (lift p K (special a q t) i) =
      truncate (depth i) (lift p K (identify (graph (weight a.row)) z) i) := by
  obtain ⟨z,hz⟩ := represented a hq hn avoid ht
  refine ⟨z,fun i => w403962.w053878 (depth i) ?_⟩
  apply Int.modEq_iff_dvd.mpr
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp (hz i)
  rw [Nat.cast_pow] at h
  exact (pow_dvd_pow (p:ℤ) (depth_le i)).trans h.dvd

#print axioms exists_lift
end ErdosWoods.Three.Bridge
