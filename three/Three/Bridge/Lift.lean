import Three.Bridge.Target
import Three.Bridge.FibreLift
import P.M51259

/-!
# An integral parameter with the target Witt coordinates

Avoiding the cubic product makes all six monomial factors units
modulo p². Together with the inverse of q this supplies integer
representatives of the eight parameters.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open Simultaneous Threshold Ambient WittVector
open Blocks.Data
open Blocks (Data level weight)

variable {K : Type} [Field K] {p N q : ℕ} [Fact p.Prime] {t : ℤ}

private theorem represented (a : Data N) (hq : 1 < q) (hn : 2 ≤ N)
    (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) :
    ∃ z : Params, ∀ i, (special a q t i : ZMod (p^2)) =
      identify (graph (weight a.row)) z i := by
  let R := ZMod (p^2)
  let y : R := t
  let w := weight a.row
  have he : (q : R) * y = 1 := by
    have h : (q:ℤ)*t ≡ 1 [ZMOD ((p^2:ℕ):ℤ)] := by rw [Nat.cast_pow]; exact ht
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff _ _ _).2 h
  have hy : IsUnit y := IsUnit.of_mul_eq_one_right q he
  have hs : IsUnit (S q N y) := hy.pow _
  have hx : IsUnit (Blocks.monomial w (a.X q y)) := by
    unfold X
    rw [Blocks.change_base]
    change IsUnit ((Blocks.primary a.row a.B:R) * _)
    rw [a.prod]
    exact ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr avoid).symm.pow_right 2)).mul (hy.pow _)
  have h₁ := a.primary_eq hq hn y
  have h₂ : S q N y * a.T q y + Blocks.monomial (fun i => w i - 1) (a.X q y) * a.V q y = 1 := by
    rw [show Blocks.monomial (fun i => w i - 1) (a.X q y) = a.W q y from a.repeated_eq q y]
    exact a.unit_eq y he
  obtain ⟨u,h⟩ := Fibre.covers w (Blocks.valid _).1 (a.X q y) (S q N y) (Y q N y)
    (a.T q y) (a.V q y) h₁ h₂ hs hx
  let z : Params := fun j => (u j).val
  have hz : Int.castRingHom R ∘ z = u := by
    ext j
    simp [z,R]
  refine ⟨z,fun i => ?_⟩
  rw [identify_graph]
  change _ = Int.castRingHom R (Fibre.site w z i)
  rw [Fibre.site_map,hz,h]
  cases i with
  | r =>
    rw [assemble,h₁,add_sub_cancel_left,sub_self]
    simp [special,num]
  | v =>
    rw [assemble,h₂,sub_self]
    simp [special,num]
  | W =>
    rw [assemble,show Blocks.monomial (fun i => w i - 1) (a.X q y) = a.W q y from a.repeated_eq q y]
    simp [special,num,den,W,y,R]
  | _ => simp [special,num,den,assemble,S,Y,X,T,V,y,R]

theorem exists_lift [CharP K p] (a : Data N) (hq : 1 < q) (hn : 2 ≤ N)
    (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) :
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
