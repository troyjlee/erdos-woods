import SelectedPivot
import SelectedBlock

/-!
# Relative volume by expansion of histories

After a full block, the discrepancy between the product of the lifted
parameters and the relative parameter is just a unit in the first
column. Conjugating the next determinant-one transformation by this
rescaling absorbs the discrepancy. The cost less the interaction is
therefore multiplied by the degree, for any multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

variable (m : Restriction f P Q) {D : Slot p F → Pairing P.R}
  {L : List (Slot p F)} {T A B M : Pairing P.R} {i : Slot p F}
  {u : Q.Rˣ} {z : ℝ}

theorem ready_block (k : Pivot P D L T i M A B)
    (h : Ready Q (liftRows m D) (expand f L) (m.map.mapMatrix T * dilate u.val) z)
    {C : List (Slot p E)} (hn : C.Nodup) (hc : ∀ j ∈ C, restrictSlot f j = i) :
    Ready Q (liftRows m D) (C ++ expand f L)
      (m.map.mapMatrix (T*A) * dilate (markers Q C * u.val))
      (z + C.length * (first P D i (M*A) - prior P i L)) := by
  induction C with
  | nil =>
    have ha := h.rotate (A:=m.map.mapMatrix A) (B:=m.map.mapMatrix B)
      (by rw [← map_mul,k.left,map_one]) (by rw [← map_mul,k.right,map_one])
      (by rw [← RingHom.map_det,k.det,map_one])
    simpa [markers,map_mul] using ha
  | cons j C ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp hn
    have ht := ih hn (fun v hv => hc v (List.mem_cons_of_mem _ hv))
    obtain ⟨W,hf,hd,hx,hy,hz⟩ := lift_pivot m k u (hc j List.mem_cons_self) fresh
    have hh := ht.next hf hd hx hy
    have hm : dilate (markers Q C * u.val) * raise Q j 1 =
        dilate (markers Q (j::C) * u.val) := by
      rw [← dilate_raise, pow_one, ← dilate_mul]
      change dilate (markers Q C * u.val * Q.eta j) = dilate (Q.eta j * markers Q C * u.val)
      rw [mul_comm _ (Q.eta j), mul_assoc]
    rw [mul_assoc,hm,hz] at hh
    rw [List.cons_append,List.length_cons,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact hh

variable {d : ℕ} (hd : ∀ i : Slot p F, (block f i).length = d)
  {x : ℝ} {y : ℕ → ℝ}
include hd in
theorem ready_expand (H : History P D L T x y) :
    ∃ u : Q.Rˣ, Ready Q (liftRows m D) (expand f L)
      (m.map.mapMatrix T * dilate u.val) (d * (x - interaction P L)) := by
  induction H with
  | start =>
    exact ⟨1,by simpa using Ready.one Q (liftRows m D)⟩
  | @append L T x y i M A B H k ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := m.eta i
    have hh := ready_block m k hu (block_nodup f i) (fun _ h => mem_block.mp h)
    refine ⟨v⁻¹*u,?_⟩
    have hm : m.map.mapMatrix (T*A*raise P i 1) * dilate (v⁻¹*u).val =
        m.map.mapMatrix (T*A) * dilate (markers Q (block f i) * u.val) := by
      rw [map_mul,mul_assoc,← dilate_raise,pow_one,map_dilate,hv,← dilate_mul,
        Units.val_mul, mul_assoc,← mul_assoc v.val,Units.mul_inv,one_mul]
    rw [hd] at hh
    rw [hm,expand_cons,interaction_cons]
    convert hh using 1
    ring

include hd in
theorem reduced_expand (H : History P D L T x y) :
    ∃ U y', History Q (liftRows m D) (expand f L) U
      (d * (x - interaction P L) + interaction Q (expand f L)) y' := by
  obtain ⟨_,U,y',_,_,hh,_⟩ := ready_expand m hd H
  exact ⟨U,y',hh⟩

include hd in
theorem history_expand [IsGalois ℚ E] (h : Homogeneous Q) (H : History P D L T x y) :
    ∃ U y', History Q (liftRows m D) (expand f L) U
      (d * (x + correction E P L)) y' := by
  obtain ⟨U,y',hh⟩ := reduced_expand m hd H
  rw [interaction_expand m h hd] at hh
  refine ⟨U,y',?_⟩
  convert hh using 1
  ring

end ErdosWoods.Comparison.Orders.Descent
