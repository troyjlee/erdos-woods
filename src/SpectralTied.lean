import SpectralSequence
import SpectralRestoreLog

/-!
# An exact change of basis when all orders coincide
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n k : ℕ} {u v a b : ℝ}
  {A : Scene E X α} {B : Scene E X β} {C : Scene E X γ}
  {W : Set (AbsoluteValue E ℝ)}

open Matrix

namespace Adapted
variable {q : ι → ℕ}

def tied (M : Matrix ι ι E) (hq : ∀ i j, q i = q j) : Adapted E q q where
  e := Equiv.refl ι
  order _ := rfl
  M := M
  higher i j h := ((hq j i).not_lt h).elim

omit [Fintype X] in
theorem tied_volume (M : Matrix ι ι E) (hq : ∀ i j, q i = q j)
    (hd : M.det = 1) : (tied M hq).UnitVolume := by
  intro j
  by_cases h : ∀ i, j ≤ q i
  · let e : ι ≃ Active q j := ⟨fun i => ⟨i,h i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [volume_reindex _ _ e,show ((tied M hq).minor j).submatrix e e = M from rfl,hd,one_pow]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    let _ : IsEmpty (Active q j) := ⟨fun k => not_le.mpr hi ((hq k.val i) ▸ k.property)⟩
    rw [volume,det_isEmpty,one_pow]

end Adapted

namespace Move
variable (U : Scene E X α) (hq : ∀ x i j, U.order x i = U.order x j)
  (hd : ∀ x, (U.rows x).det = 1)

def rotate : Move (packets E U.order) U (fun _ _ => False) where
  L := 1
  T x := Adapted.tied (U.rows x) (hq x)
  regular x := (Adapted.tied_volume _ _ (hd x)).regular
  leading x i j _ := by simp [packets,Adapted.tied]

omit [Fintype X] in
theorem rotate_unit : (rotate U hq hd).UnitVolume :=
  fun x => Adapted.tied_volume _ (hq x) (hd x)

end Move

namespace Paid
variable (U : Scene E X α) (hq : ∀ x i j, U.order x i = U.order x j)
  (hd : ∀ x, (U.rows x).det = 1)

include hq hd
theorem rotate : Paid P c W (packets E U.order) U 0 1 0 := by
  let Z := Move.identity (blank E X) (fun _ _ => False)
  have hs : ∀ i j, splitRel (fun _ _ => False) (fun _ _ => False) i j →
      prior (κ:=α) (J:=Empty) Empty.elim i j := by
    rintro (i|i) (j|j) h <;> contradiction
  let F : Process (packets E U.order) U (voidOrder X) (voidOrder X) :=
    ⟨Empty.elim,((Move.rotate U hq hd).pair Z).weaken hs,
      ((Move.rotate_unit U hq hd).pair (Move.unit_identity _ _)).weaken hs⟩
  refine ⟨Recipe.ofProcess F,?_,?_,?_,?_,?_⟩
  · intros; simp
  · simp
  · intros; simp
  · intro w hw
    have hr : (Move.rotate U hq hd).Bounded w 1 := Controls.identity w α
    have hz : Z.Bounded w 1 := Move.bounded_identity _ _
    have hh := (hr.pair hz).weaken hs
    rw [max_self] at hh
    exact hh
  · simp

#print axioms rotate
end Paid
end ErdosWoods.Comparison.Orders.Filtration
