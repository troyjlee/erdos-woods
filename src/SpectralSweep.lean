import SpectralActive

/-!
# Carrying out one phase of the clipping construction
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}
variable {Y : Type} {K Z : ℕ} {S : Schedule X G I m}
  {P : Extension X Y (Rows (2*m)) K d Z} {c : X → X → ℝ}
variable {E : Type} [Field E] {W : Set (AbsoluteValue E ℝ)} {a : ℝ}

namespace Design
open Extension.Request

variable [Fintype X] (D : Design S P) {F : Frames E I m}
  (hd : D.Compatible c) (hc : S.Supported c) (hf : F.Bound W a)

def uses (K : ℕ) := 8*K+6 + (8*K+6)
def growth (K : ℕ) (a : ℝ) := (2:ℝ)^(8*K+6)*((a+1)*2^(8*K+6))
def loss (P : Extension X Y (Rows (2*m)) K d Z) (c : X → X → ℝ) :=
  6 * overhead c P + 6 * overhead c P

private theorem one_change (ι E : Type) [Field E] (da db : DecidableEq ι) :
    (letI := da; (1 : Matrix ι ι E)) = (letI := db; (1 : Matrix ι ι E)) := by
  rw [Subsingleton.elim da db]

include hd hc hf

theorem single (hk : h ≤ k) (hm : k ≤ m) (down : Bool) (U : Finset I) (r : I) (hr : r ∉ U) :
    Paid P c W (S.active F h k down U) (S.active F h k down (insert r U))
      (uses K) (growth K a) (S.expense c h k down r + loss P c) := by
  have hi := D.send r E hc hd h hm down
  have ho := D.receive r E hc hd h hm down
  have hs : ∀ x ∈ S.part r, (S.active F h k down U).rows x = F.M r :=
    fun x hx => congrArg F.M (show S.tag x = r from hx)
  rw [← S.removed F h k down U r hr] at ho
  rw [← S.change F h k down U r,Schedule.expense,← S.removed F h k down U r hr]
  cases down
  · exact Paid.rise hi ho hs (fun x => F.R (S.tag x))
      (fun x => (F.left (S.tag x)).trans (one_change _ _ inferInstance (fun _ _ => Classical.propDecidable _)))
      (S.rise_in F U r hr hk) (S.rise_out F U r h k) (fun w hw => (hf r w hw).1)
  · exact Paid.fall hi ho hs (F.R r)
      ((F.right r).trans (one_change _ _ inferInstance (fun _ _ => Classical.propDecidable _)))
      (S.fall_in F U r hr hk) (S.fall_out F U r h k) (fun w hw => (hf r w hw).2)

theorem sweep (hk : h ≤ k) (hm : k ≤ m) (down : Bool) (U : Finset I) :
    Paid P c W (S.active F h k down ∅) (S.active F h k down U)
      (U.card * uses K) (growth K a ^ U.card)
      ((∑ r ∈ U, S.expense c h k down r) + U.card * loss P c) := by
  induction U using Finset.induction_on with
  | empty => simpa using (Paid.idle (P:=P) (W:=W) (c:=c) (A:=S.active F h k down ∅))
  | @insert r U hr ih =>
    have hw := ih.serial (D.single hd hc hf hk hm down U r hr)
    rw [card_insert_of_notMem hr,add_mul,one_mul,pow_succ,sum_insert hr,Nat.cast_add,Nat.cast_one]
    convert hw using 1
    ring

theorem complete [Fintype I] (hk : h ≤ k) (hm : k ≤ m) (down : Bool) :
    Paid P c W (S.stage F (if down then k else h) h) (S.stage F k (if down then k else h))
      (Fintype.card I * uses K) (growth K a ^ Fintype.card I)
      (S.phase c h k down + Fintype.card I * loss P c) := by
  have hp := D.sweep hd hc hf hk hm down univ
  rw [S.initial,S.final] at hp
  exact hp

#print axioms complete
end Design
end ErdosWoods.Comparison.Orders.Filtration.Clip
