import SpectralSweep

/-!
# Full cost of the clipping sequence for fixed frames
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

variable [Fintype I]
include hd hc hf

theorem one (hk : h ≤ k) (hm : k ≤ m) :
    Paid P c W (S.stage F h h) (S.stage F k k)
      (2*Fintype.card I * uses K) (growth K a ^ (2*Fintype.card I))
      (S.round c h k + 2 * Fintype.card I * loss P c) := by
  have h₁ := D.complete hd hc hf hk hm false
  have h₂ := D.complete hd hc hf hk hm true
  simp only [Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  rw [two_mul (Fintype.card I),add_mul,pow_add,Schedule.round]
  convert h₁.serial h₂ using 1
  ring

theorem many (p : ℕ) (hm : n*p ≤ m) :
    Paid P c W (S.stage F 0 0) (S.stage F (n*p) (n*p))
      (n * (2*Fintype.card I * uses K)) (growth K a ^ (n * (2*Fintype.card I)))
      (S.bill c n p + n * (2 * Fintype.card I * loss P c)) := by
  induction n with
  | zero =>
    simpa [Schedule.bill] using (Paid.idle (P:=P) (W:=W) (c:=c) (A:=S.stage F 0 0))
  | succ n ih =>
    have hl := Nat.mul_le_mul_right p (Nat.le_succ n)
    have he := (ih (hl.trans hm)).serial (D.one hd hc hf hl hm)
    rw [Nat.succ_mul n (2*Fintype.card I * uses K),Nat.succ_mul n (2*Fintype.card I),
      pow_add,Schedule.bill,sum_range_succ,Nat.cast_succ]
    unfold Schedule.bill at he
    convert he using 1
    ring

theorem run {p : ℕ} (hm : m = n*p) :
    Paid P c W (S.stage F 0 0) (S.stage F m m)
      (n * (2*Fintype.card I * uses K)) (growth K a ^ (n * (2*Fintype.card I)))
      (S.bill c n p + n * (2 * Fintype.card I * loss P c)) := by
  have he := D.many hd hc hf p hm.ge
  rwa [← hm] at he

#print axioms run
end Design
end ErdosWoods.Comparison.Orders.Filtration.Clip
