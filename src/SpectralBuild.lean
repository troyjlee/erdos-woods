import SpectralTied

/-!
# From scalar packet lines to the symmetric block in bounded coordinates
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

open Extension.Request
namespace Schedule

structure Common (S : Schedule X G I m) (P : Extension X Y (Rows (2*m)) K d Z) where
  height : Y → ℕ
  cap : ∀ y, height y ≤ Z
  equal : ∀ x, S.mean x = if x ∈ P.core then height (P.site x) else 0
  base : S.base = P.base

namespace Common
variable (H : S.Common P)

def start : P.Request where
  H y _ := H.height y
  L y _ := H.height y
  between := le_rfl
  cap y _ := H.cap y
  varies _ _ := False
  tag _ _ := False
  fixed _ _ _ := rfl
  active _ _ h := h

theorem first : H.start.wanted = S.list 0 0 := by
  funext x i
  rw [Extension.Request.selected,S.first,H.base,H.equal]
  simp [start]

variable [Fintype X] (E : Type) [Field E]
include H in
theorem send : Sends P c E (S.list 0 0) (4*K+3) (4*overhead c P) := by
  rw [← H.first]
  exact Available.send E _ fun _ _ _ _ _ _ h => False.elim h

end Common

end Schedule

namespace Design
variable [Fintype X] [Fintype I] (D : Design S P) {F : Frames E I m}

def rawCount (I : Type) [Fintype I] (n K : ℕ) := (4*K+3) + n*(2*Fintype.card I * uses K)
def count (I : Type) [Fintype I] (n K : ℕ) := 2 * rawCount I n K

def ceiling (I : Type) [Fintype I] (n K : ℕ) (a : ℝ) :=
  (2:ℝ)^(4*K+3) * growth K a ^ (n * (2*Fintype.card I))

def initialCost (S : Schedule X G I m) (c : X → X → ℝ) :=
  tally (S.list 0 0) (Cost.form c)
def error (I : Type) [Fintype I] (n : ℕ) (c : X → X → ℝ)
    (P : Extension X Y (Rows (2*m)) K d Z) :=
  4*overhead c P + n * (2 * Fintype.card I * loss P c)

private theorem det_eq {α : Type} [Fintype α] [da : DecidableEq α] {M : Matrix α α E}
    (h : M.det = 1) (d' : DecidableEq α) :
    @Matrix.det α d' _ E _ M = 1 := by
  rw [Subsingleton.elim d' da]
  exact h

set_option maxHeartbeats 450000 in
theorem build {p : ℕ} (hm : m = n*p) (hd : D.Compatible c) (hc : S.Supported c)
    (hf : F.Bound W a) (hs : ∀ r, (F.M r).det = 1) (H : S.Common P) :
    Paid P c W (blank E X) (S.stage F m m) (rawCount I n K) (ceiling I n K a)
      (initialCost S c + S.bill c n p + error I n c P) := by
  have hq : ∀ x i j, (S.stage F 0 0).order x i = (S.stage F 0 0).order x j :=
    fun x i j => (S.first x i).trans (S.first x j).symm
  have he := Paid.start (W:=W) (H.send (c:=c) E)
  have hr := Paid.rotate (P:=P) (c:=c) (W:=W) (S.stage F 0 0) hq (fun x =>
    det_eq (hs (S.tag x)) (fun _ _ => Classical.propDecidable _))
  have ht := (he.serial hr).serial (D.run hd hc hf hm)
  simp only [add_zero,mul_one] at ht
  unfold rawCount ceiling initialCost error
  rw [show tally (S.list 0 0) (Cost.form c) + S.bill c n p +
      (4*overhead c P + n * (2 * Fintype.card I * loss P c)) =
      (tally (S.list 0 0) (Cost.form c) + 4*overhead c P) +
      (S.bill c n p + n * (2 * Fintype.card I * loss P c)) by ring]
  exact ht

#print axioms build
end Design
end ErdosWoods.Comparison.Orders.Filtration.Clip
