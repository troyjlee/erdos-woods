import SpectralBoard

/-!
# Instantiating the symmetric order schedule on the outer layout
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

structure Settings (A : Layout s) (t : A.Piece → ℕ) (m K d Z C : ℕ) where
  B : Null.Book A.Label
  H : ℝ
  ε : ℝ
  fits : Null.Fits A B H ε
  steps : 0 < K
  stepBound : d ≤ 3*m*C
  space : 2*Z ≤ K*d
  large : 2*Z ≤ 2*m*C
  enough : A.Enough t
  cap : ∀ a : A.Label, 2*m*t a.2 + A.main a*m ≤ Z

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

def extension : Filtration.Extension (Board E F) A.Label (Rows (2*m)) K d Z :=
  V.fits.extend (r.pointsAt A F) (2*m*C) V.steps V.space

include V in
theorem room (a : A.Label) : A.main a*m ≤ 2*m*t a.2 :=
  (Nat.mul_le_mul_right _ (V.enough a)).trans (by rw [mul_right_comm])

theorem off_core (x : Board E F) (h : x ∉ (r.pointsAt A F).core) :
    A.step t (freq F x) = 0 ∧ F.main (r.cellLabel F x.1 x.2) = 0 := by
  have he := le_of_not_gt ((not_congr (r.in_core A F)).mp h)
  refine ⟨A.step_zero _ he,?_⟩
  rw [F.main_at _ x.2.val.lo_mem]
  exact Haar.order_zero _ (A.high.trans he)

def schedule : Schedule (Board E F) Bool (Class E s) m where
  tag := r.cls F
  owner u := r.col u.1
  base := (V.extension r F).base
  mean x := 2*m*A.step t (freq F x)
  rate x := F.main (r.cellLabel F x.1 x.2)
  roof x := if x ∈ (r.pointsAt A F).core then Z else 0
  enough x := by
    by_cases h : x ∈ (r.pointsAt A F).core
    · rw [A.step_here t (r.core_at A F h),cellLabel,r.core_main A F h]
      exact V.room _
    · rw [(off_core r F (t:=t) x h).2,zero_mul]
      exact Nat.zero_le _
  cap x := by
    by_cases h : x ∈ (r.pointsAt A F).core
    · rw [ite_eq_left h,A.step_here t (r.core_at A F h),cellLabel,r.core_main A F h]
      exact V.cap (r.col x.1,r.corePiece A F x)
    · obtain ⟨ht,hF⟩ := off_core r F (t:=t) x h
      simp [ht,hF]

def common : (V.schedule r F).Common (V.extension r F) where
  height a := 2*m*t a.2
  cap a := (Nat.le_add_right _ _).trans (V.cap a)
  equal x := by
    change 2*m*A.step t (freq F x) =
      if x ∈ (r.pointsAt A F).core then 2*m*t (r.corePiece A F x) else 0
    split
    next hx => rw [A.step_here t (r.core_at A F hx)]
    next hx => rw [(off_core r F (t:=t) _ hx).1,mul_zero]
  base := rfl

def design : Design (V.schedule r F) (V.extension r F) where
  center _ a := 2*m*t a.2
  weight b a := A.main (b,a.2)
  mask u a := a.1 = r.shade u.1 ∧ code A (r.col u.1,a.2) = u.2
  enough b a := V.room (b,a.2)
  cap b a := V.cap (b,a.2)
  base := rfl
  mean x hx := congrArg (2*m*·) (A.step_here t (r.core_at A F hx))
  rate x hx := r.core_main A F hx _
  outside x hx := by
    obtain ⟨h₁,h₂⟩ := off_core r F (t:=t) x hx
    exact ⟨(congrArg (2*m*·) h₁).trans (Nat.mul_zero _),h₂⟩
  roof _ := rfl
  sees x hx := ⟨((r.pointsAt A F).correct x hx).1,(r.core_code A F hx _).symm⟩

#print axioms design
end Settings
end ErdosWoods.Comparison.Orders.Radicals
