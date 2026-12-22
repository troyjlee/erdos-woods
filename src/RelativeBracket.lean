import RelativeScalar
import SelectedMoving

/-!
# One diagonal displacement shared by all local frequencies

Take ([(T²)],1) at the base frequency. At shift s this evaluates
to (T^(2p^s),1). The normalized shifts are therefore opposite and
the first-jet error of each bracket has at least its own valuation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Descent
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} (U : Dual P) (i : Slot p K)

structure Clean (a : P.R) (h : ℝ) : Prop where
  val : VExact p.val (P.ev i a) h
  der : VBound p.val (correction U i a) h

theorem clean_one : Clean U i 1 0 := by
  refine ⟨?_,integral_correction U i _⟩
  rw [map_one]
  exact VExact.one

theorem Clean.mul {a b : P.R} {c d : ℝ} (ha : Clean U i a c) (hb : Clean U i b d) :
    Clean U i (a*b) (c+d) := by
  refine ⟨?_,mul_bound U i ha.val.bound hb.val.bound ha.der hb.der le_rfl le_rfl
    (le_of_eq (add_comm ..))⟩
  rw [map_mul]
  exact ha.val.mul hb.val

theorem Clean.pow {a : P.R} {c : ℝ} (ha : Clean U i a c) (n : ℕ) :
    Clean U i (a^n) (n*c) := by
  induction n with
  | zero => simpa using clean_one U i
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact Clean.mul U i ih ha

theorem Clean.transfer {a b : P.R} {c : ℝ} (ha : Clean U i a c)
    (eq : U.ev2 i b = U.ev2 i a) : Clean U i b c := by
  have h : P.ev i b = P.ev i a := by rw [← U.fst_dualEv i b,eq,U.fst_dualEv]
  refine ⟨by rw [h]; exact ha.val,?_⟩
  rw [correction,h,eq]
  exact ha.der

theorem norm_le {x : ℂ_[p]} {h : ℝ} (hv : VExact p.val x h) (hn : 0 ≤ h) : ‖x‖ ≤ 1 := by
  simpa only [VBound,neg_zero,Real.rpow_zero] using hv.bound.mono hn

theorem clean_shift {x : ℂ_[p]} {h : ℝ} (hv : VExact p.val x h) (hn : 0 ≤ h) :
    Clean U i (P.teich 0 x) ((p.val^i.1:ℕ)*h) := by
  have hl := norm_le hv hn
  have h0 : Clean U i (P.teich i.1 x) h := by
    refine ⟨?_,by rw [on_teich U i hl]; exact VBound.zero⟩
    rw [← U.fst_dualEv,U.dualEv_teich i hl]
    exact hv
  apply Clean.transfer U i (Clean.pow U i h0 (p.val^i.1))
  rw [map_pow,U.dualEv_teich i hl]
  exact U.dualEv_teich_power i.1 i.2 hl

def bracket (P : Prism p K) (x : ℂ_[p]) : Fin 2 → P.R := ![P.teich 0 (x^2),1]

theorem bracket_teich (P : Prism p K) (x : ℂ_[p]) (j : Fin 2) :
    P.isTeich (bracket P x j) := by
  fin_cases j
  · exact P.isTeich_teich ..
  exact P.teich_one

theorem bracket_ev {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    P.ev i (bracket P x 0) = (x^(p.val^i.1))^2 := by
  obtain ⟨s,σ⟩ := i
  have hh : ‖x^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have he := P.teich_consistent (P.isTeich_teich 0 (x^2)) 0 s σ σ
  rw [Nat.zero_add,P.ev_teich 0 σ _ hh,← pow_mul,mul_comm,pow_mul] at he
  exact he

theorem bracket_clean {x : ℂ_[p]} {h : ℝ} (hv : VExact p.val x h) (hn : 0 ≤ h) :
    Clean U i (bracket P x 0) (2*((p.val:ℝ)^i.1*h)) := by
  have hh := hv.pow 2
  have hc := clean_shift U i hh (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_left_comm] at hc
  exact hc

#print axioms bracket_clean
end ErdosWoods.Comparison.Orders.Relative
