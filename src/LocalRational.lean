import OAI.NumberTheory.Beal.Jets.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# First coefficients of rational powers

Use the Beal jet algebra before the change from the absolute parameter
to the relative parameter. An integral rational argument has integral
jet. For a nonunit of valuation f, the rational jet also has valuation
at least f−1. Taking an nth root loses v_p(n).
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {t : ℚ} {x : PadicAlgCl p} {a : ℝ}

theorem integral_rat (h : VBound p (t : PadicAlgCl p) 0) :
    JBound (t : PadicAlgCl p) 0 0 := by
  by_cases hz : t = 0
  · rw [hz,Rat.cast_zero]
    exact JBound.zero
  have hval := (JExact.ratCast (p:=p) hz).val.bound_iff.mp h
  rw [padicValRat,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at hval
  have den : ¬p ∣ t.den := by
    intro hd
    have hn : ¬p ∣ t.num.natAbs := by
      intro hn
      have h1 := Nat.dvd_gcd hn hd
      rw [t.reduced] at h1
      exact (Fact.out : p.Prime).not_dvd_one h1
    rw [padicValInt,padicValNat.eq_zero_of_not_dvd hn,Nat.cast_zero] at hval
    have hpos := (dvd_iff_padicValNat_ne_zero t.den_ne_zero).mp hd
    have hp : 0 < (padicValNat p t.den:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
    linarith
  have hv := VExact.natCast (p:=p) t.den_ne_zero
  rw [padicValNat.eq_zero_of_not_dvd den,Nat.cast_zero] at hv
  have hd := (JBound.natCast t.den).exact hv
  rw [Rat.cast_def]
  simpa using (JBound.intCast t.num).div hd

theorem exact_rat (h : VExact p (t : PadicAlgCl p) a) :
    JExact (t : PadicAlgCl p) a (a-1) := by
  have hn : t ≠ 0 := by
    intro he
    apply h.ne
    rw [he,Rat.cast_zero]
  have j := JExact.ratCast (p:=p) hn
  rwa [h.unique j.val]

theorem exact_power {n : ℕ} (hn : n ≠ 0) (ht : x^n = (t:PadicAlgCl p))
    (hv : VExact p (t : PadicAlgCl p) a) :
    JExact x (a/n) (a/n - (if a = 0 then 0 else 1) - padicValNat p n) := by
  have hy : JExact (x^n) a (a - (if a = 0 then 0 else 1)) := by
    rw [ht]
    split
    · subst a
      rw [sub_zero]
      exact (integral_rat hv.bound).exact hv
    exact exact_rat hv
  exact hy.of_pow (VExact.natCast hn)

#print axioms exact_power
end ErdosWoods.Comparison.Orders.Local
