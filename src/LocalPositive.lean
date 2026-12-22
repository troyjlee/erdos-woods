import LocalValuations
import LocalPrincipal
import LocalSquare
import Mathlib.Tactic.IntervalCases

/-!
# Measured places and the first-order bound

The absolute derivative is computed before multiplying by the ratio
of the two local parameters. The latter has valuation δ. Keep the two
terms separate so the estimate applies to both coefficient embeddings.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral

def delta (p : ℕ) : ℝ := if p = 2 then 1 else if p = 3 then 1/2 else 0
def depth (p e : ℕ) : ℝ := (e:ℝ)-padicValNat p 12

def measuredFloor (p e : ℕ) : ℝ :=
  if 5 ≤ p then (e:ℝ)-1 else exceptionalFloor p e

variable {p e : ℕ} [hp : Fact p.Prime] {q : Ratio} {u : PadicAlgCl p}

theorem twelve : padicValNat p 12 = if p=2 then 2 else if p=3 then 1 else 0 := by
  rw [← Nat.factorization_def _ hp.out,Selected.twelve_exp hp.out]

theorem six : padicValNat p 6 = if p=2 then 1 else if p=3 then 1 else 0 := by
  have hx (l : ℕ) (hl : l.Prime) : l.factorization p = if p=l then 1 else 0 := by
    split
    · subst p
      exact hl.factorization_self
    · exact Nat.factorization_eq_zero_of_not_dvd
        (mt (Nat.prime_dvd_prime_iff_eq hp.out hl).mp (by assumption))
  rw [← Nat.factorization_def _ hp.out,show 6 = 2*3 by decide,
    Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    hx 2 Nat.prime_two,hx 3 Nat.prime_three]
  split_ifs <;> omega

theorem positive_two (h : 0 < effWeight 2 e) : 4 ≤ e := by
  unfold effWeight deficit at h
  by_contra! bad
  rw [ite_eq_left rfl,min_eq_left (by omega : e ≤ 3),Rat.cast_natCast,sub_self] at h
  exact lt_irrefl _ h

theorem positive_three (h : 0 < effWeight 3 e) : 2 ≤ e := by
  by_contra! bad
  have le : (e:ℚ) ≤ 3/2 := by
    have hn : (e:ℚ) ≤ 1 := by exact_mod_cast (by omega : e ≤ 1)
    linarith
  simp [effWeight,deficit,min_eq_left le] at h

theorem positive_depth (h : 0 < effWeight p e) :
    0 ≤ depth p e ∧ (e:ℝ)-1 ≤ depth p e + depth p e ∧
      effWeight p e ≤ depth p e ∧ measuredFloor p e ≤ depth p e - 1 + delta p := by
  rcases small_or_large hp.out with rfl|rfl|hl
  · have h4 := positive_two h
    have h4' : (4:ℝ) ≤ e := by exact_mod_cast h4
    simp [depth,twelve,effWeight,deficit,min_eq_right (by omega : 3 ≤ e),
      measuredFloor,exceptionalFloor,show e ≠ 1 by omega,delta]
    constructor <;> first | linarith | constructor <;> linarith
  · have h2 := positive_three h
    have h2' : (2:ℝ) ≤ e := by exact_mod_cast h2
    have hle : (3:ℚ)/2 ≤ e := by
      have h' : (2:ℚ) ≤ e := by exact_mod_cast h2
      linarith
    simp [depth,twelve,effWeight,deficit,min_eq_right hle,
      measuredFloor,exceptionalFloor,show e ≠ 1 by omega,delta]
    repeat' first | constructor | linarith
  simp [depth,twelve,effWeight_large hl,measuredFloor,delta,hl,
    show p ≠ 2 by omega,show p ≠ 3 by omega]
  all_goals linarith [Nat.cast_nonneg (α:=ℝ) e]

theorem positive_jet (h : q.Primitive) (he : q.z.factorization p = e)
    (hw : 0 < effWeight p e) (ht : u^12 = (q.value:PadicAlgCl p))
    (hu : VBound p (u-1) (depth p e)) :
    JBound (u-1) (depth p e) (depth p e-1) := by
  subst e
  have hpos := Selected.rate_measured (q:=q) hw
  have hd : VExact p ((q.value-1:ℚ):PadicAlgCl p) (q.z.factorization p) := by
    push_cast
    exact difference h hpos
  have j := (exact_rat hd).bound
  rw [Rat.cast_sub,Rat.cast_one,← ht] at j
  obtain ⟨hc,hl,_⟩ := positive_depth hw
  exact principal (by decide : 12 ≠ 0) (measured_root h hpos ht) hu hc
    (by unfold depth; ring) hl j

#print axioms positive_jet
end ErdosWoods.Comparison.Orders.Local
