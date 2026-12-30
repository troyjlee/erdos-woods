import Match.CappedRow

/-!
# Local positive-square charges with the power of two restored

At an endpoint prime we may charge the exponent in the smaller endpoint
product. At 2 it is at least three, or at least four if a member of the
larger endpoint pair is divisible by eight. At ordinary endpoint primes
the first seven excess powers still earn a discount.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ErdosWoods.Three.SquareRate
open Comparison Comparison.Four Comparison.Four.Spectral

abbrev row := Thousand.catalog .n50

def extra (g : ℕ) := 400929112313-47271092065*g

theorem ordinary {a : ℕ} (ha : 0<a) :
    row.L a + 3600000000*min (a-1) 7 ≤ 47271092065 := by
  by_cases large : 8≤a
  · have v := positive_square_valid.1.subseq (by decide : 0<8) large
    have eq : row.L 8=20997809299 := by decide +kernel
    change row.L 8 ≥ row.L a at v
    omega
  interval_cases a <;> decide +kernel

theorem center {u b h : ℕ} (hu : 1≤u) (bh : 0<b) (hh : 5≤h)
    (le : b≤(h+1)*u) :
    h * (4262574596 * (12-2*b)) + 42625745960*b ≤ 42625745960*(h+1)*u := by
  by_cases large : 6≤b
  · rw [show 12-2*b=0 by omega]
    linarith only [le]
  have f : 12-2*b+2*b=12 := by omega
  have w : h+5*b≤h*b+5 := by nlinarith only [bh,hh]
  linarith only [w,congrArg (fun n:ℕ => h*n) f,Nat.mul_le_mul_left (h+1) hu]

theorem site {p a b e u g h : ℕ} (pr : p.Prime) (hh : 5≤h) (hg : g≤4)
    (dis : a=0 ∨ b=0) (exp : 0<a → 0<e) (two : p=2 → 0<a → g≤e)
    (cap : b≤(h+1)*u) :
    h * row.loss p .first (a,2*b) + 42625745960*b +
      h*(3600000000*Rates.repeats 7 p a) ≤
    h*(47271092065*e) + 42625745960*(h+1)*u +
      h*(if p=2 then extra g else 0) + h*(if p=3 then 188113127154 else 0) := by
  have part : p=2 ∨ p=3 ∨ 5≤p := by
    have := pr.two_le
    have n4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
    omega
  have ext : 211844744053 ≤ extra g ∧ extra g + 47271092065*g=400929112313 := by
    unfold extra;omega
  by_cases ha : a=0
  · subst a
    have mid : h * row.loss p .first (0,2*b) + 42625745960*b ≤
        42625745960*(h+1)*u +
          h*((if p=2 then extra g else 0)+(if p=3 then 188113127154 else 0)) := by
      by_cases hb : b=0
      · subst b
        have z : row.loss p .first (0,2*0) ≤
            (if p=2 then extra g else 0)+(if p=3 then 188113127154 else 0) := by
          rcases part with rfl|rfl|big <;>
            simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.special,
              Calibration.L,Calibration.V] <;> first | omega | split_ifs <;> omega
        linarith only [Nat.mul_le_mul_left h z,Nat.zero_le ((h+1)*u)]
      have q := center (u:=u) (by by_contra! bad;rw [show u=0 by omega,mul_zero] at cap;omega)
        (by omega) hh cap
      have z : row.loss p .first (0,2*b) ≤ 4262574596*(12-2*b) +
          ((if p=2 then extra g else 0)+(if p=3 then 188113127154 else 0)) := by
        rcases part with rfl|rfl|big
        · simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.special,
            Row.square,hb]
        · simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.special,hb]
          omega
        simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.L,Calibration.V,big,hb]
      linarith only [q,Nat.mul_le_mul_left h z]
    rw [show Rates.repeats 7 p 0=0 by simp [Rates.repeats]]
    linarith only [mid,Nat.zero_le (h*e)]
  have pos : 0<a := by omega
  have ep := exp pos
  have hb := dis.resolve_left ha
  subst b
  have z : row.loss p .first (a,2*0) + 3600000000*Rates.repeats 7 p a ≤
      47271092065*e + (if p=2 then extra g else 0)+(if p=3 then 188113127154 else 0) := by
    rcases part with rfl|rfl|big
    · have e2 := two rfl pos
      simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.special,
        Calibration.exceptional,ha,Rates.repeats]
      split_ifs <;> omega
    · simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.special,
        Calibration.exceptional,ha,Rates.repeats]
      split_ifs <;> omega
    simp [Calibration.loss,big,Calibration.V,Rates.repeats]
    have := ordinary pos
    omega
  linarith only [Nat.mul_le_mul_left h z,Nat.zero_le ((h+1)*u)]

#print axioms site
end ErdosWoods.Three.SquareRate
