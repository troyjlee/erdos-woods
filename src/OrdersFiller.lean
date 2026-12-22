import OrdersDrift

/-!
# Filler lengths by products of rational primes

Round an exponential to one of two consecutive representatives of
1 mod D. This avoids a further arbitrary prime without any condition
on how large it is. Splitting of the prime factors is unnecessary.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]


namespace Filler
variable {D q n : ℕ} {x B ε : ℝ}


theorem round_down (hd : 0 < D) (hq : q.Prime) (hx : 6*D ≤ x) :
    ∃ n : ℕ, 1 < n ∧ n.Coprime D ∧ n.Coprime q ∧ x-3*D ≤ n ∧ (n:ℝ) ≤ x := by
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hd' : 0 < (D:ℝ) := by positivity
  let m := ⌊x/D⌋₊ - 2
  have h₆ : 6 ≤ ⌊x/D⌋₊ := Nat.le_floor ((le_div_iff₀ hd').mpr (by simpa using hx))
  have hm : 4 ≤ m := by unfold m;omega
  have hfl : x < (m+2+1:ℝ)*D := by
    have h₀ : (m:ℝ)+2 = ⌊x/D⌋₊ := by exact_mod_cast (show m+2=⌊x/D⌋₊ by unfold m;omega)
    rw [h₀]
    exact (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one _)
  have hfm : (m+2:ℝ)*D ≤ x := by
    have h₀ : (m:ℝ)+2 = ⌊x/D⌋₊ := by exact_mod_cast (show m+2=⌊x/D⌋₊ by unfold m;omega)
    rw [h₀]
    exact (le_div_iff₀ hd').mp (Nat.floor_le (div_nonneg (by linarith) hd'.le))
  let a := D*m+1
  have ha : 1 < a := by unfold a; nlinarith
  have hc : a.Coprime D := by simp [a,Nat.coprime_mul_left_add_left]
  have har : (a:ℝ) = D*m+1 := by simp [a]
  have ha₀ : x-3*D ≤ a := by linarith only [hfl,har]
  have ha₁ : (a:ℝ)+D ≤ x := by linarith only [hfm,hD,har]
  by_cases he : a.Coprime q
  · exact ⟨a,ha,hc,he,ha₀,by linarith⟩
  refine ⟨a+D,by omega,Nat.coprime_add_self_left.mpr hc,?_,?_,by push_cast;exact ha₁⟩
  · rw [Nat.coprime_comm,hq.coprime_iff_not_dvd] at he ⊢
    intro h
    have hu := not_not.mp he
    exact hq.not_dvd_one (by
      rw [←hc.gcd_eq_one];exact Nat.dvd_gcd hu ((Nat.dvd_add_iff_right hu).mpr h))
  · push_cast; linarith

theorem nominal {e : ℕ} (he : 0 < e) (hd : 0 < D) (hq : q.Prime)
    (hx : 6*D ≤ exp (B/e)) (hε : 0 < ε) (hl : 6*e*D ≤ ε * exp (B/e)) :
    ∃ n : ℕ, 1 < n ∧ n.Coprime D ∧ n.Coprime q ∧
      e * log n ≤ B ∧ B ≤ e * log n + ε := by
  obtain ⟨n,hn,hd',hq',ha,hb⟩ := round_down hd hq hx
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have he' : 0 < (e:ℝ) := by positivity
  refine ⟨n,hn,hd',hq',?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ he').mp ((log_le_log hp hb).trans_eq (log_exp _))
  have h : B/e-log n ≤ exp (B/e)/n - 1 := by
    simpa only [log_div (exp_pos _).ne' hp.ne',log_exp] using
      log_le_sub_one_of_pos (div_pos (exp_pos (B/e)) hp)
  have hup : exp (B/e)/n ≤ 1+ε/e := by
    rw [div_le_iff₀ hp,one_add_mul,div_mul_eq_mul_div]
    have hmul : (exp (B/e)-n)*e ≤ ε*n := by
      linarith only [mul_le_mul_of_nonneg_right ha he'.le,
        mul_le_mul_of_nonneg_left hx hε.le,mul_le_mul_of_nonneg_left ha hε.le,hl]
    linarith only [(le_div_iff₀ he').mpr hmul]
  have hf : (B-ε)/e ≤ log n := by rw [sub_div]; linarith only [h,hup]
  linarith only [(div_le_iff₀ he').mp hf]

#print axioms nominal
end Filler
end ErdosWoods.Comparison.Orders.Tree
