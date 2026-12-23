import Three.Residue.Clip

/-!
# Controlling exceptional primes

Use the same floor interval as Project 11, M50171. We spend the
cardinality factor J^9 directly on the exceptional fraction and
pointwise error, so the height of a sum need only be bounded once.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem primes {C₀ : ℕ} (hp : 10 ≤ C₀) : s.J ^ 9 ≤ w716020 C₀ s.J := by
  have w513829 : (361:ℝ)^2 ≤ s.J := by linarith only [h.tl, h.lJ, h.big]
  have h1 : 1 ≤ s.J := le_trans (by norm_num) w513829
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : w816080.w440245 m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨w094685, w423175⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast w094685)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast w423175
    linarith
  have w103511 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 hp]
  exact (w816080.w104838 w513829 w103511).trans (by exact_mod_cast Finset.card_le_card hsub)

theorem prime_pos : 0 < w716020 10 s.J := by
  exact_mod_cast (pow_pos (show 0 < s.J by linarith only [h.large]) 9).trans_le
    (h.primes (show 10 ≤ 10 by decide))

theorem signed {a b c k : ℕ}
    (room : ∀ n : ℕ, n ≤ 190 → n * (a + b + c) + 1 ≤ (max (4*n+36) ((22*n+5)/5)) * (9 - k)) (hk : k < 9)
    (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p)
    (sum : ∀ T : Finset Nat.Primes, ∑ p ∈ T, f p * Real.log (p : ℕ) ≤ s.J ^ k) :
    w953472 (s.w109547 a) fun p : w353565 10 s.J => s.lam ^ b * f p.1 ≤ s.w109547 c := by
  have lp := h.positive
  have jp : 0 < s.J := by linarith only [h.large]
  have mass : 2 * s.lam ^ (a + b + c) ≤ s.J ^ (9 - k) := by
    obtain ⟨n,hn,u,j⟩ := h.band
    calc
      _ ≤ v594492 s * (v594492 s ^ n) ^ (a + b + c) :=
        mul_le_mul h.ord (pow_le_pow_left₀ lp.le u _) (by positivity) h.pos.le
      _ ≤ v594492 s ^ ((max (4*n+36) ((22*n+5)/5)) * (9-k)) := by
        rw [←pow_mul, ←pow_succ']
        exact pow_le_pow_right₀ h.one (room n hn)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg h.pos.le _) j _
  refine (w953472.w215697 (ε := s.w109547 a) f h0 (h.tiny (b + c)) sum ?_).mono le_rfl
    fun p hp => ?_
  · calc
      2 * s.J ^ k ≤ s.w109547 a * s.w109547 (b + c) * s.J ^ 9 := by
        rw [Sc.w109547, Sc.w109547, inv_pow, inv_pow, ←mul_inv, inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        calc
          _ = 2 * s.lam ^ (a + b + c) * s.J ^ k := by ring
          _ ≤ s.J ^ (9 - k) * s.J ^ k := by gcongr
          _ = _ := by rw [←pow_add, Nat.sub_add_cancel (by omega : k ≤ 9)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.primes le_rfl) (mul_nonneg (h.tiny _).le (h.tiny _).le)
  · calc
      _ ≤ s.lam ^ b * s.w109547 (b + c) := by gcongr
      _ = _ := by rw [Sc.w109547, Sc.w109547, pow_add, inv_pow]; field

end Window
end ErdosWoods.Three.Residue
