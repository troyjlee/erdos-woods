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

open w816080 in
private theorem prime_supply {n : ℕ} {y t : ℝ} (ht : 1501 ≤ t) (hty : t^138 ≤ y) (hy : 1501 ^ 6 ≤ y) (hn : y ^ 10 ≤ 2 * n) :
    2 * t^105 * y ^ 9 ≤ (w440245 n).card := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ^ 60 = 2 * n :=
    ⟨(2 * n : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
  have w003997 : y ≤ u ^ 6 :=
    le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by rw [← pow_mul, hu]; exact hn)
  have hu1 : 1501 ≤ u := le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hu0 (hy.trans w003997)
  have w313712 : 1 ≤ u := by linarith
  have w520164 : 4 ≤ n := by
    have : (8 : ℝ) ≤ 2 * n := by rw [← hu]; exact le_trans (by linarith) (le_self_pow₀ w313712 (by norm_num))
    exact_mod_cast (by linarith : (4 : ℝ) ≤ n)
  have w977415 : (Nat.sqrt (2 * n) : ℝ) ≤ u ^ 54 := by
    have h1 : (Nat.sqrt (2 * n) : ℝ ) ^ 2 ≤ (u ^ 30) ^ 2 := by
      rw [← pow_mul, hu]; exact_mod_cast Nat.sqrt_le' (2 * n)
    exact (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1).trans (pow_le_pow_right₀ w313712 (by norm_num))
  have w463900 : Real.log (2 * n) ≤ 60 * u := by
    rw [← hu, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    push_cast
    linarith
  have w823810 : 0 ≤ Real.log (2 * n) := by rw [← hu]; exact Real.log_nonneg (one_le_pow₀ w313712)
  by_contra hlt
  have ht0 : 0 < t := by linarith only [ht]
  have ht1 : 1 ≤ t := by linarith only [ht]
  have ht18 : 1 ≤ t^105 := one_le_pow₀ ht1
  have ht19 : t^23 ≤ u := le_of_pow_le_pow_left₀ (n := 6) (by decide) hu0
    (by rw [←pow_mul];exact hty.trans w003997)
  have hk : ((w440245 n).card : ℝ) ≤ 2 * t^105 * u ^ 54 :=
    (not_le.1 hlt).le.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hy0 w003997 9).trans_eq (by ring)) (by positivity))
  have w643135 : 1 ≤ u ^ 54 := one_le_pow₀ w313712
  have w137697 : (n : ℝ) / 3 ≤ 4 * t^105 * u ^ 54 * (60 * u) :=
    (w028920 w520164).trans (mul_le_mul
      (by linarith only [w643135,hk,w977415,mul_le_mul_of_nonneg_right ht18 (pow_nonneg hu0 54)]) w463900 w823810 (by positivity))
  have hu19 : 0 < u ^ 55 := by positivity
  have mul : u ^ 55 * u ^ 5 ≤ u ^ 55 * (1440 * t^105) := by
    linarith only [hu,w137697]
  have := le_of_mul_le_mul_left mul hu19
  have lo : t ^ 106 ≤ u ^ 5 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht19 5)
    rw [←pow_mul]
    exact pow_le_pow_right₀ ht1 (by decide)
  rw [pow_succ'] at lo
  linarith only [this,lo,mul_le_mul_of_nonneg_right ht (pow_nonneg ht0.le 105), ht18]

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem double_primes {C₀ : ℕ} (hp : 10 ≤ C₀) : 2 * v594492 s^105 * s.J ^ 9 ≤ w716020 C₀ s.J := by
  have w513829 : (1501:ℝ)^6 ≤ s.J := by linarith only [h.tl, h.lJ, h.size.huge]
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
  exact (prime_supply (t := v594492 s) (by linarith only [h.big])
    ((pow_le_pow_right₀ h.one (show 138 ≤ 138 by decide)).trans h.size.height) w513829 w103511).trans (by exact_mod_cast Finset.card_le_card hsub)

theorem primes {C₀ : ℕ} (hp : 10 ≤ C₀) : s.J ^ 9 ≤ w716020 C₀ s.J := by
  refine le_trans ?_ (h.double_primes hp)
  exact le_mul_of_one_le_left (pow_nonneg h.size.Jpos.le _) (by linarith only [one_le_pow₀ (n:=105) h.one])

theorem prime_pos : 0 < w716020 10 s.J := by
  exact_mod_cast (pow_pos (show 0 < s.J by linarith only [h.large]) 9).trans_le
    (h.primes (show 10 ≤ 10 by decide))

theorem signed {a b c k : ℕ}
    (room : ∀ n : ℕ, n ≤ 190 → n * (a + b + c) ≤ (3*n) * (9 - k)) (hk : 2 ≤ k ∧ k < 9)
    (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p)
    (sum : ∀ T : Finset Nat.Primes, ∑ p ∈ T, f p * Real.log (p : ℕ) ≤ s.J ^ k) :
    w953472 (s.w109547 a) fun p : w353565 10 s.J => s.lam ^ b * f p.1 ≤ s.w109547 c := by
  have lp := h.positive
  have jp : 0 < s.J := by linarith only [h.large]
  have tp := h.pos
  have mass : s.lam ^ (a + b + c) ≤ v594492 s^105 * s.J ^ (9 - k) := by
    obtain ⟨n,hn,_,u,j⟩ := h.band
    calc
      _ ≤ (v594492 s ^ n) ^ (a + b + c) := pow_le_pow_left₀ lp.le u _
      _ ≤ v594492 s ^ ((3*n) * (9-k)) := by
        rw [←pow_mul]
        exact pow_le_pow_right₀ h.one (room n hn)
      _ ≤ v594492 s ^ 105 * (v594492 s ^ (3*n-15)) ^ (9-k) := by
        rw [←pow_mul, ←pow_add]
        exact pow_le_pow_right₀ h.one (by
          have : 15 * (9-k) ≤ 105 := by omega
          nlinarith [(show 3*n ≤ (3*n-15)+15 by omega),Nat.mul_le_mul_right (9-k)
            (show 3*n ≤ (3*n-15)+15 by omega)])
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) j _) (by positivity)
  refine (w953472.w215697 (ε := s.w109547 a) f h0 (h.tiny (b + c)) sum ?_).mono le_rfl
    fun p hp => ?_
  · calc
      2 * s.J ^ k ≤ s.w109547 a * s.w109547 (b + c) * (2 * v594492 s^105 * s.J ^ 9) := by
        rw [Sc.w109547, Sc.w109547, inv_pow, inv_pow, ←mul_inv, inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        calc
          _ = 2 * s.lam ^ (a + b + c) * s.J ^ k := by ring
          _ ≤ 2 * (v594492 s^105 * s.J ^ (9 - k)) * s.J ^ k := by gcongr
          _ = _ := by rw [mul_assoc (2:ℝ),mul_assoc, ←pow_add, Nat.sub_add_cancel (by omega : k ≤ 9), ←mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.double_primes le_rfl) (mul_nonneg (h.tiny _).le (h.tiny _).le)
  · calc
      _ ≤ s.lam ^ b * s.w109547 (b + c) := by gcongr
      _ = _ := by rw [Sc.w109547, Sc.w109547, pow_add, inv_pow]; field

end Window
end ErdosWoods.Three.Residue
