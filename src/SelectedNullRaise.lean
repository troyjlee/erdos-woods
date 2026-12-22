import SelectedNullTail

/-!
# Paying for a positive extension by dyadic carries

A digit sum in one integral period vanishes before X/2, covers
[X,P) by at least one, and costs at most 4/X independently of P.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



structure Shield (P : ℕ) (X : ℝ) (f : Law) : Prop where
  built : Built f
  repeats : Repeats f P
  cheap : Cheap f (4/X)
  nonneg : ∀ c x, 0 ≤ x → 0 ≤ f c x
  clear : ∀ c x, 0 ≤ x → x ≤ X/2 → f c x = 0
  pays : ∀ c x, X ≤ x → x < P → 1 ≤ f c x

private theorem segment {P : ℕ} (hP : 0 < P) (k : ℕ) {r : ℝ} (hr : r = 2^k/P)
    (cap : r ≤ 1) :
    ∃ f : Law, Built f ∧ Repeats f P ∧ Cheap f (2*r) ∧
      (∀ c x, 0 ≤ x → 0 ≤ f c x) ∧ (∀ c x, 0 ≤ x → r*x < 1 → f c x = 0) ∧
      ∀ c (x : ℝ), 1 ≤ r*x → x < P → 1 ≤ f c x := by
  induction k generalizing r with
  | zero =>
    have he : r = 1/P := by simpa using hr
    refine ⟨_,Built.zero,fun _ _ _ => rfl,Cheap.bound Cheap.zero ?_,
      fun _ _ _ => le_rfl,fun _ _ _ _ => rfl,?_⟩
    · rw [he];positivity
    intro c x hx h
    rw [he,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul] at hx
    exact (not_lt.mpr hx h).elim
  | succ k ih =>
    let s := (2:ℝ)^k/P
    have hs : 0 < s := by unfold s;positivity
    have es : r = s+s := by unfold s;rw [hr,pow_succ];ring
    obtain ⟨f,hf,hfp,hc,hn,hz,ho⟩ := ih (r:=s) rfl (by linarith)
    have qs : RatVal s := by simpa [s] using (RatVal.nat (2^k)).div (.nat P)
    let a := Tile.add s s qs qs hs.le hs.le (by linarith)
    have he : s*P = (↑(2^k:ℕ):ℝ) := by unfold s;push_cast;field_simp
    have hz' (c : Bool) (x : ℝ) (hx : 0 ≤ x) (h : r*x < 1) : a.value c x = 0 := by
      have h' : s*x < 1 := (mul_le_mul_of_nonneg_right (by linarith : s ≤ r) hx).trans_lt h
      simp [a,Tile.value,addition,rise,← es,Nat.floor_eq_zero.mpr h,Nat.floor_eq_zero.mpr h']
    have hn' (c : Bool) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ a.value c x ∧ a.value c x ≤ 1 := by
      rcases a.bit c hx with e|e <;> rw [e] <;> norm_num
    have ha : Cheap a.value r := Cheap.by_rank (by linarith : 0 < r)
      (fun c x hx h => (hz' c x hx h).le) (fun c x hx => (hn' c x hx).2)
    refine ⟨_,hf.add (Built.single a),hfp.add (addition_period hs.le hs.le he he),
      Cheap.bound (hc.add ha) (by linarith),fun c x hx => add_nonneg (hn c x hx) (hn' c x hx).1,
      ?_,?_⟩
    · intro c x hx h
      simp only [hz' c x hx h,hz c x hx
        ((mul_le_mul_of_nonneg_right (by linarith : s ≤ r) hx).trans_lt h),add_zero]
    intro c x hx h
    have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right (zero_le_one.trans hx) (by linarith : 0 < r)
    by_cases h' : 1 ≤ s*x
    · exact (ho c x h' h).trans (le_add_of_nonneg_right (hn' c x hx').1)
    have h₀ : (1:ℝ) ≤ ↑⌊r*x⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx : (↑(1:ℕ):ℝ) ≤ r*x)
    refine h₀.trans ((le_of_eq ?_).trans (le_add_of_nonneg_left (hn c x hx')))
    simp [a,Tile.value,addition,rise,← es,Nat.floor_eq_zero.mpr (lt_of_not_ge h')]

theorem shield {P : ℕ} {X : ℝ} (hX : 2 ≤ X) (hP : X < P) :
    ∃ f : Law, Shield P X f := by
  have hx : 0 < X := by linarith
  have hp : 0 < P := by exact_mod_cast hx.trans hP
  have hk : ∃ k : ℕ, 1 ≤ ((2:ℝ)^k/P)*X := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((P:ℝ)/X) (show (1:ℝ) < 2 by norm_num)
    exact ⟨k, by rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
                 exact ((div_lt_iff₀ hx).mp hk).le⟩
  let k := Nat.find hk
  let r := (2:ℝ)^k/P
  have hr : 1 ≤ r*X := Nat.find_spec hk
  have hr' : r*X < 2 := by
    by_cases h : k = 0
    · unfold r;rw [h,pow_zero,one_div,inv_mul_eq_div]
      linarith [(div_lt_one (by positivity : 0 < (P:ℝ))).mpr hP]
    have hn := Nat.find_min hk (show k-1 < k by omega)
    rw [show r = 2 * ((2:ℝ)^(k-1)/P) by
      unfold r;rw [← mul_div_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    linarith
  have hr₀ : 0 < r := by unfold r;positivity
  have cap : r ≤ 1 := by nlinarith
  obtain ⟨f,hf,hq,hc,hn,hz,ho⟩ := segment hp k rfl cap
  exact ⟨f,hf,hq,hc.bound ((le_div_iff₀ hx).mpr (by linarith)),hn,
    fun c x hx hx' => hz c x hx (by nlinarith),fun c x hx =>
      ho c x (hr.trans (mul_le_mul_of_nonneg_left hx hr₀.le))⟩

end ErdosWoods.Comparison.Orders.Null
