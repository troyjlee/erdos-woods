import Three.Residue.Intervals
import Three.Residue.MeasureProfile

/-!
# Passing the two local interval constructions to the global prime interval

The first and extended intervals are needed for each individual
window. The simultaneous grid comes from the same Project 11
construction as SizesResPrimes (P.M28597).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w357961.w560388
open w439130.E.w999802 (w875686 measuredGrid)

variable {A : v746865} (d : v622112 A)

/-- Only the scale parameter of this instance is used. The uniform
filter associated to it plays no role in the fixed-window arguments. -/
abbrev localScale (t : ℝ) : v080436 := ⟨2000,2004,530,t,by decide,le_rfl⟩

theorem fromWindows (hc : d.w339979 2000) {J t : ℝ} {b C : ℕ}
    (hb : 41 ≤ b) (hb' : b ≤ 190) (hC : 3*b+14 ≤ C) (h : SizesAt (3*b-24) J t)
    (inputs : letI := localScale t
      ∀ (s : Sc), Window s → ∀ B : w181769.w889322 A 2 10 s,
      (∀ p, w875686 (B p)) → First d B ∧ Extend d B) :
    MeasuredLevel d b C J t := by
  let _ := localScale t
  have hc' : 99 ≤ 3*b-24 := by omega
  have frame : ∀ l : ℝ, 7/10 * t ^ b ≤ l → l ≤ 71/100 * t ^ b → Window ⟨J,l⟩ :=
    fun _ lo hi => ⟨h.lower hc',
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one hb) (by norm_num)).trans lo,
      b,hb',hb,hi.trans (mul_le_of_le_one_left (pow_nonneg h.pos.le b) (by norm_num)),h.height⟩
  have e_t : ∀ s : Sc, v594492 s = t := fun _ => rfl
  have ht : 7 ≤ t := le_trans (by norm_num) h.huge
  have htJ := (h.lower hc').tJ
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have hη' : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith only [ht]
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith only [ht,htJ]) (by decide)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    measuredGrid (p := p) (A.res p) 2 _ Λ hη hη' (fun l hl => by
      have a := frame l (hΛ l hl).1 (hΛ l hl).2
      have m : 2 * l ≤ J := by
        simpa using a.gap a.ord (show 1 < 3 by decide)
      exact ⟨a.scale,m.trans (hJC.trans h₁)⟩) hd
      (by exact_mod_cast ((ht.trans htJ).trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL' => ?_⟩
  let s : Sc := ⟨J,l⟩
  have a : Window s := frame l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * cutoff s ≤ z := by
    have hi : cutoff s ≤ 10 * t := a.base.2.1
    have bound : (137 : ℝ) ≤ C := by exact_mod_cast (show 137 ≤ C by omega)
    linarith only [hi,hz,ht,mul_le_mul_of_nonneg_right bound h.pos.le]
  let B : w181769.w889322 A 2 10 s := fun p => S p.1 p.2.1 p.2.2 l
  obtain ⟨first,ext⟩ := inputs s a B (fun p => hL p.1 p.2.1 p.2.2 l)
  have hj : (j : ℕ) + 1 ≤ 2 := j.2
  obtain ⟨y, hy, hl⟩ := enlarge d B hc a first ext _ hj z hz₀ hz' L hL'
  have accuracy' := a.error hj
  obtain ⟨yset,card,main⟩ := hl.mono (w424522 := 10 * w485201 s 4) (e' := 10 * w485201 s 4) accuracy' accuracy'
  refine ⟨y,yset,hy.fin,hy.mean,hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, card, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have bound : (2 * cycles s ^ (j.val+1) - 1) * reserve s + extra s (j.val+1) ≤ t ^ C * (22 * 10^23 * (2 * Real.log J + 4)^5) / 4 := by
      have nonneg : 0 ≤ reserve s := mul_nonneg (by norm_num) a.narrow_pos.le
      have raw : 2 * cycles s ^ (j.val+1) * reserve s + extra s (j.val+1) ≤ t ^ (3*b+14) * (22 * 10^23 * (2 * Real.log J + 4)^5) / 4 := a.height_raw hj (hΛ l l.2).2
      have hz : 0 ≤ 2 * Real.log J + 4 := zero_le_one.trans a.cycle_one
      exact le_trans (by linarith only [nonneg,raw]) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one hC) (by positivity)) (by norm_num))
    simp only [slopeCost,v066965,e_t,s,Nat.cast_add,Nat.cast_one] at bound ⊢
    exact add_le_add (le_of_eq (by ring)) bound
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hdep : DependsOn (fun ω => E ω ≠ w398963 _ L ω) (I : Set v642603) :=
      fun ω ω' hω => by simp only [w398963, w736670.2 hI hω, w736670.2 hI' hω]
    have q := main ⟨p,h₁,h₂⟩ hp E ⟨hE,(w432888 hdep).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 4 := by positivity
    exact q.trans (by simp only [w485201,e_t];linarith)

end ErdosWoods.Three.Residue
