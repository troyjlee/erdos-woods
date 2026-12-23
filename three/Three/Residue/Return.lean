import Three.Residue.Intervals
import P.M62188

/-!
# Passing the two local interval constructions to the global prime interval

The first and extended intervals are needed for each individual
window. The simultaneous grid comes from the same Project 11
construction as SizesResPrimes (P.M28597).
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w357961.w560388
open w439130.E.w999802 (w875686 w023739)

variable {A : v746865} (d : v622112 A)

/-- Only the scale parameter of this instance is used. The uniform
filter associated to it plays no role in the fixed-window arguments. -/
abbrev localScale (t : ℝ) : v080436 := ⟨2000,2004,530,t,by decide,le_rfl⟩

theorem fromWindows (hc : d.w339979 2000) {J t : ℝ} (h : Sizes J t)
    (inputs : letI := localScale t
      ∀ (s : Sc), Window s → ∀ B : w181769.w889322 A 2 10 s,
      (∀ p, w875686 (B p)) → First d B ∧ Extend d B) :
    Result d J t := by
  let _ := localScale t
  have frame : ∀ l : ℝ, t ^ 190 / 2 ≤ l → l ≤ t ^ 190 → Window ⟨J,l⟩ :=
    fun _ lo hi => ⟨h,lo,hi⟩
  have e_t : ∀ s : Sc, v594492 s = t := fun _ => rfl
  have ht : 7 ≤ t := le_trans (by norm_num) h.huge
  have htJ := h.tJ
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have hη' : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    w023739 (p := p) (A.res p) 2 _ Λ hη hη' (fun l hl => by
      have a := frame l (hΛ l hl).1 (hΛ l hl).2
      have m : 2 * l ≤ J := by
        simpa using a.gap a.scale (show 1 < 6 by decide)
      exact ⟨a.scale,m.trans (hJC.trans h₁)⟩) hd
      (by exact_mod_cast ((ht.trans htJ).trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL' => ?_⟩
  let s : Sc := ⟨J,l⟩
  have a : Window s := frame l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * cutoff s ≤ z := by
    have hi : cutoff s ≤ 81 * t := a.base.2.1
    norm_num only [Nat.cast_ofNat] at hz
    linarith only [hi,hz,ht]
  let B : w181769.w889322 A 2 10 s := fun p => S p.1 p.2.1 p.2.2 l
  obtain ⟨first,ext⟩ := inputs s a B (fun p => hL p.1 p.2.1 p.2.2 l)
  have hj : (j : ℕ) + 1 ≤ 2 := j.2
  obtain ⟨y, hy, hl⟩ := enlarge d B hc a first ext _ hj z hz₀ hz' L hL'
  have accuracy' : (5 * cycles s ^ (j.val+1) - 4) * (2 * accuracy s) ≤ w485201 s 5 := by
    linarith only [a.error hj,a.epsilon]
  obtain ⟨yset,card,main⟩ := hl.mono (w424522 := w485201 s 5) (e' := w485201 s 5) accuracy' accuracy'
  refine ⟨y,yset,hy.fin,hy.mean,hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, card, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have bound : (2 * cycles s ^ (j.val+1) - 1) * s.lam ^ 6 ≤ t ^ 1141 := by
      have z : (2 * cycles s ^ (j.val+1) - 1) * s.lam ^ 6 ≤ t * s.lam ^ 6 := by
        have step := pow_le_pow_right₀ a.cycle_one hj
        have dist : 5 * cycles s ^ 2 ≤ √t := h.distance
        have v : √t ≤ t := Real.sqrt_le_iff.mpr
          ⟨h.pos.le,by simpa only [sq] using le_mul_of_one_le_right h.pos.le h.one⟩
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg a.positive.le _)
        linarith only [step,dist,v,sq_nonneg (cycles s)]
      refine z.trans ?_
      have top : s.lam ≤ t ^ 190 := a.upper
      have p := h.pos
      rw [show 1141 = 190*6+1 by rfl,pow_succ' t (190*6),pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.positive.le top 6) p.le
    simp only [v739766,v066965,e_t,s,Nat.cast_add,Nat.cast_one] at bound ⊢
    exact add_le_add (le_of_eq (by ring)) bound
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hdep : DependsOn (fun ω => E ω ≠ w398963 _ L ω) (I : Set v642603) :=
      fun ω ω' hω => by simp only [w398963, w736670.2 hI hω, w736670.2 hI' hω]
    have q := main ⟨p,h₁,h₂⟩ hp E ⟨hE,(w432888 hdep).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact q.trans (by simp only [w485201,e_t];linarith)

end ErdosWoods.Three.Residue
