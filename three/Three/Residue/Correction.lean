import Three.Residue.Augment
import P.M98521

/-!
# Projecting the accumulated component

This adapts Project 11, P.M01936. Only the actual accumulated
range is charged in the projection. No power λ¹³⁸ is needed here.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open w357961.w080701.w849039 w357961.w080701.v887503

set_option maxHeartbeats 1400000 in
theorem Window.correct [v080436] {s : Sc} (hs : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : w131897 → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, w583508 (𝒮 p).W j} :
  ∀ U : ℝ, 1 ≤ U → U ≤ v594492 s^10 → 1 ≤ k → k ≤ 2 * 2 + 50 → j ≤ 2 → Q ≤ w439130.E.w999802.size 2 s 0 → IsRat d v R B → 2 * R ≤ U * shortWidth s → B ≤ s.J^2/10 →
  (∀ p, v214822 Z x (b p) j (2 * s.v115716 2 10 k) s.J) → (∀ p, w462865 Z x (b p) s.w900349 (Y p)) →
  (w953472 ς fun p => dist (A.w420401 p.1 v) ((𝒮 p).v133105 (b p)) ≤ e ∧ w949109 Z x (b p) j (2 * s.v115716 2 10 k) s.J δ) →
  (w953472 (ς + 3 * s.w109547 1) fun p => ∀ E, w369767 E → w225675 (w962033 (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, w323743 s 2 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 2 10 k) →
    ∃ u, IsRat d u (R + s.lam * v594492 s ^ 2 + 2) (B + U * fund s) ∧
      w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) u (fun p => (Y p).up 2) V := by
  intro U hlo hhi w578897 _ hj hQ w573381 hR hB hsrc hY hper
  have w400991 : w544833 := w200545
  have w523798 : w135819 := w069233 w400991
  have hL := hs.positive
  have hJ2 := hs.height_bound
  have hJ := hs.large
  have hℓ : shortWidth s ≤ U * shortWidth s := le_mul_of_one_le_left hs.short_pos.le hlo
  have wm := hs.short_floor.trans hℓ
  have wl := hs.short_room.trans hℓ
  have wc := hs.tier_upper hhi
  have fl : 1000 * (U * fund s) ≤ s.J^2 := by
    have tt := hs.funded ((mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 10^6)).trans
      ((mul_le_mul_of_nonneg_right hs.big (pow_nonneg hs.pos.le 10)).trans
       (show v594492 s * v594492 s^10 ≤ v594492 s^21 by
        rw [←pow_succ']; exact pow_le_pow_right₀ hs.one (by decide))))
    unfold fund
    linarith only [tt,sq_nonneg s.J]
  have fs : 1000 * (U * credit s) ≤ U * fund s := by unfold fund; exact le_of_eq (by ring)
  have fu := le_mul_of_one_le_left hs.credit_pos.le hlo
  have fp : 0 < U * fund s := mul_pos (zero_lt_one.trans_le hlo) hs.fund_pos
  have h3 : R + s.lam * v594492 s ^ 2 + 2 ≤ U * shortWidth s := by linarith only [hR,wm,wl]
  have sm := hs.shrink (by decide : 1 ≤ 12)
  have lo := hs.close_loss
  have lr : loss 1 ≤ 1 := by norm_num [loss]
  have hr : 1 ≤ s.lam := by linarith only [hs.scale]
  have w075391 : ∀ p, Eqv ((Y p).up 2) := fun p g E hE => (hY p).1 g _ (hE.comp (w884073 hj))
  have key : ∀ V, w323743 s 2 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 2 10 k) →
      ∃ u, IsRat d u (R + s.lam * v594492 s ^ 2 + 2) (B + U * fund s) ∧
        w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) u (fun p => (Y p).up 2) V := by
    intro V w604799 hV
    rcases isEmpty_or_nonempty (w353565 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, w573381.mono (by nlinarith [mul_nonneg hL.le (sq_nonneg (v594492 s))]) (by linarith [fp]),
        w953472.mono hper (by linarith [hs.tiny 1]) fun p => isEmptyElim p⟩
    have w512847 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := w400991 (T := fun _ : w131897 => ()) (v724198.w873154 w512847).symm w604799.1
    set V' := w205776 g V
    have w058197 : Indep V' Z := v724198.w838602 hind fun _ _ e => congrArg Prod.fst e
    have w859941 : Loc V' := w604799.1.w205776 g
    have hW : w369767 (v156606 (x ∘ Z) V') := w515275 (hsrc p₀).w405995 (v724198.w838602 w058197.symm fun _ _ e => congrArg x e)
    have w740289 : 400 * Real.log Q ≤ v594492 s ^ 2 := by
      have w347544 := hs.size_log
      have w307765 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have w463900 : Real.log Q ≤ Real.log (w439130.E.w999802.size 2 s 0) := Real.log_le_log w307765 (by exact_mod_cast hQ)
      have w308160 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      linarith only [w347544,w463900,w308160]
    obtain ⟨v₁, hv₁, w267359⟩ := hs.augment hA _ hW w740289 w573381 (by linarith only [hR,wm,wc]) hB
    obtain ⟨w, hw, -, w106113⟩ := hs.projectAt hA 𝒮 V'
      (fun p => b p ⊞₂ s.w900349 • w851296 (𝒮 p).W (v156606 (x ∘ Z) V')) (le_trans (by norm_num) wm) wc
      (hs.tier_fee (zero_le_one.trans hlo)) (by linarith only [h3]) w859941 hv₁
      (le_refl 1) hr (by linarith only [h3,wc]) (by linarith only [hJ2, hJ, hB, fs, fl,fu])
    have lift : w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) w (fun p => (Y p).up 2) V' := by
      refine w953472.mono ((hper.v873474 w267359).v873474 w106113) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨w904687, w655835⟩ := w950349.w371930 hj hE
      have w305471 := w523798 (hs.numeric p).1 hj (hsrc p) (hY p) hpd V' w058197
        (fun ω => by have := hV (g.1.symm ω); simp only [V', w205776, Function.comp_apply]; linarith) _ w904687 w655835
      have w059894 : (𝒮 p).v133105 (b p ⊞₂ s.w900349 • w851296 (𝒮 p).W (v156606 (x ∘ Z) V')) =
          (𝒮 p).v133105 (b p) ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V') := by
        rw [w379801.w046540, w379801.w460046, w379801.w740514 _ hW.1]
      rw [w059894] at hp₂
      have hb := w933315 (A.w420401 p.1 v) (s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V')) ((𝒮 p).v133105 (b p))
        (s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).w739804] at w305471
      have := dist_triangle (A.w420401 p.1 w) ((𝒮 p).v133105 (w936722 Z x (b p) s.w900349 V')) ((𝒮 p).v133105 ((Y p).up 2 E))
      have := dist_triangle (A.w420401 p.1 v₁) (A.w420401 p.1 v ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
        ((𝒮 p).v133105 (b p) ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
      change dist _ ((𝒮 p).v133105 (w936722 Z x (b p) s.w900349 V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).v133105 ((Y p) (v040221 p.1 j ∘ E))) ≤ _ at w305471
      change dist _ ((𝒮 p).v133105 ((Y p) (v040221 p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith only [fs,fp,fu]
    · have back : w205776 g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g w075391 w859941 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.v115716 2 10 k) := ⟨by have := s.w361384 2 10 k; omega⟩
  have w604799 := hs.on_grid _ _ (hs.size_bumps w578897) (w256805 (s.w361384 2 10 k) 0)
  obtain ⟨u, hu, lift⟩ := key _ w604799 fun ω => by
    have := ZMod.val_lt (v724479 (s.v115716 2 10 k) 0 ω)
    rw [w136914, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ w636585 using hs.local_lift w604799
  have w073250 := hs.centre hA 𝒮 (fun p => (Y p).up 2 (E₀ p)) hu (le_refl 1) hr
    (by linarith only [h3,wc]) (by linarith only [hB,hJ,hJ2,fl])
  have lr' : 2 * loss 1 ≤ 1 := by norm_num [loss]
  refine (lift.v873474 w073250).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨w904687, -⟩ := w950349.w371930 hj (w636585 p)
  obtain ⟨g, rfl⟩ := conj' w904687.1 hE.1 fun c => (w904687.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ w904687, (w406459 g _).1]
  have := hp.1 _ (w636585 p)
  have := hp.2
  linarith

end ErdosWoods.Three.Residue
