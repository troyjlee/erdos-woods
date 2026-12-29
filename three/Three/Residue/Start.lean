import Three.Residue.Correction
import P.M01995
import Three.Residue.TripleAdd
import Three.Residue.Seed

/-!
# The bottom stage of the residue towers

Adapted from Project 11 (P.M41983). The numerical decrement,
initial state and correction now have restricted budgets.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open private w439130.E.w999802.w611502 from P.M41983

set_option maxHeartbeats 1800000 in
theorem Window.start [v080436] [TowerRow] {s : Sc} (hadm : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮) (j : ℕ) (hj : j ≤ 2) :
    Lifted d T 0 j := by
  have w493192 : w644144 := w457061 w919462
  have w565256 : w340348 := w261461
  have w911904 : w069902 := w866538
  have w644980 : w542658 := w515211
  have w223613 : w322018 := w010753
  simp only [Lifted, show signal 0 = 3 by norm_num [signal], pow_zero, one_mul, mul_one, Nat.sub_zero]
  have w240261 := hadm.step_size
  have w463900 := hadm.size_log
  have ht : 10^6 * ((2:ℝ) + 1) ≤ v594492 s := by linarith only [hadm.size.huge]
  have he0 := hadm.slender_pos
  have hτ : depth s * 6 = slender s * s.lam :=
    div_mul_cancel₀ _ (by norm_num)
  have w239942 : 1 ≤ s.lam := by linarith only [hadm.scale]
  have w493113 := hadm.power (show 2 ≤ 2 by decide)
  have fp := hadm.fund_pos
  have w038255 : 1 ≤ v594492 s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ w239942).trans w493113
  have hmono : Monotone fun k => (s.v115716 2 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := w240261 k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.v115716 2 10 k) : (0 : ℝ) ≤ _)]
  have w308160 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ slender s * s.lam := mul_nonneg he0.le w308160
    refine ⟨fun _ _ => 0, fun _ g _ _ => w834850 g,
      fun _ _ _ _ _ _ => (dist_self _).trans_le zero_le_one, w953472.v586705 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact mul_nonneg (by norm_num) h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.v665726 hA).mono (by positivity) (by positivity), w953472.v586705 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact mul_nonneg (by norm_num) h0
    · rw [w962033, v767560.w999090 ((w070370 (X := (𝒮 p).W.M.F)).1.w014900 w070370.2) (fun g => w834850 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.w420401 p.1 0) ((𝒮 p).v133105 ((fun _ => (0 : (𝒮 p).W.M.F)) (v040221 p.1 0 ∘ E)))
            = w225675 (A.w420401 p.1 (0 : A.M.F)) := by rw [w379801.w272226]; rfl
        _ = w225675 (0 : A.M.F) := (w194888 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := hadm.seed hA T
  let i : Fin 2 := ⟨2 - j, by omega⟩
  have hij : 2 - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name 2) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name 2) I)) → Fin (w855532.size (k : v642603))) → ZMod (w439130.E.w999802.size 2 s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (w439130.E.w999802.size 2 s i))
  have hx : x ∘ w886509 (insert (c.name 2) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.w900349 / w170394 (v066965 s) s.w900349
  have hρ : (ρ : ℝ) ≤ 2 := w439130.E.w999802.w611502 w239942 w038255
  have hr : (ρ:ℝ) ≤ 101/100 := by
    have hm : v066965 s ≤ 1/100 := by
      unfold v066965
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [w038255,ht])
    have hη : 0 ≤ v066965 s := by unfold v066965; positivity
    have wl : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    have hlo : ((w170394 (v066965 s) s.w900349 : ℝ≥0) : ℝ) = s.lam * (1 - v066965 s / 4) := by
      rw [w170394, wl, lo, Real.coe_toNNReal _ (by nlinarith)]
    unfold ρ
    rw [NNReal.coe_div,hlo,wl,div_le_iff₀ (by nlinarith)]
    nlinarith
  have hρτ := mul_le_mul_of_nonneg_right hr ((by norm_num : (0:ℝ) ≤ 100).trans hadm.depth_large)
  have w880662 : ρ * depth s + (29/2 * depth s) + 5 ≤ 3 * (slender s * s.lam) := by
    linarith only [hρτ,hτ,hadm.depth_large]
  have w579747 : ρ * depth s + (29/2 * depth s) + 4 ≤ 3 * (slender s * s.lam) := by
    linarith only [hρτ,hτ,hadm.depth_large]
  have w743545 : ρ * (2 * s.lam * v594492 s ^ 2) + s.lam * v594492 s ^ 2 + 2 ≤
      6 * s.lam * v594492 s ^ 2 := by
    linarith only [hadm.product_floor,mul_le_mul_of_nonneg_right hρ (show 0 ≤ 2 * s.lam * v594492 s ^ 2 by positivity)]
  have hti : s.lam⁻¹ ≤ slender s := by
    rw [inv_le_iff_one_le_mul₀ hadm.positive]
    linarith only [hτ,hadm.depth_large]
  have hN2 : 2 * depth s + 1 ≤ 5/4 * (slender s * s.lam) := by linarith only [hτ,hadm.depth_large]
  have w360284 : (29/2 * depth s) + 1 ≤ 5/2 * (slender s * s.lam) := by linarith only [hτ,hadm.depth_large]
  have w393059 : (ρ : ℝ) * credit s + fund s ≤ 3 * fund s := by
    linarith only [mul_le_mul_of_nonneg_right hρ (hadm.credit_pos.le),
      show 3 * credit s ≤ fund s from le_rfl,hadm.credit_pos.le]
  have hR : 2 * ((ρ : ℝ) * (2 * s.lam * v594492 s ^ 2)) ≤ stageWidth s := by
    linarith only [mul_le_mul_of_nonneg_right hρ (show 0 ≤ 2*s.lam*v594492 s^2 by positivity),
      hadm.stage_floor,hadm.product_floor]
  replace hti : s.w109547 1 ≤ slender s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.v115716 2 10 (2 * 2 + 50)
  have w423175 : ∀ k, 2 ≤ w439130.E.w999802.size 2 s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, v214822 (w886509 (insert (c.name 2) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := hadm.numeric p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨w063112.w977788 _, hx ▸ v724198.w333730 (w423175 i) _,
      (w140289 _).1.smul ρ _ ((hst.fix p).mono (w114564.w945478 (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * 2 + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := w240261 (2 * 2 + 50)
      have h2 := hmono (show 2 * 2 + 50 + 1 ≤ 3 * 2 + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.v115716 2 10 (2 * 2 + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (w439130.E.w999802.size 2 s 0) := Real.log_nonneg (by exact_mod_cast (w423175 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ 2 := by norm_num
      calc Real.log (w439130.E.w999802.size 2 s i) ≤ Real.log (w439130.E.w999802.size 2 s 0) :=
            Real.log_le_log (by have := w423175 i; exact_mod_cast (show 0 < w439130.E.w999802.size 2 s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ v594492 s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.w536605.2.2
  choose Y hY using fun p => w565256 s.w900349 (hsrc p)
  have w425939 : ∀ k < 2, (w439130.E.w999802.size 2 s (k + 1) : ℝ) * s.J ^ 45 ≤ w439130.E.w999802.size 2 s k := fun k hk => by
    have e : 3 * 2 + 51 - k = 3 * 2 + 51 - (k + 1) + 1 := by omega
    have := w240261 (3 * 2 + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.v115716 2 10 (3 * 2 + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.v115716 2 10 (3 * 2 + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.v115716 2 10 (3 * 2 + 51 - k)
    rw [e]
    linarith
  have w125084 : m * s.J ^ 5 ≤ w439130.E.w999802.size 2 s 2 := by
    have h1 := w240261 (2 * 2 + 50)
    have h2 := hmono (show 2 * 2 + 50 + 1 ≤ 3 * 2 + 51 - 2 by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.v115716 2 10 (2 * 2 + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have w926297 : w953472 (2 * slender s) fun p => dist (A.w420401 p.1 (ρ • u)) ((𝒮 p).v133105 (ρ • uo p)) ≤ ρ * depth s ∧
      w949109 (w886509 (insert (c.name 2) I)) x (ρ • uo p) j m s.J ((29/2 * depth s)) ∧
      w856118 (w886509 (insert (c.name 2) I)) x (ρ • uo p) (fun E => s.w900349 • (T.low p).G j E) (2 * depth s) :=
    (hst.good.v873474 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, w484628, -, -⟩ := hadm.numeric p
      have w273250 : (2 : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.w536605
        nlinarith
      obtain ⟨-, hL⟩ := w493192 (T.low p) c hnum w484628 w425939 w423175 hst.mem hnI (hst.fix p) hab hpp w125084 w273250 i x hx
      have hP : w949109 (w886509 (insert (c.name 2) I)) x (ρ • uo p) (2 - i.val) m s.J (29/2 * depth s) := by
        intro Γ D f hD hf
        obtain ⟨g,hg,hmove⟩ := w644144.w781528 c (show 1 < s.J by linarith only [w273250])
          w425939 w423175 hst.mem hnI (hst.fix p) hpp w125084 (by simpa using w273250) i x hx
          (a := 2) (by norm_num) D f hD hf
        refine ⟨g,hg,?_⟩
        rw [smul_comm g (2:ℝ≥0), w903466.v039638] at hmove
        push_cast at hmove
        rw [smul_comm g ρ,w903466.v039638]
        have md : dist (g • uo p) (uo p) ≤ 14 * depth s := by linarith only [hmove]
        calc
          _ ≤ ρ * (14 * depth s) := mul_le_mul_of_nonneg_left md (show 0 ≤ (ρ:ℝ) from ρ.2)
          _ ≤ _ := by linarith only [hρτ,hadm.depth_large]
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [v746865.w817772, w379801.w460046, w903466.v039638]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨w211003, hlift⟩ := hadm.correct hA (k := 2 * 2 + 50) 1 le_rfl
    (by rw [mul_one]; exact hadm.big.trans (le_self_pow₀ hadm.one (by decide)))
    (by rw [one_mul]; exact hadm.width_room) (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) (by simpa only [one_mul] using hR)
    ((hadm.funded (hρ.trans (hadm.ord.trans (le_self_pow₀ hadm.one (by decide))))).trans
      (by linarith only [hadm.small_mass,sq_nonneg s.J]))
    hsrc hY (w926297.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * slender s + (2 * slender s + 3 * s.w109547 1) ≤ 9 * slender s := by linarith
  have w443466 : 2 * slender s + 2 * s.w109547 1 ≤ 9 * slender s := by linarith
  refine ⟨Y, fun p => (hY p).1,
    fun p => quiet_source w200545 (hadm.numeric p).1 (hsrc p) (hY p),
    (w926297.v873474 w211003).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV w245832 => ?_⟩
  · obtain ⟨hnum, w484628, -, -⟩ := hadm.numeric p
    have low := w644980 hnum hj (hsrc p) (hY p) (w352282.w238697 ((T.low p).good j).w228972 _)
      ((((T.low p).good j).w963061 w484628).smul _) hlo
    have up := w911904 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans w880662⟩
    have e := w223613 (T.high p) E' (w063112.w949131 h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans w360284
  · obtain ⟨w, hw, hl⟩ := hlift V hV w245832
    exact ⟨w, hw.mono w743545 (by simpa only [one_mul] using w393059), hl.mono w443466 w579747⟩

end ErdosWoods.Three.Residue
