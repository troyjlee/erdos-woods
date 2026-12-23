import Three.Residue.Energy

/-!
# Initial rational component

Apply the energy decrement at most ⌊t⁴/(50 ε²)⌋ times, as in
Project 11's P.M09101. The actual precision and initial frequency
approximation use the new restricted-scale inequalities.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802
open private w439130.E.w999802.w385884 from P.M09101
open private w439130.E.w999802.w063380 from P.M09101
open private w439130.E.w999802.w077078 from P.M09101
open private w439130.E.w999802.w140324 from P.M09101
open private w439130.E.w999802.v478784 from P.M09101

section w075883
variable [v080436] {A : v746865} {d : v622112 A} {s : Sc} {𝒮 : w181769.w889322 A 2 10 s} {T : Towers 𝒮}
  {c c' : v887503 2 (w439130.E.w999802.size 2 s)} {I : Finset v642603} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem w786642 (h : At d T c I u uo R B ς e δ) {R' B' w424522 e' δ' : ℝ} (hR : R ≤ R') (hB : B ≤ B')
    (w772462 : ς ≤ w424522) (he : e ≤ e') (hδ : δ ≤ δ') : At d T c I u uo R' B' w424522 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono w772462 fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem w985891 (h : At d T c I u uo R B ς e δ) (hc : ∀ i < 2, c'.idx i = c.idx i) :
    At d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [v887503.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin 2) => E ω i + w398963 _ (w136914 (c'.X i)) ω) = fun ω i => E ω i + w398963 _ (w136914 (c.X i)) ω := by
      funext ω i
      simp only [v887503.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def w038715 (d : v622112 A) (T : Towers 𝒮) (k : ℕ) : Prop :=
  ∃ (c : v887503 2 (w439130.E.w999802.size 2 s)) (I : Finset v642603) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    At d T c I u uo (s.lam * v594492 s ^ 2 + 4 * k) (s.lam ^ 2 + k * energyFee s) (2 * k * s.w109547 3) (1 + 5 * k) (2 * k) ∧
    c.name 2 ∉ I ∧ w225675 u ^ 2 + k * (depth s ^ 2 / 2) ≤ (s.lam * v594492 s / 10) ^ 2
end w075883

theorem Window.slender_le [v080436] {s : Sc} (h : Window s) : slender s ≤ 1 := by
  rw [slender,div_le_iff₀ (mul_pos (by norm_num) h.pos),one_mul]
  exact (pow_le_one₀ h.epsilon.le (show accuracy s ≤ 1 by linarith only [h.tol])).trans
    (one_le_mul_of_one_le_of_one_le (by norm_num) h.one)

theorem Window.seed_fee [v080436] {s : Sc} (h : Window s)
    {k : ℝ} (hk : 4*k ≤ s.lam * v594492 s ^ 2) :
    s.lam ^ 2 + k * energyFee s ≤ credit s := by
  have hl := h.positive
  have ht := h.pos
  have hu : k ≤ s.lam * v594492 s ^ 2 := by
    linarith only [hk, mul_nonneg hl.le (sq_nonneg (v594492 s))]
  have low : s.lam ^ 2 ≤ s.lam ^ 4 * v594492 s ^ 8 :=
    (pow_le_pow_right₀ (by linarith only [h.scale]) (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one))
  unfold energyFee credit
  calc
    _ ≤ s.lam ^ 4 * v594492 s ^ 8 + (s.lam * v594492 s ^ 2) * (s.lam ^ 3 * v594492 s ^ 6) :=
      add_le_add low (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = s.lam ^ 4 * (2 * v594492 s ^ 8) := by ring
    _ ≤ s.lam ^ 4 * (v594492 s * v594492 s ^ 8) := by gcongr; exact h.ord
    _ ≤ _ := by
      rw [←pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) (by positivity)

set_option maxHeartbeats 1800000 in
theorem Window.seed [v080436] {s : Sc} (hadm : Window s)
    {A : v746865} {d : v622112 A} (hd : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮) :
    ∃ (c : v887503 2 (w439130.E.w999802.size 2 s)) (I : Finset v642603) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    At d T c I u uo (2 * s.lam * v594492 s ^ 2) (credit s) (slender s) (depth s) (depth s) ∧ c.name 2 ∉ I ∧
    w953472 (slender s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * depth s := by
  have w694053 : w204106 := w206512
  have w911673 := hadm.slender_room
  have w240261 := hadm.step_size
  have w463900 := hadm.size_log
  have hT := hadm.big
  have w846707 := hadm.pos
  have hl := hadm.tl
  have w513829 := hadm.four
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans w513829
  have w340901 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 := hadm.slender_pos
  have w316566 := hadm.slender_le
  have hn1 : (1 : ℝ) ≤ 2 := by norm_num
  have hnt := hadm.ord
  have hti : s.w109547 3 = s.lam⁻¹ ^ 3 := rfl
  have w240723 : depth s = slender s * s.lam / v594492 s := rfl
  have hnum := fun k hk => w439130.E.w999802.w140324 (by linarith) hε0 w316566 w911673 hn1 hnt (Nat.cast_nonneg k) hk
  have w423175 : ∀ i, 2 ≤ w439130.E.w999802.size 2 s i := fun i => by show 2 ≤ s.v929462 2 10 ^ _ + 2; omega
  have : ∀ i, NeZero (w439130.E.w999802.size 2 s i) := fun i => ⟨by have := w423175 i; omega⟩
  have w866331 : ∀ i < 2, 2 * ((w439130.E.w999802.size 2 s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ w439130.E.w999802.size 2 s i := fun i hi => by
    have e : 3 * 2 + 51 - i = 3 * 2 + 51 - (i + 1) + 1 := by omega
    show 2 * (s.v115716 2 10 (3 * 2 + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.v115716 2 10 (3 * 2 + 51 - i)
    rw [e]
    exact w240261 _
  have w424931 : ∀ i < 2, ((w439130.E.w999802.size 2 s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ w439130.E.w999802.size 2 s i := fun i hi => by
    have := w866331 i hi
    have : (0 : ℝ) ≤ (w439130.E.w999802.size 2 s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have w713276 : ∀ i < 2, w439130.E.w999802.size 2 s i ≠ w439130.E.w999802.size 2 s (i + 1) := fun i hi h => by
    have h1 := w866331 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ w439130.E.w999802.size 2 s (i + 1) := by exact_mod_cast w423175 (i + 1)
    nlinarith
  have hmono : ∀ i, w439130.E.w999802.size 2 s i ≤ w439130.E.w999802.size 2 s 0 := by
    have hm : Monotone (s.v115716 2 10) := monotone_nat_of_le_succ fun k => by
      have := w240261 k
      have : (s.v115716 2 10 k : ℝ) ≤ s.v115716 2 10 (k + 1) := by nlinarith [(Nat.cast_nonneg (s.v115716 2 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := w439130.E.w999802.w385884 w423175 w713276 (w439130.E.w999802.w063380 w423175 w713276 fun _ => 0) ∅
  obtain ⟨c₁, hc₁, w340821⟩ := w439130.E.w999802.w385884 w423175 w713276 c₀ (Finset.univ.image fun i : Fin 2 => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin 2 => c₀.name i
  have mem₁ : ∀ i < 2, c₁.name i ∈ I₁ := fun i hi => by
    simp only [v887503.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin 2) => c₁.X i ω
  have w512847 : Loc Z := (w063112.w977788 I₁).w966344 (w439130.E.w999802.w077078 mem₁)
  have hH : H Z ≤ v594492 s ^ 2 / 400 := by
    refine (w075803.w110713.w093035 w512847).trans ?_
    have hQ : (Fintype.card (∀ i : Fin 2, ZMod (w439130.E.w999802.size 2 s i)) : ℝ) ≤ (w439130.E.w999802.size 2 s 0 : ℝ) ^ 2 := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin 2, w439130.E.w999802.size 2 s i ≤ w439130.E.w999802.size 2 s 0 ^ 2 := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin 2 => w439130.E.w999802.size 2 s i) (w439130.E.w999802.size 2 s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin 2, ZMod (w439130.E.w999802.size 2 s i))) ≤ Real.log ((w439130.E.w999802.size 2 s 0 : ℝ) ^ 2) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = 2 * Real.log (w439130.E.w999802.size 2 s 0) := Real.log_pow _ _
      _ ≤ v594492 s ^ 2 / 400 := by linarith
  obtain ⟨w, hw, near⟩ := hadm.frequency hd Z w512847 (by nlinarith)
  have w631577 := near.trans (hadm.shrink (by decide : 1 ≤ 2))
  set ℓ := w170394 (v066965 s) s.w900349
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ v066965 s := by unfold v066965; positivity
    have w160814 : ((s.w900349 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (v066965 s) s.w900349).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, w160814]
    exact max_le (by nlinarith) (by linarith)
  have hF : w225675 (w851296 A.tow058570 Z) ≤ v594492 s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [w761826 w512847]; nlinarith) (by positivity)).2
  have start : w038715 d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • w851296 (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (w866599 w512847).mono (w439130.E.w999802.w077078 mem₁) g hg]
    · refine w953472.v586705 (by simp) fun p => ⟨?_, ?_⟩
      · rw [v746865.w817772, w379801.w460046, w379801.w740514 _ w512847, ← w405871 p.1 w512847, w903466.v039638]
        have h1 := (w586893 p.1 w _).trans w631577
        have h2 : s.lam * s.w109547 1 = 1 := by
          rw [Sc.w109547, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.w420401 p.1 w) (y := A.w420401 p.1 (w851296 A.tow058570 Z))]
      · have := w694053 (T.low p) c₁ (hadm.numeric p).1 (hadm.numeric p).2.1 w424931 w423175 mem₁
        convert this using 2
        simp
    · exact w340821
    · have hw' : w225675 w ≤ v594492 s / 20 + s.w109547 1 := by
        have : w225675 w ≤ w225675 (w851296 A.tow058570 Z) + dist w (w851296 A.tow058570 Z) :=
          (dist_triangle w (w851296 A.tow058570 Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.w109547 1 ≤ v594492 s / 20 := by simpa [Sc.w109547] using hinv
      have h3 : w225675 (ℓ • w) ≤ s.lam * v594492 s / 10 := by
        rw [w889675]
        nlinarith [ℓ.2, w603083 w]
      have h4 := pow_le_pow_left₀ (w603083 _) h3 2
      push_cast
      linarith
  have bound : ∀ k, w038715 d T k → 50 * slender s ^ 2 * k ≤ v594492 s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (depth s ^ 2 / 2) * (100 * v594492 s ^ 2) ≤ (s.lam * v594492 s / 10) ^ 2 * (100 * v594492 s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w225675 u)]) (by positivity)
    have h2 : (k : ℝ) * (depth s ^ 2 / 2) * (100 * v594492 s ^ 2) = 50 * slender s ^ 2 * k * s.lam ^ 2 := by
      rw [w240723]; field_simp; ring
    have h3 : (s.lam * v594492 s / 10) ^ 2 * (100 * v594492 s ^ 2) = v594492 s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine w439130.E.w999802.v478784 ⌊v594492 s ^ 4 / (50 * slender s ^ 2)⌋₊ start (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, w243059, hN⟩ := hk
  obtain ⟨hR, -, hΨ, hτ, w772462, w423365, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, w243059, hN⟩)
  have hB := hadm.seed_fee hR
  have cap := hadm.credit_bound
  rw [← w240723] at hΨ hτ
  rw [← hti] at w772462 w423365
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w254702 : w225675 u ≤ 3 / 2 * s.lam * v594492 s := by
    have h2 : w225675 u ^ 2 ≤ (s.lam * v594492 s / 10) ^ 2 := by nlinarith [mul_nonneg w532320 (sq_nonneg (depth s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) w846707
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' w115439 hst w554030 hper using hadm.improve hd T hS (by linarith) (by linarith) w254702 w243059
  by_cases w619423 : ∃ i, depth s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := w619423
    obtain ⟨c', hc', w102522⟩ := w439130.E.w999802.w385884 w423175 w713276 c (insert (c.name 2) I)
    refine ⟨c', insert (c.name 2) I, u' i, w115439 i,
      w985891 (w786642 (hst i) ?_ ?_ ?_ ?_ ?_) hc', w102522, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [w554030 i]
  · left
    have w740289 : ∀ i, Ψ i ≤ depth s ^ 2 := fun i => not_lt.1 fun h => w619423 ⟨i, h⟩
    have w551961 : 0 ≤ depth s := by linarith
    refine ⟨c, I, u, uo, w786642 hS (by linarith) (by linarith) w423365 (by linarith) (by linarith), w243059,
      (w953472.w104199 hper).mono w772462 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (w740289 i)).trans_eq (Real.sqrt_sq w551961)
    linarith

end ErdosWoods.Three.Residue
