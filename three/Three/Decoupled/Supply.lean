import Three.Decoupled.Frame
import Three.Levels.Construction
import Three.Levels.Initial
import Three.Levels.Positive
import Three.Levels.Negative
import Three.Cutoff.Valid

/-!
# Decoupled initial-row supply and positive/negative translations

Parameterizes the level budget by an arbitrary additive height ratio `h_lvl ≤ 1`
(`BudgetAt`) and proves `ValidBase`, `SupplyDec`, `w007501`, and `w291762` on
`Levels.frame S J t Q` under `Residue.SizesAt 123 J t` without `2^231 ≤ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080 w403962.w982958 w403962.w466854

variable {A : v746865} {d : v622112 A}

structure BudgetAt {n : ℕ} (S : w361980 d n) (b : ℕ) (J t h_lvl : ℝ) : Prop where
  w300989 : J ^ 9 / 2 ≤ S.w473136.card
  w110781 : ∀ P ∈ S.w473136, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  w475238 : J ^ 10 ≤ S.w475238
  w768481 : S.w768481 = 11 * t
  w888671 : S.w888671 ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  w001460 : 3749 / 10000 * (S.lam : ℝ) ^ 2 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 3751 / 10000 * (S.lam : ℝ) ^ 2
  moment : ∀ P ∈ S.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → w080701.w523772 (S.w515110 P E a)
  coupled : ∀ P ∈ S.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → w560388.GaussianGap (S.w530544 P E a) (S.w515110 P E a)
  w199728 : 0 ≤ S.w199728 ∧ S.w199728 ≤ √(2 * n) * S.lam / t ^ 2
  w249695 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.w249695 k s ∧ S.w249695 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  w854715 : (S.w854715 : ℝ) ≤ t ^ (b + 5)
  w355152 : S.w355152 = 100 / t
  w192396 : 0 ≤ S.w192396 ∧ S.w192396 ≤ h_lvl * ((S.lam : ℝ) ^ 2 * J)
  w262189 : S.w262189 ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  w954447 : 0 ≤ S.w954447 ∧ S.w954447 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  w128037 : S.w128037 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  w710886 : S.w710886 = J ^ 3
  η : S.η = J⁻¹ ^ 2

section LevelsRondo123
open w357961.w075803.w700974 hiding v066965 w682037 w556548 w927159 w394330
open w439130 w439130.E w439130.E.w790156
open w439130.E.w790156.w178017
open private w087914 w253142 from P.M28769
open private w758436 from P.M33051

theorem levelsRondo123 {Y_res J t h_lvl : ℝ}
    (hc : d.w339979 2000)
    (hs : Residue.SizesAt 123 J t)
    (hr : Residue.ResultLevelReal d 51 172 Y_res J t)
    (hlvl0 : 0 ≤ h_lvl)
    (hY0 : 0 ≤ Y_res)
    (hYJ : Y_res ≤ t ^ 51 * J)
    (hY_lvl : 2 * t ^ 2 * (t ^ 51 * Y_res + 4000 * t ^ 112) ≤ h_lvl * (t ^ 102 * J))
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J)
    (card : 100 * (2 : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : w361980 d 2, BudgetAt S 51 J t h_lvl ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 := by
  classical
  have ht10000 : (10000 : ℝ) ≤ t := le_trans (by norm_num) hs.huge
  have ht20 : (20 : ℝ) ≤ t := by linarith
  have t0 : 0 ≤ t := hs.pos.le
  have t1 : 1 ≤ t := hs.one
  have tpos : 0 < t := hs.pos
  have hJ20 : (20 : ℝ) ≤ J := by linarith [hs.tJ]
  have hJpos : 0 < J := hs.Jpos
  have hJ1 : 1 ≤ J := t1.trans hs.tJ
  have tb : t ^ (2 * 51 + 18) ≤ J :=
    (pow_le_pow_right₀ t1 (by decide : 2 * 51 + 18 ≤ 123)).trans hs.height
  have range51 : t ^ 51 ≤ J :=
    (pow_le_pow_right₀ t1 (by decide : 51 ≤ 123)).trans hs.height
  have small : 3 * v066965 t < 1 - 1 / 2 := by
    have : v066965 t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht20) 2
    linarith
  obtain ⟨ζ, ζ', hζ, hζ'⟩ := selectTightReal d (n := 2) (b := 51) (C := 172) (θ := 1 / 2)
    le_rfl (by norm_num) (by decide) (by linarith) small range51 (by linarith) hr
  set Λ : Finset ℝ := w757148 (1 / 2) (v066965 t) (t ^ 51)
  set w513643_val : ℝ := 2 * t ^ 2 * (t ^ 51 * Y_res + 2 * 2000 * (t ^ (51 + 5)) ^ 2)
  set w302694_val : ℝ := 2 * t ^ 2 * (3 + 2 * t ^ (51 - 5))
  set w721885_val : ℝ := √(2 * (2 : ℕ)) * v066965 t * (w682037 51 t : ℝ)
  let w832852_fn (k : ℕ) (s : ℝ) : ℝ :=
    v066965 t * ((2 : ℕ) * w927159 t Λ) +
      2 * (2 : ℕ) * k * (2 + 2 * (2 : ℕ) + (2 : ℕ) * s) * (Λ.card + 1) ^ 2 *
        (w682037 51 t : ℝ) ^ 2 / ⌈J ^ 10⌉₊
  have hκ_b : 0 ≤ w927159 t Λ ∧ w927159 t Λ ≤ 2 * t ^ 2 * t ^ (2 * 51) :=
    w798658 (by linarith) (w684300 hζ.w865349) hζ.mem hζ.card
  have h_sim : ∀ (j : Fin 2) (z : ℝ), t ^ 2 ≤ z → z ≤ 2 * J →
      ∃ (y : A.M.F) (B : Finset Nat.Primes),
        A.w152852 y ∧ w904492.w327685 y ⌊t ^ (51 + 5)⌋₊ ∧
        d.D y ≤ (1 + 100 / t) * ((j : ℕ) + 1) * w927159 t Λ * z + w513643_val ∧
        (B.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * w473136 J + 2 * J ^ 4 ∧
        ∀ P ∈ w403962.w515762 J, P ∉ B → ∃ E,
          w403962.w239044 ((P : ℕ) ^ 2) (fun _ : Unit => w080701.v339805 z 0) E (J⁻¹ ^ 4) ∧
          dist (A.w420401 P y) (ζ P E (Pi.single ((), j) 1)) ≤ w302694_val := by
    intro j z hz hz'
    have hz0 : 0 ≤ z := (sq_nonneg t).trans hz
    have hCz : (172 : ℝ) * t ≤ z := by
      calc (172 : ℝ) * t ≤ t * t := mul_le_mul_of_nonneg_right (by linarith) t0
        _ = t ^ 2 := (sq t).symm
        _ ≤ z := hz
    obtain ⟨y, w757149, err, ⟨fin, rnk⟩, sl⟩ :=
      hζ.combine hc hY0 j hCz hz' (w080701.w355114 hJpos.le hz0 0)
    have hcost : (1 + 100 / t) * ((j : ℕ) + 1) * w927159 t Λ * z + w513643_val ≤ J ^ 2 := by
      have hj2 : ((j : ℕ) : ℝ) + 1 ≤ 2 := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      have h100 : 1 + 100 / t ≤ 2 := by linarith [(div_le_one tpos).2 (by linarith : (100 : ℝ) ≤ t)]
      have p1 : (1 + 100 / t) * ((j : ℕ) + 1) * w927159 t Λ * z ≤ 16 * t ^ 104 * J := by
        calc (1 + 100 / t) * ((j : ℕ) + 1) * w927159 t Λ * z
            ≤ (2 * 2) * (2 * t ^ 2 * t ^ 102) * (2 * J) :=
              mul_le_mul (mul_le_mul (mul_le_mul h100 hj2 (by positivity) (by norm_num))
                hκ_b.2 hκ_b.1 (by positivity)) hz' hz0 (by positivity)
          _ = 16 * t ^ 104 * J := by ring
      have p2 : w513643_val ≤ 2 * t ^ 104 * J + 8000 * t ^ 114 := by
        dsimp only [w513643_val]
        calc 2 * t ^ 2 * (t ^ 51 * Y_res + 2 * 2000 * (t ^ (51 + 5)) ^ 2)
            ≤ 2 * t ^ 2 * (t ^ 51 * (t ^ 51 * J) + 4000 * t ^ 112) := by
              have : 2 * (2000 : ℝ) * (t ^ (51 + 5)) ^ 2 = 4000 * t ^ 112 := by ring
              rw [this]; gcongr
          _ = 2 * t ^ 104 * J + 8000 * t ^ 114 := by ring
      have q1 : 36 * t ^ 104 ≤ J := by
        calc 36 * t ^ 104 ≤ t * t ^ 104 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = t ^ 105 := (pow_succ' t 104).symm
          _ ≤ J := (pow_le_pow_right₀ t1 (by decide : 105 ≤ 123)).trans hs.height
      have q2 : 8000 * t ^ 114 ≤ J := by
        calc 8000 * t ^ 114 ≤ t * t ^ 114 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = t ^ 115 := (pow_succ' t 114).symm
          _ ≤ J := (pow_le_pow_right₀ t1 (by decide : 115 ≤ 123)).trans hs.height
      nlinarith [mul_le_mul_of_nonneg_right q1 hJpos.le]
    have hD := d.w285291 fin
    have hsum : ∑ P ∈ w403962.w515762 J, err P * Real.log ((P : ℕ) : ℝ) ≤ J ^ 2 := by
      have hsh := sl.height (w403962.w515762 J)
      push_cast at hsh
      dsimp only [w513643_val] at hcost
      linarith
    have hM2 := w851107 hJpos (w385207 (w403962.w515762 J) err sl.w354834 (ε := J⁻¹ ^ 2) hsum)
    have hB1 : (((w403962.w515762 J).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) ≤
        w757149.card := by
      have hsub : ((w403962.w515762 J).filter fun P : Nat.Primes => P.1 ∈ w757149).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ w757149 := by
        intro x hx; obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx; exact (Finset.mem_filter.1 hP).2
      exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
    refine ⟨y, (w403962.w515762 J).filter fun P => P.1 ∈ w757149 ∨ J⁻¹ ^ 2 < err P,
      fin, rnk, ?_, ?_, ?_⟩
    · have h0 := sl.height ∅
      rw [Finset.sum_empty, add_zero] at h0
      exact h0
    · have hsub : ((w403962.w515762 J).filter fun P => P.1 ∈ w757149 ∨ J⁻¹ ^ 2 < err P) ⊆
          ((w403962.w515762 J).filter fun P : Nat.Primes => P.1 ∈ w757149) ∪
            ((w403962.w515762 J).filter fun P => J⁻¹ ^ 2 < err P) := by
        intro P hP
        rw [Finset.mem_filter] at hP
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact hP.2.elim (fun h => Or.inl ⟨hP.1, h⟩) (fun h => Or.inr ⟨hP.1, h⟩)
      have hcard_u := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard_r : (((w403962.w515762 J).filter fun P => P.1 ∈ w757149 ∨ J⁻¹ ^ 2 < err P).card : ℝ) ≤
          (((w403962.w515762 J).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) +
            (((w403962.w515762 J).filter fun P => J⁻¹ ^ 2 < err P).card : ℝ) := by
        exact_mod_cast hcard_u
      linarith [sl.w057403]
    · intro P hP w982678
      have hnot : ¬ (P.1 ∈ w757149 ∨ J⁻¹ ^ 2 < err P) :=
        fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)
      push Not at hnot
      have w903072 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
      have h1 : J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 w903072.1
      have h2 : ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := (Nat.le_floor_iff (by positivity)).1 w903072.2
      have : NeZero ((P : ℕ) ^ 2) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, w904687, w655835⟩ := w651118 z ((P : ℕ) ^ 2)
      have w441161 := (w655835 hz0).trans (w902308 hJ20 hs.logJ (by push_cast; linarith) hz h2)
      refine ⟨E, by unfold w403962.w239044; exact ⟨w904687, w441161⟩, ?_⟩
      exact (sl.red P h1 h2 hnot.1 E w904687 w441161).trans
        (Levels.tail ht20 (by decide) tb (sl.w354834 P) hnot.2)
  have w708215 : (361 : ℝ) ^ 2 ≤ J := by
    have h4 : (20 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht20 4
    have ht4 : t ^ 4 ≤ J := (pow_le_pow_right₀ t1 (by decide : 4 ≤ 123)).trans hs.height
    norm_num at h4 ⊢; linarith
  have w240326 : t ^ 2 ≤ 2 * J := by
    have : t ^ 2 ≤ J := (pow_le_pow_right₀ t1 (by decide : 2 ≤ 123)).trans hs.height
    linarith
  have F : ∀ (z : ℝ) (j : Fin 2), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      t ^ 2 ≤ z ∧ z ≤ 2 * J →
        (A.w152852 y ∧ w904492.w327685 y ⌊t ^ (51 + 5)⌋₊ ∧
        d.D y ≤ (1 + 100 / t) * ((j : ℕ) + 1) * w927159 t Λ * z + w513643_val ∧
        (B.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * w473136 J + 2 * J ^ 4 ∧
        ∀ P ∈ w403962.w515762 J, P ∉ B → ∃ E,
          w403962.w239044 ((P : ℕ) ^ 2) (fun _ : Unit => w080701.v339805 z 0) E (J⁻¹ ^ 4) ∧
          dist (A.w420401 P y) (ζ P E (Pi.single ((), j) 1)) ≤ w302694_val) := by
    intro z j
    by_cases hz : t ^ 2 ≤ z ∧ z ≤ 2 * J
    · obtain ⟨y, B, h⟩ := h_sim j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_sim j (t ^ 2) le_rfl w240326
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B w310462 using F
  set Ball : Finset Nat.Primes :=
    𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin 2 => B z j
  have w366019 : (Ball.card : ℝ) ≤ (w473136 J : ℝ) / 50 + J ^ 5 := by
    set X : ℝ := 2 * t⁻¹ ^ 3 * w473136 J + 2 * J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin 2, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin 2, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin 2, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (w310462 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin 2, X) = (𝔖.card : ℝ) * 2 * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have w000344 : t ^ 3 * t⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have w099857 : 0 ≤ t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (2 : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (2 : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) w099857
        _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [w000344]
    have ht3J : t ^ 3 ≤ J := (pow_le_pow_right₀ t1 (by decide : 3 ≤ 123)).trans hs.height
    have w430291 : (2 : ℝ) * 𝔖.card ≤ J / 100 := by linarith
    have e2 : (2 : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
      mul_le_mul_of_nonneg_right w430291 (by positivity)
    have hP0 : (0 : ℝ) ≤ w473136 J := Nat.cast_nonneg _
    have w694113 := mul_le_mul_of_nonneg_right e1 hP0
    have w314734 : 0 ≤ J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * 2 * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((2 : ℝ) * 𝔖.card * t⁻¹ ^ 3 * w473136 J) + (2 : ℝ) * 𝔖.card * (2 * J ^ 4) := by
          rw [hX]; ring
      _ ≤ (w473136 J : ℝ) / 50 + J ^ 5 := by nlinarith
  obtain ⟨hcard, w054873⟩ := w403962.w017515 w403962.w071703 J w708215 Ball w366019
  have hsub : ∀ P ∈ w403962.w515762 J \ Ball, P ∈ w403962.w515762 J :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((w682037 51 t : ℝ≥0) : ℝ) = ((w682037 51 t : ℕ) : ℝ) := NNReal.coe_natCast _
  have w605702 : t ^ 51 ≤ ((w682037 51 t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := Levels.covariance_sharp (b := 51) (by decide) ht10000
  have hcounted : ∀ P ∈ w403962.w515762 J,
      w216828 (ζ P) (w927159 t Λ) (w394330 t Λ) (w682037 51 t) ∧
      w560388.v307400 (ζ' P) (w560388.w262536 (v066965 t) Λ) ∧
      (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ 2))
        (a : σ × Fin 2 → ℝ≥0), w369767 (fun ω α => E α ω) →
        dist (ζ' P E a) (ζ P E a) ≤ w721885_val * ∑ q, (a q : ℝ)) ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ 2))
        a (β : σ → (ZMod ((P : ℕ) ^ 2))ˣ), w369767 (fun ω α => E α ω) →
        ζ P (fun α ω => (β α : ZMod ((P : ℕ) ^ 2)) * E α ω) a = ζ P E a := by
    intro P hP
    obtain ⟨h1, h2⟩ := w758436 hJpos.le hP
    obtain ⟨𝒥, w117811, -⟩ := hζ.w515110
    have eq := (w117811 P h1 h2).2
    have B' := hζ' P h1 h2
    refine ⟨?_, B'.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
    · rw [eq]
      exact w345776 (𝒥 P h1 h2) (w682037 51 t) (w684300 hζ.w865349) fun x hx =>
        ⟨(hζ.mem x hx).1, (hζ.mem x hx).2.trans (by exact_mod_cast w790156.w894491)⟩
    · refine (B'.w305471 E a hE).trans (le_of_eq ?_)
      dsimp only [w721885_val]; push_cast; ring
    · rw [eq]; exact (𝒥 P h1 h2).unit E _ β hE
  have hacc1 : ∀ P ∈ w403962.w515762 J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (α γ : σ) (a : σ × Fin 2 → ℝ≥0) (k : ℕ), α ≠ γ →
      w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈J ^ 10⌉₊ →
      w151421 (ζ P) (w927159 t Λ) α γ a k (w832852_fn k (∑ q, (a q : ℝ))) := by
    intro P hP σ _ _ α γ a k w713276 ha hk
    have hη := w684300 hζ.w865349
    obtain ⟨𝒥, w117811, -⟩ := hζ.w515110
    have hl_mem : ∀ x ∈ Λ, 0 < x ∧ w080701.v579514 (v066965 t) x ≤ ((w682037 51 t : ℕ) : ℝ) :=
      fun x hx => ⟨(hζ.mem x hx).1, (hζ.mem x hx).2.trans (by exact_mod_cast w790156.w894491)⟩
    obtain ⟨hc_p, h1, h2⟩ := w087914 hJpos.le hP
    obtain ⟨w226095, hζ_eq⟩ := w117811 P h1 h2
    have w967363 : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc_p
    have key := w403962.w829716 w713276 a ha k (P : ℕ) (A.res P) (v066965 t) Λ (𝒥 P h1 h2)
      ((w682037 51 t : ℕ) : ℝ) w226095 hη.1 hη.2 hl_mem w967363
    rw [hζ_eq]
    intro E N β χ s hE hN hβ hs_arg
    refine le_trans ?_ (key E N β χ s hE hN hβ hs_arg)
    have hpos_c : (0 : ℝ) < (⌈J ^ 10⌉₊ : ℝ) :=
      (pow_pos hJpos 10).trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * ((2 : ℕ) : ℝ) * k * (2 + 2 * (2 : ℕ) + (2 : ℕ) * ∑ q, (a q : ℝ)) *
        (Λ.card + 1) ^ 2 * ((w682037 51 t : ℕ) : ℝ) ^ 2 := by positivity
    have w157548 := div_le_div_of_nonneg_left hnum hpos_c
      (show (⌈J ^ 10⌉₊ : ℝ) ≤ ((P : ℕ) : ℝ) by exact_mod_cast hc_p)
    dsimp only [w832852_fn]
    exact sub_le_sub_left (add_le_add le_rfl w157548) _
  have hacc2 : ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ J → 0 ≤ s → s ≤ J →
      0 ≤ w832852_fn k s ∧ w832852_fn k s ≤ (2 : ℕ) * ((w682037 51 t : ℕ) : ℝ) ^ 2 / (2 * t ^ 2) := by
    intro k s hk hs0 hs_hi
    have hη := w684300 hζ.w865349
    have w400511 : t ^ 7 ≤ J := (pow_le_pow_right₀ t1 (by decide : 7 ≤ 123)).trans hs.height
    have hL : 0 < t ^ 51 := by positivity
    have hsq := w608784 (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hP : J ^ 10 ≤ (⌈J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    exact w253142 (2 : ℕ) k t J ((w682037 51 t : ℕ) : ℝ) (t ^ 51) (w927159 t Λ) Λ.card s
      (⌈J ^ 10⌉₊ : ℝ) (Nat.cast_nonneg _) (by push_cast; linarith) ht20 hJ20 w400511 hL.le
      w790156.w894491 hsq (Nat.cast_nonneg _) hζ.card (Nat.cast_nonneg _) hk hs0 hs_hi hP
  refine ⟨{
    w888671 := 2000
    w872210 := hc
    w473136 := w403962.w515762 J \ Ball
    w475238 := ⌈J ^ 10⌉₊
    w768481 := 11 * t
    w535101 := fun P hP => ⟨(w054873 P (hsub P hP)).2.2.1,
      (w054873 P (hsub P hP)).2.2.2.trans (by linarith [hs.logJ])⟩
    lam := (w682037 51 t : ℝ≥0)
    κ := w927159 t Λ
    κ₁ := w394330 t Λ
    κ' := w560388.w262536 (v066965 t) Λ
    w963999 := le_trans (by positivity) hKW.1
    w199728 := w721885_val
    w515110 := ζ
    w530544 := ζ'
    w026591 := fun P hP => (hcounted P (hsub P hP)).1
    w934632 := fun P hP => (hcounted P (hsub P hP)).2.2.2
    isExact := fun P hP => (hcounted P (hsub P hP)).2.1
    w716270 := fun P hP => (hcounted P (hsub P hP)).2.2.1
    w249695 := w832852_fn
    w305037 := fun P hP => hacc1 P (hsub P hP)
    sizes := 𝔖
    w261875 := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    w854715 := ⌊t ^ (51 + 5)⌋₊
    w355152 := 100 / t
    w192396 := w513643_val
    w262189 := w302694_val
    w954447 := J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := w310462 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun w982678 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, w982678⟩⟩
    w128037 := ⌊J ^ (1 / 4 : ℝ)⌋₊
    w710886 := J ^ 3
    η := J⁻¹ ^ 2
    w366885 := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    w890138 := pow_pos (inv_pos.2 hJpos) 2 }, ?_, rfl, rfl⟩
  refine
    { w300989 := hcard
      w110781 := fun P hP => ⟨(w054873 P (hsub P hP)).1, (w054873 P (hsub P hP)).2.1⟩
      w475238 := Nat.le_ceil _
      w768481 := rfl
      w888671 := by nlinarith
      lam := by show ((w682037 51 t : ℝ≥0) : ℝ) = ((⌈t ^ 51⌉₊ : ℕ) : ℝ); rw [hl]
      w001460 := by rw [hl]; exact hKW
      moment := fun P hP _ _ _ E a he => by
        obtain ⟨lo, hi⟩ := w758436 hJpos.le (hsub P hP)
        obtain ⟨𝒥, f, -⟩ := hζ.w515110
        change w080701.w523772 (ζ P E a)
        rw [(f P lo hi).2]
        exact fun k => (𝒥 P lo hi).moment E _ k he
      coupled := fun P hP => by
        obtain ⟨lo, hi⟩ := w758436 hJpos.le (hsub P hP)
        exact (hζ' P lo hi).gap
      w199728 := by
        rw [hl]; dsimp only [w721885_val]; unfold v066965
        exact ⟨by positivity, le_of_eq (by ring)⟩
      w249695 := fun k s hk hs0 hs_hi => by rw [hl]; exact hacc2 k s hk hs0 hs_hi
      w854715 := Nat.floor_le (pow_nonneg t0 _)
      w355152 := rfl
      w192396 := by
        rw [hl]; dsimp only [w513643_val]
        refine ⟨by positivity, ?_⟩
        have heq112 : 2 * (2000 : ℝ) * (t ^ (51 + 5)) ^ 2 = 4000 * t ^ 112 := by ring
        have hlam2 : t ^ 102 ≤ ((w682037 51 t : ℕ) : ℝ) ^ 2 := by
          rw [show t ^ 102 = (t ^ 51) ^ 2 by ring]
          exact pow_le_pow_left₀ (by positivity) w605702 2
        rw [heq112]
        exact hY_lvl.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlam2 hJpos.le) hlvl0)
      w262189 := by
        rw [hl]; dsimp only [w302694_val]
        refine w819754 t _ (51 - 5) ht20 (by decide) ?_
        rw [← pow_add, show 5 + (51 - 5) = (51 : ℕ) by decide]
        exact w605702
      w954447 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      w128037 := rfl
      w710886 := rfl
      η := rfl }

end LevelsRondo123

open w357961.w075803.w700974

structure ParamsDec (S : w361980 d 2) (J t : ℝ) (Q : ℕ) (h_lvl : ℝ) : Prop where
  num : BudgetAt S 51 J t h_lvl
  hlvl : 0 ≤ h_lvl ∧ h_lvl ≤ 1
  sizes : S.sizes = w799146 J t Q
  ht : Residue.SizesAt 123 J t
  hQ : 1099511627776 ≤ Q
  upper : Q ≤ 2 ^ 960
  prec : 1073741824 * (Q : ℝ) ^ 33 ≤ t ^ 3
  hD : S.w199728 * 792 * 256 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 22

def SupplyDec (K : w444176 d 2) (e_small H_supply : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
    (a : σ × Fin 2 → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
    4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
    ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 ∧
      (∑ x, (a x : ℝ) ≤ 16 →
        K.w876224 Z a y e_small 100 1 ∧
        K.w876224 Z a y (K.rowRadius 33) 100 1 ∧
        d.D y ≤ K.w557612 z a + H_supply * K.w014017 ^ 2 * K.J)

theorem SupplyDec.toSupply {K : w444176 d 2} {e_small H_supply : ℝ}
    (hs : SupplyDec K e_small H_supply) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
      (a : σ × Fin 2 → ℝ≥0),
      (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
      4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
      ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 := by
  intro σ _ _ Z z a hz hc ha
  obtain ⟨y, hy1, hy2, -⟩ := hs Z z a hz hc ha
  exact ⟨y, hy1, hy2⟩

namespace ParamsDec
variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ} {h_lvl : ℝ} (h : ParamsDec S J t Q h_lvl)
include h

theorem hQ100 : 100 ≤ Q := le_trans (by decide) h.hQ
theorem huge : 4000 ≤ t := le_trans (by norm_num) h.ht.huge
theorem height : 4000 ≤ J := h.huge.trans h.ht.tJ
theorem q100 : (100 : ℝ) ≤ Q := by exact_mod_cast h.hQ100
theorem q1 : (1 : ℝ) ≤ Q := by linarith only [h.q100]
theorem price_bound : 262144 * (Q : ℝ) ^ 33 ≤ t ^ 3 :=
  (mul_le_mul_of_nonneg_right (by norm_num : (262144 : ℝ) ≤ 1073741824) (by positivity)).trans h.prec

theorem precision : 1024 * (Q : ℝ) ^ 11 ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) h.ht.pos.le
  refine le_trans ?_ h.prec
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem qpow {r : ℕ} (hr : r ≤ 11) : (Q : ℝ) ^ r ≤ t :=
  (pow_le_pow_right₀ h.q1 hr).trans ((le_mul_of_one_le_left (by positivity)
    (by norm_num : (1 : ℝ) ≤ 1024)).trans h.precision)

theorem nodes : 52428800 * (Q : ℝ) ^ 66 ≤ t ^ 6 := by
  rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul t]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.prec 2)
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num : (52428800 : ℝ) ≤ 1073741824 ^ 2) (by positivity)

theorem q28 : (Q : ℝ) ^ 28 ≤ t ^ 3 := calc
  _ ≤ (Q : ℝ) ^ (11 * 3) := pow_le_pow_right₀ h.q1 (by decide)
  _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _

theorem q61 : (Q : ℝ) ^ 61 ≤ t ^ 6 := calc
  (Q : ℝ) ^ 61 ≤ (Q : ℝ) ^ (11 * 6) := pow_le_pow_right₀ h.q1 (by decide)
  _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _

theorem seven : 7 * (Q : ℝ) ^ 60 ≤ t ^ 6 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.precision 6)
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ h.q1 (by decide))
    (by positivity) (by positivity)

theorem q60 : (Q : ℝ) ^ 60 ≤ t ^ 6 :=
  (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 7)).trans h.seven

theorem lam : t ^ 51 ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _

theorem lam_upper : (S.lam : ℝ) ≤ t ^ 52 := by
  rw [h.num.lam, pow_succ _ 51]
  have ht := h.ht.one
  have h1 : 1 ≤ t ^ 51 := one_le_pow₀ ht
  calc _ ≤ t ^ 51 + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
    _ ≤ t ^ 51 * 2 := by linarith only [h1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h.huge]) (zero_le_one.trans h1)

theorem log_exp : Real.exp (-t) ≤ J⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ h.ht.Jpos ((Real.exp_log h.ht.Jpos).symm.le.trans (Real.exp_le_exp.2 h.ht.logJ))

theorem rpow20 {r k : ℕ} (hr : r * 20 ≤ 123 * k) : t ^ r ≤ J ^ ((k : ℝ) / 20) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show ((k : ℝ) / 20) * (20 : ℕ) = k by push_cast; ring, Real.rpow_natCast]
  exact le_trans (by rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ h.ht.one hr)
    (pow_le_pow_left₀ (by positivity) h.ht.height k)

theorem root : t ^ 6 ≤ J ^ (1 / 20 : ℝ) := by simpa using h.rpow20 (r := 6) (k := 1) (by decide)

theorem root_twice : 2 * t ^ 6 ≤ J ^ (1 / 20 : ℝ) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (1 / 20 : ℝ) * (20 : ℕ) = 1 by norm_num, Real.rpow_one, mul_pow, ← pow_mul]
  have h2 : (2 : ℝ) ^ 20 ≤ t := (by norm_num : (2 : ℝ) ^ 20 ≤ 10 ^ 100).trans h.ht.huge
  refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ h.ht.one (by decide)).trans h.ht.height

theorem rank : t ^ 52 ≤ J ^ (9 / 20 : ℝ) := by simpa using h.rpow20 (r := 52) (k := 9) (by decide)

theorem tall : 12 * (t ^ 60) ^ 2 ≤ J := by
  have ht := h.ht.pos
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans (by norm_num) h.huge : 12 ≤ t)
      (sq_nonneg (t ^ 60))) ?_
  rw [← pow_mul, ← pow_succ']
  exact (pow_le_pow_right₀ h.ht.one (by decide)).trans h.ht.height

theorem capacity : (Q : ℝ) ^ 60 * t ^ 60 ≤ J ^ (20 / 40 : ℝ) * t ^ 6 := by
  have he : t ^ 60 ≤ J ^ (20 / 40 : ℝ) := by
    have ha := h.rpow20 (r := 60) (k := 10) (by decide)
    norm_num at ha ⊢
    exact ha
  rw [mul_comm]
  exact mul_le_mul he h.q60 (by positivity) (Real.rpow_nonneg h.ht.Jpos.le _)

theorem pow_root {r : ℕ} (hr : r ≤ 6) : t ^ r ≤ J ^ (1 / 20 : ℝ) :=
  (pow_le_pow_right₀ h.ht.one hr).trans h.root

theorem lam_rpow : (S.lam : ℝ) ≤ J ^ (9 / 20 : ℝ) := h.lam_upper.trans h.rank

theorem lam2 : (S.lam : ℝ) ^ 2 * (1000 * t ^ 2) ≤ J ^ (17 / 20 : ℝ) := by
  have ht := h.ht.pos
  have hl : (S.lam : ℝ) ≤ 2 * t ^ 51 := by
    rw [h.num.lam]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ t ^ 51 by positivity),
      one_le_pow₀ (n := 51) h.ht.one]
  refine le_trans (show (S.lam : ℝ) ^ 2 * (1000 * t ^ 2) ≤ 4000 * t ^ 104 by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S.lam.2 hl 2) (by positivity)) ?_
    exact le_of_eq (by ring)) ?_
  apply le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (17 / 20 : ℝ) * (20 : ℕ) = (↑(17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
      ← pow_mul]
  have h4 : (4000 : ℝ) ^ 20 ≤ t := (by norm_num : (4000 : ℝ) ^ 20 ≤ 10 ^ 100).trans h.ht.huge
  refine le_trans (mul_le_mul_of_nonneg_right h4 (by positivity)) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.ht.height 17)
  rw [← pow_succ', ← pow_mul]
  exact pow_le_pow_right₀ h.ht.one (by decide)

open private w029171 w587685 w038936 w034372 w138563 from P.M20073

theorem validBase : ValidBase (Levels.frame S J t Q) := by
  have w574991 := h.huge
  have w605702 := h.lam
  have w825814 := h.lam_rpow
  have w354342 := h.log_exp
  have w906024 : (20 : ℝ) ≤ J := by linarith only [h.height]
  have w632629 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have w573381 : J ^ (9 / 20 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 9 := by
    rw [w029171 w632629]; norm_num
  have hlev : J ^ (37 / 20 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 37 := by
    rw [w029171 w632629]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [w029171 w632629, ← Real.rpow_neg w632629]; norm_num
  have w607588 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [w029171 w632629]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg w632629 _
  have rank_eq : (Levels.expanded S J t).w128037 = ⌊J ^ (20 / 40 : ℝ) * t ^ 6⌋₊ := by
    unfold Levels.expanded
    dsimp only
    rw [h.num.w128037, max_eq_right]
    exact Nat.floor_le_floor ((Real.rpow_le_rpow_of_exponent_le hJ1
      (show (1 / 4 : ℝ) ≤ 20 / 40 by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.ht.one)))
  have w907243 : ((Levels.expanded S J t).w128037 : ℝ) ≤ J ^ (20 / 40 : ℝ) * t ^ 6 := by
    rw [rank_eq]; exact Nat.floor_le (by positivity)
  have h30 : J ^ (20 / 40 : ℝ) * t ^ 6 ≤ (J ^ (1 / 20 : ℝ)) ^ 11 := by
    rw [pow_succ _ 10]
    exact mul_le_mul (by rw [w029171 w632629]; norm_num) h.root (by positivity) (by positivity)
  have rank_hi := w907243.trans h30
  have rank_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) rank_hi 2
  rw [← pow_mul, show 11 * 2 = (22 : ℕ) by decide] at rank_sq
  rw [w573381] at w825814
  have tw := h.root
  generalize J ^ (1 / 20 : ℝ) = w at w573381 h30 hlev hpi w607588 hw0 rank_hi rank_sq w825814 tw
  have hq := h.q100
  have w094685 := h.q1
  have w038255 := h.ht.one
  have w846707 := h.ht.pos.le
  have tuck {i : ℕ} (hi : i ≤ 6) : t ^ i ≤ w := (pow_le_pow_right₀ w038255 hi).trans tw
  have w895881 : t ≤ w := by simpa using tuck (by decide : 1 ≤ 6)
  have hw1 : 1 ≤ w := w038255.trans w895881
  have qw : (Q : ℝ) ^ 60 ≤ w := h.q60.trans (tuck (by decide))
  have w733956 : (S.lam : ℝ) ≤ w ^ 9 := w825814
  have w768266 : (Q : ℝ) ^ 60 ≤ J :=
    w607588.symm ▸ qw.trans (le_self_pow₀ hw1 (by decide : 20 ≠ 0))
  have hc₀ : S.w888671 ≤ t ^ 2 := h.num.w888671
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have w071252 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have w404545 : t ^ 6 ≤ J := by
    rw [w607588]; exact (tuck (by decide)).trans (le_self_pow₀ hw1 (by norm_num))
  refine
    { w118401 := h.hQ100
      largeQ := h.hQ
      short := le_rfl
      w054410 := by decide
      w804391 := le_trans (by decide) h.hQ100
      w144903 := w768266
      w212723 := h.q60.trans ((pow_le_pow_right₀ w038255 (by decide : 6 ≤ 51)).trans w605702)
      w001460 := ⟨h.num.w001460.1, h.num.w001460.2.1, h.num.w001460.2.2.2⟩
      w598881 := ⟨h.num.w199728.1, Or.inr ⟨h.hD, h.upper, h.num.coupled⟩⟩
      trace := ?_
      w194281 := ?_
      low := ?_
      w456622 := ?_
      w654594 := ?_
      w987722 := ?_
      w169921 := ?_
      w911584 := ?_
      w599225 := ?_
      nodes := ?_ }
  · change (Levels.expanded S J t).w675907 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold w361980.w675907
      change Real.sqrt (8 * ((Levels.expanded S J t).w128037 : ℝ) * S.η) ≤ _
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 29 := calc
        _ ≤ (7 * (Q : ℝ) ^ 60) ^ 2 := by
              rw [mul_pow, ← pow_mul]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (t ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) h.seven _
        _ ≤ w ^ 29 := (pow_le_pow_left₀ (by positivity) (tuck (by decide : 6 ≤ 6)) 2).trans
              (pow_le_pow_right₀ hw1 (by decide))
      calc 8 * ((Levels.expanded S J t).w128037 : ℝ) * S.η ≤ 8 * w ^ 11 * (J ^ 2)⁻¹ := by
              rw [hη]; gcongr
        _ = 8 * w ^ 11 / (w ^ 20) ^ 2 := by rw [w607588, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 11 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 11 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 11 * w ^ 29 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (w768266.trans (le_self_pow₀ hJ1 two_ne_zero))
  · right
    have hR : (1 : ℝ) ≤ (Levels.expanded S J t).w128037 := by
      exact_mod_cast (Levels.expanded S J t).w366885
    have he : ((Levels.expanded S J t).w128037 : ℝ) ≤ J :=
      rank_hi.trans (by rw [w607588]; exact pow_le_pow_right₀ hw1 (by decide))
    have hc : S.w888671 ≤ w := hc₀.trans (tuck (by decide))
    have hl : Real.log (2 * (Levels.expanded S J t).w128037) ≤ w ^ 2 := by
      refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left he
        (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity)]
      nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
        h.ht.logJ, w895881, w574991]
    constructor
    · change S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) *
          Real.log (2 * (Levels.expanded S J t).w128037) ≤ J / (Q : ℝ) ^ 60
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ w * w ^ 11 * w ^ 2 * w := by
            have := S.w872210.nonneg
            exact mul_le_mul (mul_le_mul (mul_le_mul hc rank_hi (by positivity) hw0)
              hl (Real.log_nonneg (by linarith only [hR])) (by positivity))
              qw (by positivity) (by positivity)
        _ = w ^ 15 := by ring
        _ ≤ J := by rw [w607588]; exact pow_le_pow_right₀ hw1 (by decide)
    · change 2 * S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2 ≤ J ^ 2
      calc _ ≤ w * w * w ^ 22 := mul_le_mul (mul_le_mul (by linarith) hc S.w872210.nonneg hw0)
            rank_sq (by positivity) (by positivity)
        _ = w ^ 24 := by ring
        _ ≤ J ^ 2 := by rw [w607588, ← pow_mul]; exact pow_le_pow_right₀ hw1 (by decide)
  · change Q ^ 60 * ⌊t ^ 60⌋₊ ≤ (Levels.expanded S J t).w128037 ∧
      (Q : ℝ) ^ 60 * (⌊t ^ 60⌋₊ : ℕ) * J ^ 2 ≤ S.w710886 ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊t ^ 60⌋₊ : ℕ)
    have product : (Q : ℝ) ^ 60 * (⌊t ^ 60⌋₊ : ℝ) ≤ J ^ (20 / 40 : ℝ) * t ^ 6 := calc
      _ ≤ (Q : ℝ) ^ 60 * t ^ 60 :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
      _ ≤ J ^ (20 / 40 : ℝ) * t ^ 6 := h.capacity
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [rank_eq]; apply Nat.le_floor; simpa only [Nat.cast_mul, Nat.cast_pow] using product
    · rw [h.num.w710886]
      calc (Q : ℝ) ^ 60 * (⌊t ^ 60⌋₊ : ℕ) * J ^ 2 ≤ w ^ 20 * J ^ 2 :=
            mul_le_mul_of_nonneg_right
              ((product.trans h30).trans (pow_le_pow_right₀ hw1 (by decide))) (sq_nonneg _)
        _ = J ^ 3 := by rw [w607588]; ring
    · have hc : ((⌈t ^ 51⌉₊ : ℕ) : ℝ) ≤ t ^ 60 :=
        h.num.lam ▸ h.lam_upper.trans (pow_le_pow_right₀ w038255 (by decide))
      rw [h.num.lam]; exact_mod_cast Nat.le_floor hc
  · change 0 ≤ (Levels.expanded S J t).w068945 ∧ (Levels.expanded S J t).w068945 ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2 ≤ t ^ 2 * w ^ 22 :=
            mul_le_mul hc₀ rank_sq (by positivity) (by positivity)
        _ ≤ w * w ^ 22 := mul_le_mul_of_nonneg_right (tuck (by decide)) (by positivity)
        _ = w ^ 23 := by ring
        _ ≤ J ^ 3 := by rw [w607588, ← pow_mul]; exact pow_le_pow_right₀ hw1 (by decide)
    have w275207 : (Levels.expanded S J t).w068945 =
        4 * (J ^ 3 + S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      change 4 * (S.w710886 + S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2) / S.η = _
      rw [h.num.w710886, hη]
    rw [w275207, hη, w071252]
    have w654677 : 0 ≤ S.w888671 := S.w872210.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), w071252]
      calc 4 * (J ^ 3 + S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2) ≤ 8 * J ^ 3 := by
            linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ w094685 (by norm_num)).trans w768266).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  · change (Q : ℝ) ^ 60 * J ^ 6 < S.w473136.card
    have hcard : J ^ 9 / 2 ≤ S.w473136.card := h.num.w300989
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact w138563 w906024
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.w473136.card := hcard
  · change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp ((2 : ℕ) * S.w768481 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have w808409 : Real.exp (20 * -t) ≤ (w ^ 20)⁻¹ ^ 20 := by
      rw [← w607588, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have w842034 : (Q : ℝ) ^ 60 ≤ w ^ 390 := qw.trans (le_self_pow₀ hw1 (by decide))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * (w ^ 20)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact w587685 (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.w768481]
      exact w038936 (by push_cast; linarith only [w574991]) w846707
  · change 0 ≤ t ^ 2 ∧ 0 ≤ S.w768481 ∧ t ^ 2 + S.w768481 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ w227886 J t Q ∧
        w227886 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have w000344 : t ^ 2 + 11 * t ≤ t ^ 3 := w034372 w574991
    refine ⟨sq_nonneg t, by rw [h.num.w768481]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.w768481, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t ^ 6 := by gcongr; exact h.q60
        _ = t ^ 9 := by ring
        _ ≤ J := (pow_le_pow_right₀ w038255 (by decide : 9 ≤ 123)).trans h.ht.height
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 2 := by
          refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.precision 2)
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul (by norm_num) (pow_le_pow_right₀ h.q1 (by decide))
            (by positivity) (by positivity)
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr
          _ = t ^ 4 := by ring
          _ ≤ J := (pow_le_pow_right₀ w038255 (by decide : 4 ≤ 6)).trans w404545
      unfold w227886
      linarith
  · change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 11 + 1 →
      w227886 J t Q + i * (J / (Q : ℝ) ^ 11) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  · intro P w755951
    obtain ⟨p1, p2⟩ := h.num.w110781 P w755951
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have w308795 : (S.lam : ℝ) ≤ J := by
      rw [w607588]; exact w733956.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  · change 2 ≤ 52428800 * Q ^ 66 ∧ 52428800 * Q ^ 66 * ⌊t ^ 54⌋₊ ≤ ⌊t ^ 60⌋₊ ∧
      ((52428800 * Q ^ 66 : ℕ) : ℝ) * J ^ (37 / 20 : ℝ) ≤ J ^ 2
    have hk := h.nodes
    refine ⟨?_, ?_, ?_⟩
    · have hq1 : 1 ≤ Q ^ 66 := one_le_pow₀ (by have := h.hQ100; omega)
      omega
    · apply Nat.le_floor
      push_cast
      calc 52428800 * (Q : ℝ) ^ 66 * (⌊t ^ 54⌋₊ : ℝ) ≤ t ^ 6 * t ^ 54 := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = t ^ 60 := by rw [← pow_add]
    · push_cast
      rw [hlev, w607588]
      calc 52428800 * (Q : ℝ) ^ 66 * w ^ 37 ≤ w ^ 3 * w ^ 37 := by
            gcongr
            exact hk.trans ((tuck (by decide)).trans (le_self_pow₀ hw1 (by decide)))
        _ = (w ^ 20) ^ 2 := by ring

section NodeTranslation

open private w309428 from P.M02979
open private w266498 from P.M02979
open private w414485 from P.M44105

omit h in
private lemma row_bound_dec {k D c P L u : ℝ} (hu : 20 ≤ u) (w532320 : 0 ≤ k) (hk : 2 * k ≤ u)
    (hD : D ≤ u ^ 37) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 10) (w262360 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 10) : k * D + c * P ^ 2 * L ≤ u ^ 38 := by
  have h1 : 2 * (k * D) ≤ u ^ 38 := calc
    _ = 2 * k * D := by ring
    _ ≤ 2 * k * u ^ 37 := by gcongr
    _ ≤ u * u ^ 37 := by gcongr
    _ = u ^ 38 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 32 := calc
    c * P ^ 2 * L ≤ u * (u ^ 10) ^ 2 * (2 * u * u ^ 10) := by gcongr
    _ = 2 * u ^ 32 := by ring
  have h3 : 4 * u ^ 37 ≤ u ^ 38 := by rw [pow_succ' u 37]; gcongr; linarith
  have h4 : u ^ 32 ≤ u ^ 37 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith only [h1, h2, h3, h4]

omit h in
private lemma node_bound_dec {T P h' u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 38)
    (h1 : 4 * (P ^ 2 * h') ≤ u ^ 40) : T + P ^ 2 * h' ≤ u ^ 40 := by
  have hu0 : 0 ≤ u := by linarith
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 38 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith only [hT, h1, h2, h3, pow_nonneg hu0 40]

omit h in
private lemma cost_bound_dec {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 10) (hT : T ≤ u ^ 38) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 33) ≤ u ^ 100 := by
  have h1 : 4 * P * T / η ≤ 4 * u ^ 88 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 38 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 10 * u ^ 38 * u ^ 40 := by gcongr
      _ = 4 * u ^ 88 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 33) ≤ 8 * u ^ 34 := calc
    2 * (k + 1) * (2 * u ^ 33) ≤ (4 * u) * (2 * u ^ 33) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 34 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 40 * u ^ 60 := by
    rw [← pow_add, show 40 + 60 = 99 + 1 by decide, pow_succ' u 99]
    gcongr; linarith
  have h3' : 12 * u ^ 99 ≤ u ^ 100 := by simpa [← pow_add] using h3
  have h4 : u ^ 88 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 34 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private theorem nodeStep_dec {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370}
    {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : w954849 Z α γ y ρ k N H π') (a : σ × Fin 2 → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hαγ : α ≠ γ) (hL : ∀ δ, Loc (Z δ)) (hy : A.w152852 y) (hR : w660772 S Z a y e p m)
    (ha : ∑ x, (a x : ℝ) ≤ t ^ 3) (hI : w004246 (fun j => a (α, j)) (fun j => a (γ, j)))
    (hk : 0 < k ∧ (k : ℝ) ≤ t ^ 6) (hH : (H : ℝ) ≤ t ^ 6) (hρ : (ρ : ℝ) ≤ t ^ 54)
    (hDy : d.D y ≤ J ^ (37 / 20 : ℝ)) (hs : F.v732368 s) (w082701 : w357961.ht s ≤ 3 * J) :
    F.w247197 S ≤ J ^ (38 / 20 : ℝ) ∧ d.D (F.v368323 s) ≤ J ^ 2 ∧
      ((k * ρ : ℕ) : ℝ) ≤ t ^ 60 ∧
      w660772 S (w626543 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v368323 s)
        (e + 1 + S.lam * √((2 : ℕ) / k)) (p - π') (m + J ^ 5) := by
  obtain ⟨w532320, w666504⟩ := hk
  have w579674 : (20 : ℝ) ≤ t := by linarith only [h.huge]
  have hJ : (20 : ℝ) ≤ J := by linarith only [h.height]
  have htu := h.root_twice
  have htp := h.tall
  have w632629 : (0 : ℝ) ≤ J := by linarith [hJ]
  have w038255 : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have w462571 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := w309428 w632629 j
  have w149917 : J = u ^ 20 := by rw [← w462571]; norm_num
  have w654578 (j : ℕ) (hj : j ≤ 6) : t ^ j ≤ u := (pow_le_pow_right₀ w038255 hj).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans htu)
  have w814052 : (20 : ℝ) ≤ u := by linarith [w654578 1 (by decide), pow_one t]
  have w513829 : u ≤ J := by rw [w149917]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := w666504.trans (w654578 6 (by norm_num))
  have w774246 : (H : ℝ) ≤ u := hH.trans (w654578 6 (by norm_num))
  have kp : (k : ℝ) * ρ ≤ t ^ 60 := calc
    _ ≤ t ^ 6 * t ^ 54 := by gcongr
    _ = _ := by rw [← pow_add]
  have kps : 2 * ((k : ℝ) * ρ) ≤ u ^ 10 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, ← pow_mul u, show 10 * 2 = (20 : ℕ) by decide, ← w149917]
    exact (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) kp 2)
      (by positivity) (by norm_num)).trans htp
  have w615223 : (k : ℝ) * ρ ≤ u ^ 10 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans kps
  have h74 : J ^ (38 / 20 : ℝ) = u ^ 38 := by rw [← w462571]; norm_num
  have hts' : w357961.ht s ≤ u ^ 22 := calc
    _ ≤ 3 * J := w082701
    _ = 3 * u ^ 20 := by rw [w149917]
    _ ≤ u ^ 2 * u ^ 20 := mul_le_mul_of_nonneg_right
        ((by linarith : 3 ≤ u).trans (le_self_pow₀ (by linarith) (by decide))) (by positivity)
    _ = _ := by ring
  have hts30 : w357961.ht s ≤ u ^ 33 := hts'.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have w446516 : F.w247197 S ≤ u ^ 38 := by
    have h2k : 2 * (k : ℝ) ≤ u := (mul_le_mul_of_nonneg_left w666504 (by norm_num)).trans htu
    refine row_bound_dec w814052 (by positivity) h2k (hDy.trans (by rw [← w462571]; norm_num))
      (h.num.w888671.trans (w654578 2 (by norm_num)))
      (by positivity) w615223 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h74 ▸ w446516, ?_, by exact_mod_cast kp, ?_⟩
  · rw [show J ^ 2 = u ^ 40 by rw [w149917]; ring]
    exact (w080960 F S s hy hs).2.2.2.trans (node_bound_dec w814052 w446516 (by
      calc _ ≤ 4 * ((t ^ 60) ^ 2 * (3 * J)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (mul_le_mul_of_nonneg_left w082701 (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) kp 2) (by positivity))
        _ = (12 * (t ^ 60) ^ 2) * J := by ring
        _ ≤ J * J := by gcongr
        _ = u ^ 40 := by rw [w149917]; ring))
  have w269587 : u ^ 200 ≤ S.w475238 := by
    rw [show u ^ 200 = J ^ 10 by rw [w149917]; ring]; exact h.num.w475238
  have w551070 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.w475238 ∧ 2 * H < S.w475238 :=
    ⟨by exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.w475238 by push_cast; linarith),
     by exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.w475238 by push_cast; linarith)⟩
  have hT : w357961.ht s + Real.log (H + 1) ≤ 2 * u ^ 33 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 33 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [h.num.η, w149917, inv_pow, ← pow_mul]
  refine w260491 S _ _ _ _ _ _ _ _ _
    (w692270 F S s a e p m _ (by decide) hαγ hL hy hR hI w532320 hp hs hT).1 ?_ le_rfl ?_
  · refine w266498 (Nat.one_le_cast.mpr w532320) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 10 ≤ u ^ 11 := by rw [pow_succ' u 10]; gcongr; linarith
      have : u ^ 11 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (h.num.w249695 k _ (hku.trans w513829) (by positivity)
        (ha.trans ((w654578 3 (by norm_num)).trans w513829))).2
      have w749115 := (w892518 2 S.κ _ _ S.w963999 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := h.num.w001460
      have w143865 : (0 : ℝ) ≤ (2 : ℕ) := Nat.cast_nonneg _
      have : ((2 : ℕ) : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ (2 : ℕ) * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : ((2 : ℕ) : ℝ) * S.κ ≤ (2 : ℕ) * (2 / 5 * (S.lam : ℝ) ^ 2) := by
        gcongr; nlinarith [sq_nonneg (S.lam : ℝ)]
      push_cast at *
      linarith [sq_nonneg (S.lam : ℝ)]
  · rw [show J ^ 5 = u ^ 100 by rw [w149917]; ring]
    linarith [cost_bound_dec w814052 hku (by positivity) w615223 w446516 hη]

theorem count : ((Levels.frame S J t Q).k : ℝ) ≤ t ^ 6 := by simpa [Levels.frame] using h.nodes

theorem angle {x : ℝ} (hx : x ≤ -t ^ 2) :
    ((Levels.frame S J t Q).k : ℝ) * Real.exp x ≤ (Levels.frame S J t Q).π := by
  have hJ := h.ht.Jpos
  have h1 : 1 ≤ J := h.ht.one.trans h.ht.tJ
  have hk : ((Levels.frame S J t Q).k : ℝ) ≤ J :=
    h.count.trans ((pow_le_pow_right₀ h.ht.one (by decide : 6 ≤ 123)).trans h.ht.height)
  have he : Real.exp x ≤ J⁻¹ * J⁻¹ := by
    refine le_trans ?_ (mul_self_le_mul_self (Real.exp_nonneg _) h.log_exp)
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : 2 ≤ t := by linarith only [h.huge]
    nlinarith only [hx, mul_le_mul_of_nonneg_left h2 h.ht.pos.le]
  calc _ ≤ J * (J⁻¹ * J⁻¹) := mul_le_mul hk he (Real.exp_nonneg _) hJ.le
    _ = J⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
    _ ≤ J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem node_precision :
    let K := Levels.frame S J t Q
    K.rowRadius 33 + 1 + K.level.lam * √(((2 : ℕ) : ℝ) / K.k) ≤ 2 * K.rowRadius 33 := by
  have hN := h.validBase
  set K := Levels.frame S J t Q
  have hk : (K.k : ℝ) = 52428800 * (K.Q : ℝ) ^ 66 := by simp [K, Levels.frame]
  have w605702 : (K.Q : ℝ) ^ 61 ≤ K.w014017 :=
    h.q61.trans ((pow_le_pow_right₀ h.ht.one (by decide : 6 ≤ 51)).trans h.lam)
  have one : 1 ≤ K.w717789 61 := (one_le_div (hN.w108856 61)).2 w605702
  have u : 100 * K.w717789 60 ≤ K.rowRadius 33 := by
    have hQ : (51200 : ℝ) ≤ K.Q := by
      exact_mod_cast (show 51200 ≤ K.Q from le_trans (by decide) hN.largeQ)
    have hc := (mul_le_mul_of_nonneg_right hQ (hN.w978070 60).le).trans_eq (hN.w716782 59)
    unfold w444176.rowRadius
    linarith only [hc, hN.w216088 (by decide : 33 ≤ 59)]
  have v := hN.w216088 (by decide : 60 ≤ 61)
  have hQ := hN.w108856 66
  have w264636 : (0 : ℝ) < 1 / (5120 * (K.Q : ℝ) ^ 33) :=
    div_pos one_pos (mul_pos (by norm_num) (hN.w108856 33))
  have hq : ((2 : ℕ) : ℝ) / K.k ≤ (1 / (5120 * (K.Q : ℝ) ^ 33)) ^ 2 := by
    rw [show (1 / (5120 * (K.Q : ℝ) ^ 33)) ^ 2 = 1 / (26214400 * (K.Q : ℝ) ^ 66) by ring, hk,
      div_le_div_iff₀ (mul_pos (by norm_num) hQ) (mul_pos (by norm_num) hQ)]
    push_cast
    exact le_of_eq (by ring)
  have hs : √(((2 : ℕ) : ℝ) / K.k) ≤ 1 / (5120 * (K.Q : ℝ) ^ 33) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq w264636.le)
  have hl : K.level.lam * √(((2 : ℕ) : ℝ) / K.k) ≤ K.rowRadius 33 / 10 := by
    calc K.level.lam * √(((2 : ℕ) : ℝ) / K.k) ≤ K.level.lam * (1 / (5120 * (K.Q : ℝ) ^ 33)) :=
          mul_le_mul_of_nonneg_left hs hN.w355061.le
      _ = K.rowRadius 33 / 10 := by simp only [w444176.rowRadius, w444176.w717789]; ring
  linarith only [one, u, v, hl]

theorem sqrt_error :
    let K := Levels.frame S J t Q
    2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.w717789 60 := by
  have ht := h.ht.one
  have h63 : 1 ≤ t ^ 30 := one_le_pow₀ ht
  have h126 : 1 ≤ t ^ 60 := one_le_pow₀ ht
  have hρ : ((Levels.frame S J t Q).ρ₀ : ℝ) ≤ t ^ 60 :=
    (Nat.floor_le (pow_nonneg h.ht.pos.le 54)).trans (pow_le_pow_right₀ h.ht.one (by decide))
  have hs : √(12 * ((Levels.frame S J t Q).ρ₀ : ℝ) + 8) ≤ 5 * t ^ 30 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul]
    norm_num
    linarith only [hρ, h126]
  change _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
  have hQ := h.q100
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ 7 * t ^ 30 * (Q : ℝ) ^ 60 :=
        mul_le_mul_of_nonneg_right (by linarith only [h63, hs]) (by positivity)
    _ = t ^ 30 * (7 * (Q : ℝ) ^ 60) := by ring
    _ ≤ t ^ 30 * t ^ 6 := mul_le_mul_of_nonneg_left h.seven (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact (pow_le_pow_right₀ ht (by decide : 30 + 6 ≤ 51)).trans h.lam

theorem positiveDec : (Levels.frame S J t Q).w007501 := by
  have hN := h.validBase
  obtain ⟨-, -, w273730, -, w674138, -, -, w878374, -⟩ := w466854.w855664
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w546358, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w946861,
    -⟩ := w982958.w485728
  obtain ⟨-, -, -, -, -, -, -, w645205, -, -, -, -, w644084, -⟩ := w464206
  set K := Levels.frame S J t Q
  have hJ1 : (1 : ℝ) ≤ J := hN.w388164
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ 54 := Nat.floor_le (pow_nonneg h.ht.pos.le 54)
  have hJ20 : 20 ≤ J := by linarith only [h.height]
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have w578897 : (1 : ℝ) ≤ K.k := by exact_mod_cast w306636
  intro σ _ _ Z z α γ a y w660186
  have hfin : A.w152852 y := w660186.rep.1.1
  obtain ⟨F⟩ := w273730 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0
    w660186.w024166 w660186.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) w306636 hfin w660186.w456294.1
  have w112801 : ∀ u : ℕ, F.v732368 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 := w660186.sum_le.trans h.q28
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    h.nodeStep_dec F a _ _ _ ((u : ℤ), 1) w660186.ne w660186.w024166.1 hfin w660186.rep.2
      hsum w660186.w903596 ⟨w306636, h.count⟩ h.count hρ w660186.w456294.2 (w112801 u) (by
        simp only [w357961.ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
        rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
        exact max_le (hu.trans (Real.exp_le_exp.2 (by linarith))) (Real.one_le_exp (by linarith)))
  refine ⟨fun u => F.v368323 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have w328243 : z γ - z α ≤ -t ^ 2 := by
      have := w660186.w938749
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := h.angle w328243
    obtain ⟨-, hDy, -, hrep⟩ := hnum u hu
    have fib := w674138 F S ((u : ℤ), 1) hfin (w112801 u)
    have w534835 := w946861 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast w306636.ne' : (K.k : ℝ≥0) ≠ 0)] at w534835
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hDy.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · refine w546358 S _ _ _ _ _ _ _ _ _ w534835 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have a1 : K.rowRadius 33 + 1 + (S.lam : ℝ) * √(((2 : ℕ) : ℝ) / K.k) ≤
            2 * K.rowRadius 33 := h.node_precision
        have a2 : K.rowRadius 33 ≤ K.rowRadius 11 := hN.radius_mono (by decide)
        linarith only [a1, a2]
      · push_cast; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast; linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, w551961, w441409, w408700⟩ := w878374 F S hfin w053627 fun v => by omega
    have w446516 : F.w247197 S ≤ J ^ (38 / 20 : ℝ) :=
      (hnum 0 (by simpa using (Real.exp_pos J).le)).1
    have w892596 := w644084 S τ₀ (J ^ (38 / 20 : ℝ)) 1 w551961 one_pos fun s =>
      (w441409 s).trans w446516
    have hμ : 2 * J ^ (38 / 20 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (38 / 20 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith only [hJ20]) (le_self_pow₀ hJ1 (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : w225675 (F.v368323 (0, 1)).w219048 / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := w339620.w257955 (w674138 F S (0, 1) hfin (w112801 0)).2.1
      push_cast at this
      linarith
    refine w645205 S _ _ _ _ w892596 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have w573381 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := w408700 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [w573381, NNReal.coe_natCast] at hs
      exact hs.trans
        (w414485 (Nat.one_le_cast.2 hm) w578897 hX (Nat.cast_nonneg _) hq h.sqrt_error)

theorem tail :
    let K := Levels.frame S J t Q
    let X := K.k * K.ρ₀
    186 * (X : ℝ) ^ 2 * Real.log (2 * K.k * X) ≤ J := by
  let K := Levels.frame S J t Q
  let X := K.k * K.ρ₀
  have ht := h.ht.pos
  have hk : (K.k : ℝ) ≤ t ^ 6 := h.count
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ 54 := Nat.floor_le (pow_nonneg h.ht.pos.le 54)
  have hX : (X : ℝ) ≤ t ^ 60 := by
    dsimp only [X]
    rw [Nat.cast_mul, show 60 = 6 + 54 by decide, pow_add]
    exact mul_le_mul hk hρ (by positivity) (by positivity)
  have h₂ : 2 ≤ t := by linarith only [h.huge]
  have h₁₈₆ : 186 ≤ t := by linarith only [h.huge]
  have hl : Real.log (2 * K.k * X) ≤ t ^ 2 := by
    rcases eq_or_ne (2 * (K.k : ℝ) * X) 0 with e | e
    · rw [e, Real.log_zero]; exact sq_nonneg _
    have he : 0 < 2 * (K.k : ℝ) * X := lt_of_le_of_ne (by positivity) e.symm
    have cmp : 2 * (K.k : ℝ) * X ≤ t ^ 67 := calc
      _ ≤ t * t ^ 6 * t ^ 60 := by gcongr
      _ = _ := by ring
    refine (Real.log_le_log he cmp).trans ?_
    rw [Real.log_pow, sq]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_self ht.le) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by push_cast; linarith only [h.huge]) ht.le)
  calc _ ≤ 186 * (X : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ t * (t ^ 60) ^ 2 * t ^ 2 := by gcongr
    _ = t ^ 123 := by ring
    _ ≤ J := h.ht.height

theorem negativeDec : (Levels.frame S J t Q).w291762 := by
  have hN := h.validBase
  obtain ⟨-, -, w273730, w479898, w674138, -⟩ := w466854.w855664
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w546358, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w946861,
    -⟩ := w982958.w485728
  set K := Levels.frame S J t Q
  have hJ1 : (1 : ℝ) ≤ J := hN.w388164
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ 54 := Nat.floor_le (pow_nonneg h.ht.pos.le 54)
  have hJ20 : 20 ≤ J := by linarith only [h.height]
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have w798810 : 9 ≤ J := by linarith only [hJ20]
  intro σ _ _ Z z α γ a y w660186
  have hfin : A.w152852 y := w660186.rep.1.1
  obtain ⟨F⟩ := w273730 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0
    w660186.w024166 w660186.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    w306636 hfin w660186.w456294.1
  have w112801 : ∀ s : ℕ, F.v732368 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.v368323 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have w328243 : z γ + t ^ 2 ≤ z α := w660186.w938749
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := h.angle (by linarith only [w328243])
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 := w660186.sum_le.trans h.q28
    obtain ⟨-, hDy, -, hrep⟩ :=
      h.nodeStep_dec F a _ _ _ (-(s : ℤ), 1) w660186.ne w660186.w024166.1 hfin w660186.rep.2
        hsum w660186.w903596 ⟨w306636, h.count⟩ h.count hρ w660186.w456294.2 (w112801 s) (by
          have e : w357961.ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by
            simp [w357961.ht]
          have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
          rw [e, Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
          exact max_le hs (Real.one_le_exp (by linarith)))
    have fib := w674138 F S (-(s : ℤ), 1) hfin (w112801 s)
    have w534835 := w946861 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast w306636.ne' : (K.k : ℝ≥0) ≠ 0)] at w534835
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hDy.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · refine w546358 S _ _ _ _ _ _ _ _ _ w534835 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact h.node_precision
      · push_cast; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast; linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have w012489 : F.w220366.w932892 (0, 1) := by
      simpa [v385319] using w479898 F (0, 1) (by simpa using w112801 0)
    have w041592 : F.w220366.w932892 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simpa [v385319] using w479898 F _ (w112801 s)
    obtain ⟨c, hc1, w009678, hc3⟩ := w620020.w805959.w382108 A d K.k F.w220366 (-(s : ℤ)) u G
      L a₀ w053627 (by omega) (dvd_neg.2 (Int.natCast_dvd_natCast.2 hu)) w012489 w041592 hL
    refine ⟨c, hc1, w009678, ?_⟩
    have e0 : F.v368323 (-((0 : ℕ) : ℤ), 1) = F.w220366.v892529 (0, 1) := by
      simp [w466854.w954849.v368323, v385319]
    have w410163 : F.v368323 (-(s : ℤ), 1) = F.w220366.v892529 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [w466854.w954849.v368323, v385319, Int.cast_one]
    dsimp only
    rw [e0, w410163]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.w220366.z v) = d.D y := fun v => by
      rw [F.w529160 v]; exact d.w316874 (F.translation v) hfin
    have w181890 : F.w220366.w492462 = K.k * K.ρ₀ := by
      simp only [w904492.v999155.w492462, F.w282092, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have htail := h.tail
    have w439717 : K.J = J := rfl
    unfold w620020.w453009
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w181890,
      F.w634693, w439717]
    linarith

end NodeTranslation

section InitialSupply

open private w028649 from P.M13860
open private w547209 w957093 w603958 from P.M87778
open private w266498 from P.M87778
open private w444176.w541863 from P.M29632

private theorem trace_entropy_dec :
    S.w675907 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.w565653 p ≤ S.lam / t ^ 6 := by
  have w632629 := h.ht.Jpos.le
  have ht : (20 : ℝ) ≤ t := le_trans (by norm_num) h.ht.huge
  have hn : 11 * ((2 : ℕ) : ℝ) + 20 ≤ t := le_trans (by norm_num) h.ht.huge
  have w038255 := h.ht.one
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (h.ht.one.trans h.ht.tJ) (by norm_num)
  have w976717 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w493113 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w225075 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have w011952 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have hR : (S.w128037 : ℝ) ≤ w ^ 6 := by
    rw [h.num.w128037, ← w493113]; exact Nat.floor_le (by positivity)
  constructor
  · rw [w361980.w675907, h.num.η, w225075, ← w976717]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.w128037 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  · intro p hp0 hp
    rw [w011952] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ w038255 (by norm_num)).trans h.ht.height
          _ = (w ^ 8) ^ 3 := by rw [← w976717]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have w562518 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) w038255]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have w190203 : 0 < q := by positivity
    have w423175 : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have w768266 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← w976717]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans w423175⟩ ⟨w190203.le, w423175⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := w028649 (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) w768266).trans h.ht.logJ
    have hsum : Real.binEntropy p + p * ((2 : ℕ) * S.w768481) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [h.num.w768481]
      have hpn : p * ((2 : ℕ) * (11 * t)) ≤ q * ((2 : ℕ) * (11 * t)) := by gcongr
      have w147913 : t + 1 + (2 : ℕ) * (11 * t) ≤ t ^ 2 := by
        push_cast at hn ⊢
        linarith [mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      push_cast at hpn w147913 ⊢
      linarith [mul_le_mul_of_nonneg_left w147913 w190203.le]
    rw [w361980.w565653]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * ((2 : ℕ) * S.w768481))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

private theorem clip_row_dec {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370}
    {a : σ × Fin 2 → ℝ≥0} {y : A.M.F} {e p m : ℝ}
    (ha : ∑ x, (a x : ℝ) ≤ 106 * t ^ 2) (hrep : w660772 S Z a y e p m) :
    w660772 S Z a (y.v311397 (⌊t ^ 54⌋₊ : ℝ≥0)) (e + 1) p m := by
  have ht9 : (10 : ℝ) ^ 9 ≤ t := le_trans (by norm_num) h.ht.huge
  have tp : 0 < t := h.ht.pos
  have ht1 : 1 ≤ t := h.ht.one
  have hL : (S.lam : ℝ) ≤ 2 * t ^ 51 := by
    rw [h.num.lam]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 51), one_le_pow₀ ht1 (n := 51)]
  have hκ := h.num.w001460.2.1.trans h.num.w001460.2.2.2
  have entry (x y' : σ × Fin 2) : v376252 σ 2 S.κ x y' ≤ (S.lam : ℝ) ^ 2 := by
    unfold v376252
    split
    · have hi : ((min (x.2 : ℕ) y'.2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast (min_le_left (x.2 : ℕ) (y'.2 : ℕ)).trans (show (x.2 : ℕ) ≤ 1 by omega)
      linarith only [hκ, mul_le_mul_of_nonneg_right hi S.w963999, sq_nonneg (S.lam : ℝ)]
    · exact sq_nonneg _
  rcases hrep with ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP hp E hE => ?_⟩
  dsimp only
  rw [v746865.w757567]
  have hip := (w560912.w743507 (⌊t ^ 54⌋₊ : ℝ≥0)).dist_le_mul (A.w420401 P y) (S.w515110 P E a)
  rw [NNReal.coe_one, one_mul] at hip
  refine (dist_triangle _ ((S.w515110 P E a).v311397 (⌊t ^ 54⌋₊ : ℝ≥0)) _).trans
    (add_le_add (hip.trans (hq P hP hp E hE)) ((dist_comm _ _).trans_le ?_))
  set x0 := S.w515110 P E a
  set r0 : ℝ≥0 := (⌊t ^ 54⌋₊ : ℝ≥0)
  have hr : t ^ 54 / 2 ≤ (r0 : ℝ) := by
    rw [NNReal.coe_natCast]
    linarith only [Nat.lt_floor_add_one (t ^ 54), le_self_pow₀ ht1 (by decide : 54 ≠ 0), ht9]
  have hr' : (r0 : ℝ) ≤ t ^ 54 := by
    rw [NNReal.coe_natCast]; exact Nat.floor_le (by positivity)
  have rp : 0 < r0 := NNReal.coe_pos.mp ((by positivity : 0 < t ^ 54 / 2).trans_le hr)
  have hσ : w225675 x0 ^ 2 ≤ 50000 * t ^ 106 := by
    rw [← w539883.w206583, (S.w026591 P hP).gram E a a hE.1]
    calc _ ≤ ∑ x, ∑ y', (a x : ℝ) * (S.lam : ℝ) ^ 2 * (a y' : ℝ) := by
          gcongr with x _ y' _; exact entry x y'
      _ = (∑ x, (a x : ℝ)) * (S.lam : ℝ) ^ 2 * ∑ y', (a y' : ℝ) := by
          simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm
      _ ≤ (106 * t ^ 2) * (2 * t ^ 51) ^ 2 * (106 * t ^ 2) := by gcongr
      _ = 44944 * t ^ 106 := by ring
      _ ≤ _ := by gcongr; norm_num
  have q : 2 * ((110 : ℕ) : ℝ) * w225675 x0 ^ 2 / (r0 : ℝ) ^ 2 ≤ t⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ tp]
    calc _ ≤ 2 * ((110 : ℕ) : ℝ) * (50000 * t ^ 106) * t := by gcongr
      _ = 11000000 * t ^ 107 := by norm_num; ring
      _ ≤ (t / 4) * t ^ 107 := by gcongr; linarith
      _ = (t ^ 54 / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine (pow_le_pow_iff_left₀ dist_nonneg zero_le_one two_ne_zero).mp ?_
  refine ((h.num.moment P hP E a hE.1).w386026 le_rfl rp (by decide : 1 ≤ 110)).trans ?_
  calc _ ≤ (t ^ 54) ^ 2 * (t⁻¹) ^ 110 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hr' 2)
          (pow_le_pow_left₀ (by positivity) q 110) (by positivity) (by positivity)
    _ ≤ 1 ^ 2 := by
      rw [one_pow, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by decide)

private theorem rank_bound_dec : t ^ 59 ≤ J ^ (20 / 40 : ℝ) * t ^ 6 := by
  refine le_trans ?_ (le_mul_of_one_le_right (Real.rpow_nonneg h.ht.Jpos.le _) (one_le_pow₀ h.ht.one))
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (40 : ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
    show (20 / 40 : ℝ) * (40 : ℕ) = (↑(20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.ht.height 20)
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ h.ht.one (by decide)

private theorem weighted_dec {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → w226370) (z : σ → ℝ) (a : σ × Fin 2 → ℝ≥0)
    (hz : ∀ α, z α ∈ S.sizes ∧ w301791 (Z α) (z α) 0)
    (hcard : (Fintype.card σ : ℝ) * 2 ≤ t) (ha' : ∑ x, (a x : ℝ) ≤ 106 * t ^ 2)
    (hcost : (Fintype.card σ : ℝ) * 2 * ∑ x, (a x : ℝ) ≤ t ^ 3 / 2) :
    ∃ y, A.w152852 y ∧ w904492.w327685 y ⌊t ^ 54⌋₊ ∧ (Levels.expanded S J t).w623600 y ∧
      d.D y ≤ (1 + 100 / t) * ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α +
        (h_lvl * ∑ x, (a x : ℝ) + 1 / t) * ((S.lam : ℝ) ^ 2 * J) ∧
      w660772 S Z a y
        (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5) := by
  have ha : ∑ x, (a x : ℝ) ≤ t ^ 3 := ha'.trans (by
    rw [show t ^ 3 = t * t ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h.huge) (sq_nonneg _))
  have w579674 : 20 ≤ t := by linarith only [h.huge]
  obtain ⟨-, w472331⟩ := h.trace_entropy_dec
  have w038255 := h.ht.one
  have w064040 {k l : ℕ} (hkl : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ w038255 hkl
  have w022844 : 400 ≤ J := by linarith only [h.height]
  have w632629 := h.ht.Jpos
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK' : (Fintype.card (σ × Fin 2) : ℝ) ≤ t := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK := hK'.trans (le_self_pow₀ w038255 (show 7 ≠ 0 by decide))
  set L : ℝ := (S.lam : ℝ) with w842274
  have w831488 : t ^ 51 ≤ L := h.lam
  let w := ∑ x, (a x : ℝ)
  have hr (x) : ⌈(a x : ℝ) * S.w854715⌉₊ + 1 ≤ ⌈w * (S.w854715 : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ w := Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)
    gcongr
  have hKr : ((Fintype.card (σ × Fin 2) * (⌈w * (S.w854715 : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ 59 := by
    have ht0 : 0 ≤ t := by linarith
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ w * (S.w854715 : ℝ))
    have h7 : t ^ 2 ≤ t ^ 59 := w064040 (by decide)
    have hKw : (Fintype.card (σ × Fin 2) : ℝ) * w ≤ t ^ 3 / 2 := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcost
    have hρ := h.num.w854715
    push_cast
    calc (Fintype.card (σ × Fin 2) : ℝ) * (⌈w * (S.w854715 : ℝ)⌉₊ + 1)
        ≤ Fintype.card (σ × Fin 2) * (w * (S.w854715 : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = (Fintype.card (σ × Fin 2) * w) * S.w854715 + 2 * Fintype.card (σ × Fin 2) := by ring
      _ ≤ t ^ 3 / 2 * t ^ 56 + 2 * t := by gcongr
      _ = t ^ 59 / 2 + 2 * t := by ring
      _ ≤ t ^ 59 := by nlinarith only [h7, w579674]
  have w907243 : Fintype.card (σ × Fin 2) * (⌈w * (S.w854715 : ℝ)⌉₊ + 1) ≤
      (Levels.expanded S J t).w128037 :=
    (Nat.le_floor (hKr.trans h.rank_bound_dec)).trans (le_max_right _ _)
  have hJ1 : 1 ≤ J := h.ht.one.trans h.ht.tJ
  have hR : ((Levels.expanded S J t).w128037 : ℝ) ≤ J ^ (20 / 40 : ℝ) * t ^ 6 := by
    unfold Levels.expanded
    dsimp only
    rw [h.num.w128037, max_eq_right]
    · exact Nat.floor_le (by positivity)
    · exact Nat.floor_le_floor ((Real.rpow_le_rpow_of_exponent_le hJ1
        (show (1 / 4 : ℝ) ≤ 20 / 40 by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.ht.one)))
  have w037866 : ((Levels.expanded S J t).w128037 : ℝ) ^ 2 ≤ J * t ^ 12 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2).trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast w632629.le, ← pow_mul,
      show (20 / 40 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have w592256 : (Levels.expanded S J t).w675907 ≤ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    change 8 * ((Levels.expanded S J t).w128037 : ℝ) * S.η ≤ _
    have hRJ : ((Levels.expanded S J t).w128037 : ℝ) ≤ J := by
      apply le_of_pow_le_pow_left₀ two_ne_zero w632629.le
      exact w037866.trans ((mul_le_mul_of_nonneg_left
        ((w064040 (by decide : 12 ≤ 123)).trans h.ht.height) w632629.le).trans_eq (sq J).symm)
    rw [h.num.η, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [hRJ, le_self_pow₀ hJ1 two_ne_zero, hJ1]
  obtain ⟨w914423, w216166⟩ := w547209 (J := J) (by linarith)
  have hmax0 : max (0 : ℝ) 0 = 0 := max_self 0
  have w190203 : 0 ≤ S.w954447 + max (0 : ℝ) 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [h.num.w954447.1, Real.rpow_nonneg w632629.le (-1 / 3 : ℝ)]
  have w094685 : S.w954447 + max (0 : ℝ) 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have : J ^ (-4 : ℝ) ≤ J ^ (-1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h95 : S.w954447 ≤ J ^ (-4 : ℝ) := by
      refine h.num.w954447.2.trans_eq ?_
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg w632629.le]
      norm_num
    linarith [hmax0]
  obtain ⟨y, w674138, w361177, hDy, w188411⟩ := w458137 (Levels.expanded S J t) Z z (max 0 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩)
    hr w907243 (w094685.trans w216166)
  have hsq : 100 ≤ t := by linarith only [h.huge]
  have hbound : w340560 (Levels.expanded S J t) z a ≤
      (1 + 100 / t) * ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α +
        (h_lvl * w + 1 / t) * (L ^ 2 * J) := by
    rw [w603958, show (Levels.expanded S J t).w355152 = 100 / t from h.num.w355152, add_assoc]
    refine add_le_add le_rfl ?_
    have h1 : S.w192396 * w ≤ h_lvl * (L ^ 2 * J) * w :=
      mul_le_mul_of_nonneg_right h.num.w192396.2 ha0
    have hcR : S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2 ≤ t ^ 14 * J :=
      ((mul_le_mul_of_nonneg_right h.num.w888671 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left w037866 (sq_nonneg t))).trans_eq (by ring)
    have h2 : (Fintype.card (σ × Fin 2) : ℝ) *
        (2 * S.w888671 * ((Levels.expanded S J t).w128037 : ℝ) ^ 2) ≤ 2 * t ^ 21 * J :=
      calc _ ≤ (Fintype.card (σ × Fin 2) : ℝ) * (2 * t ^ 14 * J) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ ≤ t ^ 7 * (2 * t ^ 14 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = 2 * t ^ 21 * J := by ring
    have h3 : 2 * t ^ 21 * J ≤ (1 / t) * (L ^ 2 * J) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hL20 : t ^ 20 ≤ L := (w064040 (by decide : 20 ≤ 51)).trans w831488
      calc 2 * t ^ 21 * J * t = (2 * t ^ 22) * J := by ring
        _ ≤ (t ^ 20) ^ 2 * J := by
          apply mul_le_mul_of_nonneg_right _ w632629.le
          calc 2 * t ^ 22 ≤ t * t ^ 22 := by gcongr; linarith
            _ ≤ (t ^ 20) ^ 2 := by rw [← pow_succ', ← pow_mul]; exact w064040 (by decide)
        _ ≤ L ^ 2 * J := by gcongr
    exact (add_le_add h1 (h2.trans h3)).trans_eq (by ring)
  have hM : ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [w957093]
    calc _ ≤ ∑ x : σ × Fin 2, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ 2 := by exact_mod_cast x.2.isLt
            linarith only [this, w579674]
          have hzx := h.num.sizes _ (hz x.1).1
          have hκ25 : S.κ ≤ 2 / 5 * L ^ 2 :=
            (h.num.w001460.2.1.trans h.num.w001460.2.2.2).trans (by nlinarith [sq_nonneg L])
          exact mul_le_mul (mul_le_mul hj hκ25 S.w963999
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : w340560 (Levels.expanded S J t) z a ≤ J ^ 3 / 2 := by
    have w836084 : L ≤ 2 * t ^ 51 := by
      have : L ≤ t ^ 51 + 1 := by rw [w842274, h.num.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
      linarith [one_le_pow₀ (n := 51) w038255]
    have h100 : 1 + 100 / t ≤ 2 := by linarith [(div_le_one (by linarith)).2 hsq]
    have h1 : (1 + 100 / t) * ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α ≤
        (8 / 5 * t ^ 4) * (L ^ 2 * J) :=
      calc _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            (mul_le_mul_of_nonneg_left hM (by positivity)).trans
              (mul_le_mul_of_nonneg_right h100 (by positivity))
        _ = (8 / 5 * t ^ 4) * (L ^ 2 * J) := by ring
    have hw1 : h_lvl * w + 1 / t ≤ 2 * t ^ 4 := by
      have : h_lvl * w ≤ 1 * t ^ 3 := mul_le_mul h.hlvl.2 ha ha0 zero_le_one
      have : 1 / t ≤ 1 := (div_le_one (by linarith)).2 w038255
      have : t ^ 3 ≤ t ^ 4 := w064040 (by decide)
      have : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ w038255
      linarith
    have h2 : (h_lvl * w + 1 / t) * (L ^ 2 * J) ≤ (2 * t ^ 4) * (L ^ 2 * J) :=
      mul_le_mul_of_nonneg_right hw1 (by positivity)
    have hL2 : L ^ 2 ≤ 4 * (t ^ 51) ^ 2 := by nlinarith [S.lam.2]
    have ht0 : 0 ≤ t := by linarith
    have h3 : (8 / 5 * t ^ 4 + 2 * t ^ 4) * L ^ 2 ≤ J := by
      have ht4 : 0 ≤ 8 / 5 * t ^ 4 + 2 * t ^ 4 := by positivity
      calc (8 / 5 * t ^ 4 + 2 * t ^ 4) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 2 * t ^ 4) * (4 * (t ^ 51) ^ 2) :=
            mul_le_mul_of_nonneg_left hL2 ht4
        _ = (72 / 5) * (t ^ 4 * (t ^ 51) ^ 2) := by ring
        _ ≤ t ^ 3 * (t ^ 4 * (t ^ 51) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [pow_le_pow_left₀ (by norm_num) w579674 3]) (by positivity)
        _ = t ^ 109 := by ring
        _ ≤ J := (w064040 (by decide : 109 ≤ 123)).trans h.ht.height
    calc w340560 (Levels.expanded S J t) z a
        ≤ (8 / 5 * t ^ 4 + 2 * t ^ 4) * L ^ 2 * J := by
          have := add_le_add h1 h2
          linarith [hbound]
      _ ≤ J * J := mul_le_mul_of_nonneg_right h3 w632629.le
      _ ≤ J ^ 3 / 2 := by nlinarith [sq_nonneg J]
  have htr : 0 ≤ (Levels.expanded S J t).w675907 := Real.sqrt_nonneg _
  have hK'' : (Fintype.card (σ × Fin 2) : ℝ) + 1 ≤ t ^ 7 :=
    le_trans (by nlinarith only [w579674, hK']) (w064040 (by decide : 2 ≤ 7))
  have hclip := h.clip_row_dec ha' (Z := Z) w188411
  have hcl := w352097.w755830 w361177 ⌊t ^ 54⌋₊
  have hcl' : ⌊t ^ 54⌋₊ ≤ (Levels.expanded S J t).w128037 :=
    (Nat.floor_le_floor ((w064040 (by decide : 54 ≤ 59)).trans h.rank_bound_dec)).trans
      (le_max_right _ _)
  have hdeg := (d.w969329 w674138 ⌊t ^ 54⌋₊).trans hDy
  refine ⟨_, w674138.v311397 _, hcl, ⟨w674138.v311397 _, hcl.mono hcl', ?_⟩,
    hdeg.trans hbound, w260491 (Levels.expanded S J t) Z _ _ _ _ _ _ _ _ hclip ?_ le_rfl ?_⟩
  · refine hdeg.trans (hbound'.trans ?_)
    change J ^ 3 / 2 ≤ S.w710886
    rw [h.num.w710886]; linarith [pow_pos w632629 3]
  · rw [← Finset.sum_div]
    refine le_trans ?_ (w266498 w579674 ((w064040 (by omega)).trans w831488) ha0
      (by positivity) hK'' h.num.w262189 (w472331 _ w190203 w094685) w592256)
    linarith! only [htr]
  · rw [show (Levels.expanded S J t).η = J⁻¹ ^ 2 from h.num.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos w632629 2]

private theorem price_dec {u s : ℝ} {p : ℕ} (h₁ : 1 ≤ u) (hs : s ≤ 106 * u)
    (hpay : 512 * u * (512 * (Q : ℝ) ^ p) ≤ t ^ 3) :
    4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (512 * (Q : ℝ) ^ p) := by
  have ht := h.ht.pos
  have hq := h.q100
  have h₂ : 2 ≤ t := by linarith only [h.huge]
  have htail : (1 + s) / t ≤ 88 * u := by
    rw [div_le_iff₀ ht]
    calc _ ≤ 88 * u * 2 := by linarith only [hs, h₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by linarith only [h₁])
  rw [pow_succ' t 3, ← div_div, ← add_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hs, htail] :
    4 * s + (1 + s) / t ≤ 512 * u) (by positivity)).trans hpay

theorem supplyDec {e_small H_supply : ℝ}
    (he : (S.lam : ℝ) * (130 / t ^ 3) ≤ e_small)
    (hH : 3201 / t + 16 * h_lvl ≤ H_supply) :
    SupplyDec (Levels.frame S J t Q) e_small H_supply := by
  intro σ _ _ Z z a hz hcard hsum
  set K := Levels.frame S J t Q
  change 4 * Fintype.card σ ≤ 100 * Q ^ 11 at hcard
  have hc₄ : 4 * (Fintype.card σ : ℝ) ≤ 100 * (Q : ℝ) ^ 11 := by exact_mod_cast hcard
  change ∑ x, (a x : ℝ) ≤ 106 * (Q : ℝ) ^ 22 at hsum
  have ht := h.ht.one
  have hJ := h.ht.Jpos
  have hJ₁ := ht.trans h.ht.tJ
  have hq := h.q100
  have hc : (Fintype.card σ : ℝ) * 2 ≤ t := by
    linarith only [h.precision, hc₄, Nat.cast_nonneg (α := ℝ) (Fintype.card σ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) Q) 11]
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hs : s ≤ 106 * t ^ 2 := hsum.trans (mul_le_mul_of_nonneg_left (by
    rw [show (Q : ℝ) ^ 22 = ((Q : ℝ) ^ 11) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _) (by norm_num))
  have bound : (Fintype.card σ : ℝ) * 2 * s ≤ t ^ 3 / 2 := by
    have kc : (Fintype.card σ : ℝ) * 2 ≤ 100 * (Q : ℝ) ^ 11 := by
      linarith only [hc₄, Nat.cast_nonneg (α := ℝ) (Fintype.card σ)]
    calc _ ≤ (100 * (Q : ℝ) ^ 11) * (106 * (Q : ℝ) ^ 22) :=
          mul_le_mul kc hsum hs₀ (by positivity)
      _ = 10600 * (Q : ℝ) ^ 33 := by ring
      _ ≤ 1073741824 * (Q : ℝ) ^ 33 / 2 := by
          linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) Q) 33]
      _ ≤ t ^ 3 / 2 := div_le_div_of_nonneg_right h.prec (by norm_num)
  obtain ⟨y, fin, rnk, -, hDy, hrep⟩ := h.weighted_dec Z z a hz hc hs bound
  let L := (S.lam : ℝ)
  let X := L ^ 2 * J
  have hL : 0 ≤ L := S.lam.2
  have hX : 0 ≤ X := by unfold X; positivity
  have hM : K.w557612 z a ≤ 2 * X * s := by
    have hz' : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J :=
      fun α => ⟨S.w261875 _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
    have hκ : S.κ ≤ 2 / 5 * L ^ 2 :=
      (h.num.w001460.2.1.trans h.num.w001460.2.2.2).trans (by nlinarith [sq_nonneg L])
    calc _ ≤ 2 * J * (((2 : ℕ) : ℝ) * S.κ) * s := (w444176.w541863 K z a hz').2
      _ ≤ 2 * J * (2 * (2 / 5 * L ^ 2)) * s := by push_cast; gcongr
      _ = 8 / 5 * X * s := by unfold X; ring
      _ ≤ 2 * X * s := by gcongr; norm_num
  have hy : d.D y ≤ J ^ (37 / 20 : ℝ) := by
    refine hDy.trans ?_
    have hw : L ^ 2 * (1000 * t ^ 2) ≤ J ^ (17 / 20 : ℝ) := h.lam2
    have t2 : 4000 ≤ t ^ 2 := h.huge.trans (le_self_pow₀ ht (by decide))
    have hs100 : 100 ≤ t := by linarith only [h.huge]
    have he2 : 1 + 100 / t ≤ 2 := by linarith only [(div_le_one h.ht.pos).mpr hs100]
    have hh : (h_lvl * s + 1 / t) * X ≤ (107 * t ^ 2) * X := by
      have : h_lvl * s ≤ 1 * (106 * t ^ 2) := mul_le_mul h.hlvl.2 hs hs₀ zero_le_one
      have : 1 / t ≤ 1 := (div_le_one h.ht.pos).2 ht
      exact mul_le_mul_of_nonneg_right (by linarith only [this, ‹h_lvl * s ≤ 1 * (106 * t ^ 2)›, t2]) hX
    have hMs : K.w557612 z a ≤ 2 * X * (106 * t ^ 2) :=
      hM.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    calc (1 + 100 / t) * K.w557612 z a + (h_lvl * s + 1 / t) * X
        ≤ 2 * (2 * X * (106 * t ^ 2)) + (107 * t ^ 2) * X :=
          add_le_add ((mul_le_mul_of_nonneg_left hMs (by positivity)).trans
            (mul_le_mul_of_nonneg_right he2 (by positivity))) hh
      _ = (531 * t ^ 2) * X := by ring
      _ ≤ (1000 * t ^ 2) * X := mul_le_mul_of_nonneg_right (by linarith only [t2]) hX
      _ = (L ^ 2 * (1000 * t ^ 2)) * J := by unfold X; ring
      _ ≤ J ^ (17 / 20 : ℝ) * J := by gcongr
      _ = J ^ (37 / 20 : ℝ) := by rw [← Real.rpow_add_one hJ.ne']; norm_num
  have hbase : K.w113098 1 y := by
    refine ⟨fin, rnk.mono ?_, ?_⟩
    · rw [one_mul]; exact Nat.floor_le_floor (pow_le_pow_right₀ ht (by decide : 54 ≤ 60))
    · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
      rw [Nat.cast_one, one_mul, ← Real.rpow_two]
      exact hy.trans (Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num))
  have h100π : ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h100 : ((100 : ℕ) : ℝ) ≤ J ^ (1 / 6 : ℝ) := calc
      _ ≤ t := by norm_num; linarith only [h.huge]
      _ ≤ J ^ (1 / 20 : ℝ) := by simpa using h.pow_root (by decide : 1 ≤ 6)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num)
    refine (mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg hJ.le _)).trans_eq ?_
    rw [← Real.rpow_add hJ]; norm_num
  have hJ56 : J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6 := by
    rw [Nat.cast_one, one_mul]; exact pow_le_pow_right₀ hJ₁ (by decide)
  have row_of (e_out : ℝ) (herr : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ e_out) :
      K.w876224 Z a y e_out 100 1 :=
    ⟨hbase, w982958.w260491 S Z _ y _ _ _ _ _ _ hrep
      (by rw [← Finset.sum_div, ← mul_div_assoc]; exact herr) h100π hJ56⟩
  have row (p : ℕ) (err : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (512 * (Q : ℝ) ^ p)) :
      K.w876224 Z a y (K.rowRadius p) 100 1 := by
    refine row_of _ ?_
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (512 * (Q : ℝ) ^ p)) :=
          mul_le_mul_of_nonneg_left err hL
      _ = L / (Q : ℝ) ^ p / 512 := by ring
  refine ⟨y, ⟨rnk, hy⟩, row 11 (h.price_dec (one_le_pow₀ h.q1) hsum
    (by convert h.price_bound using 1; ring)), ?_⟩
  intro hsmall
  have herr_small : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ e_small := by
    have ht_pos := h.ht.pos
    have h4 : (1 + s) / t ≤ 2 := by
      rw [div_le_iff₀ ht_pos]; linarith only [hsmall, h.huge]
    have h130 : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 130 / t ^ 3 := by
      rw [pow_succ' t 3, ← div_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hsmall, h4]) (by positivity)
    exact (mul_le_mul_of_nonneg_left h130 hL).trans he
  refine ⟨row_of e_small herr_small,
    row 33 (h.price_dec (u := 1) le_rfl (by linarith) (by convert h.price_bound using 1; ring)), ?_⟩
  have hM' : K.w557612 z a ≤ 32 * X := by
    calc K.w557612 z a ≤ 2 * X * 16 := hM.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
      _ = 32 * X := by ring
  have hfine : (1 + 100 / t) * K.w557612 z a + (h_lvl * s + 1 / t) * X ≤
      K.w557612 z a + H_supply * X := by
    have h1 : 100 / t * K.w557612 z a ≤ (3200 / t) * X := by
      calc 100 / t * K.w557612 z a ≤ (100 / t) * (32 * X) :=
            mul_le_mul_of_nonneg_left hM' (by have := h.ht.pos; positivity)
        _ = (3200 / t) * X := by ring
    have h2 : (h_lvl * s + 1 / t) * X ≤ (16 * h_lvl + 1 / t) * X :=
      mul_le_mul_of_nonneg_right
        (by nlinarith only [hsmall, h.hlvl.1]) hX
    have h3 : (3201 / t + 16 * h_lvl) * X ≤ H_supply * X :=
      mul_le_mul_of_nonneg_right hH hX
    have eq3 : (3200 / t) * X + (16 * h_lvl + 1 / t) * X = (3201 / t + 16 * h_lvl) * X := by ring
    rw [add_mul, one_mul]
    linarith
  exact hDy.trans (hfine.trans_eq (by unfold X; change _ = _ + H_supply * (S.lam : ℝ) ^ 2 * J; ring))

end InitialSupply
end ParamsDec
end ErdosWoods.Three.Decoupled
