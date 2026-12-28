import Three.Levels.Powers
import P.M36788

/-!
# Transferring a row of interpolation nodes

A specialization of the proof in Project 11, P.M02979. Write u = J^(1/16).
The changed dimension allows kρ up to u^8 / 2 and the changed input height
is u^30. The height of the row stays below u^31 and the height of an
individual node stays below u^32. We use the actual parameter height 3J here,
instead of raising it to J^(30/16) before charging the node.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466 w403962.w982958
open w403962 w403962.w466854
open private w266498 from P.M02979

private lemma row_bound {k D c P L u : ℝ} (hu : 16 ≤ u) (w532320 : 0 ≤ k) (hk : 2*k ≤ u)
    (hD : D ≤ u ^ 30) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 8) (w262360 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 8) : k * D + c * P ^ 2 * L ≤ u ^ 31 := by
  have h1 : 2 * (k * D) ≤ u ^ 31 := calc
    _ = 2 * k * D := by ring
    _ ≤ 2 * k * u ^ 30 := by gcongr
    _ ≤ u * u ^ 30 := by gcongr
    _ = u ^ 31 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 26 := calc
    c * P ^ 2 * L ≤ u * (u ^ 8) ^ 2 * (2 * u * u ^ 8) := by gcongr
    _ = 2 * u ^ 26 := by ring
  have h3 : 4 * u ^ 30 ≤ u ^ 31 := by rw [pow_succ' u 30]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith only [h1,h2,h3,h4]

private lemma node_bound {T P h u : ℝ} (hu : 16 ≤ u) (hT : T ≤ u ^ 31)
    (h1 : 4 * (P ^ 2 * h) ≤ u ^ 32) : T + P ^ 2 * h ≤ u ^ 32 := by
  have hu0 : 0 ≤ u := by linarith
  have h2 : 2 * u ^ 31 ≤ u ^ 32 := by rw [pow_succ' u 31]; gcongr; linarith
  have h3 : u ^ 31 ≤ u ^ 31 := le_rfl
  linarith only [hT,h1,h2,h3,pow_nonneg hu0 32]

private lemma cost_bound {k P T η u : ℝ} (hu : 16 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 8) (hT : T ≤ u ^ 31) (hη : η = (u ^ 32)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 27) ≤ u ^ 80 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 71 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 32 ≤ 4 * P * u ^ 31 * u ^ 32 := by gcongr
      _ ≤ 4 * u ^ 8 * u ^ 31 * u ^ 32 := by gcongr
      _ = 4 * u ^ 71 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 27) ≤ 8 * u ^ 28 := calc
    2 * (k + 1) * (2 * u ^ 27) ≤ (4 * u) * (2 * u ^ 27) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 28 := by ring
  have h3 : 12 * u ^ 79 ≤ u ^ 80 := by rw [pow_succ' u 79]; gcongr; linarith
  have h4 : u ^ 71 ≤ u ^ 79 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 28 ≤ u ^ 79 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

theorem nodeStep :
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ}
        (S : w361980 d n) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    Budget S 40 J t → 20 ≤ t → 20 ≤ J → 2 * t ^ 6 ≤ J ^ (1 / 16 : ℝ) →
    12 * (t ^ 49)^2 ≤ J → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.w152852 y → w660772 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 6 → (H : ℝ) ≤ t ^ 6 → (ρ : ℝ) ≤ t ^ 43 →
    d.D y ≤ J ^ (30 / 16 : ℝ) → F.v732368 s → ht s ≤ 3 * J →
    F.w247197 S ≤ J ^ (31 / 16 : ℝ) ∧ d.D (F.v368323 s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ t ^ 49 ∧
      w660772 S (w626543 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v368323 s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5) := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S J t a e p m s hN w579674 hJ htu htp hn hαγ hL hy hR ha hI hk hH hρ
    hD hs w082701
  obtain ⟨w532320, w666504⟩ := hk
  have w632629 : (0 : ℝ) ≤ J := by linarith [hJ]
  have w038255 : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 16 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg w632629 _
  have w462571 (j : ℕ) : J ^ ((j : ℝ) / 16) = u ^ j := by
    rw [← Real.rpow_mul_natCast w632629]; ring_nf
  have w149917 : J = u ^ 16 := by rw [← w462571]; norm_num
  have w654578 (j : ℕ) (hj : j ≤ 6) : t ^ j ≤ u := (pow_le_pow_right₀ w038255 hj).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans htu)
  have w814052 : (16 : ℝ) ≤ u := by linarith [w654578 1 (by decide), pow_one t]
  have w513829 : u ≤ J := by rw [w149917]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := w666504.trans (w654578 6 (by norm_num))
  have w774246 : (H : ℝ) ≤ u := hH.trans (w654578 6 (by norm_num))
  have kp : (k : ℝ) * ρ ≤ t ^ 49 := calc
    _ ≤ t ^ 6 * t ^ 43 := by gcongr
    _ = _ := by rw [← pow_add]
  have kps : 2 * ((k : ℝ) * ρ) ≤ u ^ 8 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,←pow_mul u,show 8*2 = (16:ℕ) by decide,←w149917]
    exact (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) kp 2)
      (by positivity) (by norm_num)).trans htp
  have w615223 : (k : ℝ) * ρ ≤ u ^ 8 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans kps
  have h74 : J ^ (31 / 16 : ℝ) = u ^ 31 := by rw [← w462571]; norm_num
  have h32 : J ^ (30 / 16 : ℝ) = u ^ 30 := by rw [← w462571]; norm_num
  have hts' : ht s ≤ u ^ 18 := calc
    _ ≤ 3 * J := w082701
    _ = 3 * u ^ 16 := by rw [w149917]
    _ ≤ u ^ 2 * u ^ 16 := by
      exact mul_le_mul_of_nonneg_right ((by linarith : 3 ≤ u).trans
        (le_self_pow₀ (by linarith) (by decide))) (by positivity)
    _ = _ := by ring
  have hts30 : ht s ≤ u ^ 27 := hts'.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have w446516 : F.w247197 S ≤ u ^ 31 := by
    have h2k : 2 * (k : ℝ) ≤ u := (mul_le_mul_of_nonneg_left w666504 (by norm_num)).trans htu
    refine row_bound w814052 (by positivity) h2k ?_ (hN.w888671.trans (w654578 2 (by norm_num)))
      (by positivity) w615223 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← w462571]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h74 ▸ w446516, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 32 by rw [w149917]; ring]
    exact (w080960 F S s hy hs).2.2.2.trans (node_bound w814052 w446516 (by
      calc
        _ ≤ 4 * ((t^49)^2 * (3 * J)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (mul_le_mul_of_nonneg_left w082701 (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) kp 2) (by positivity))
        _ = (12*(t^49)^2) * J := by ring
        _ ≤ J * J := by gcongr
        _ = u ^ 32 := by rw [w149917]; ring))
  · exact_mod_cast kp
  have w269587 : u ^ 160 ≤ S.w475238 :=
      by rw [show u ^ 160 = J ^ 10 by rw [w149917]; ring]; exact hN.w475238
  have w551070 : 16 * u ≤ u ^ 160 := calc
    16 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 160 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.w475238 ∧ 2 * H < S.w475238 := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.w475238 by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.w475238 by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 27 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 32)⁻¹ := by rw [hN.η, w149917, inv_pow, ← pow_mul]
  refine w260491 S _ _ _ _ _ _ _ _ _
    (w692270 F S s a e p m _ hn hαγ hL hy hR hI w532320 hp hs hT).1 ?_ le_rfl ?_
  ·
    refine w266498 (Nat.one_le_cast.mpr w532320) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 8 ≤ u ^ 9 := by rw [pow_succ' u 8]; gcongr; linarith
      have : u ^ 9 ≤ u ^ 32 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.w249695 k _ (hku.trans w513829) (by positivity)
        (ha.trans ((w654578 3 (by norm_num)).trans w513829))).2
      have w749115 := (w892518 n S.κ _ _ S.w963999 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.w001460
      have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg w143865 (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 80 by rw [w149917]; ring]
    linarith [cost_bound w814052 hku (by positivity) w615223 w446516 hη]

end ErdosWoods.Three.Levels
