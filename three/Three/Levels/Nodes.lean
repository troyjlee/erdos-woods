import Three.Levels.Powers
import P.M36788

/-!
# Transferring a row of interpolation nodes

A specialization of the proof in Project 11, P.M02979. Write u = J^(1/20).
The changed dimension allows kρ up to u^9 / 2 and the changed input height
is u^34. The height of the row stays below u^35 and the height of an
individual node stays below u^40. We use the actual parameter height 3J here,
instead of raising it to J^(34/20) before charging the node.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466 w403962.w982958
open w403962 w403962.w466854
open private w309428 w266498 from P.M02979

private lemma row_bound {k D c P L u : ℝ} (hu : 20 ≤ u) (w532320 : 0 ≤ k) (hk : 2*k ≤ u)
    (hD : D ≤ u ^ 34) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 9) (w262360 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 9) : k * D + c * P ^ 2 * L ≤ u ^ 35 := by
  have h1 : 2 * (k * D) ≤ u ^ 35 := calc
    _ = 2 * k * D := by ring
    _ ≤ 2 * k * u ^ 34 := by gcongr
    _ ≤ u * u ^ 34 := by gcongr
    _ = u ^ 35 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 29 := calc
    c * P ^ 2 * L ≤ u * (u ^ 9) ^ 2 * (2 * u * u ^ 9) := by gcongr
    _ = 2 * u ^ 29 := by ring
  have h3 : 4 * u ^ 34 ≤ u ^ 35 := by rw [pow_succ' u 34]; gcongr; linarith
  have h4 : u ^ 29 ≤ u ^ 34 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith only [h1,h2,h3,h4]

private lemma node_bound {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 35)
    (hP0 : 0 ≤ P) (hP : 2 * P ≤ u ^ 9) (hh : h ≤ u ^ 22) : T + P ^ 2 * h ≤ u ^ 40 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * (P ^ 2 * h) ≤ u ^ 40 := calc
    _ = (2 * P) ^ 2 * h := by ring
    _ ≤ (2 * P) ^ 2 * u ^ 22 := by gcongr
    _ ≤ (u ^ 9) ^ 2 * u ^ 22 := by gcongr
    _ = u ^ 40 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 35 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith only [hT,h1,h2,h3,pow_nonneg hu0 40]

private lemma cost_bound {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 9) (hT : T ≤ u ^ 35) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 33) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 84 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 35 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 9 * u ^ 35 * u ^ 40 := by gcongr
      _ = 4 * u ^ 84 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 33) ≤ 8 * u ^ 34 := calc
    2 * (k + 1) * (2 * u ^ 33) ≤ (4 * u) * (2 * u ^ 33) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 34 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 84 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 34 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

theorem nodeStep :
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ}
        (S : w361980 d n) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    Budget S 51 J t → 20 ≤ t → 20 ≤ J → 2 * t ^ 7 ≤ J ^ (1 / 20 : ℝ) →
    t ^ 69 ≤ J ^ (9 / 20 : ℝ) → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.w152852 y → w660772 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 7 → (H : ℝ) ≤ t ^ 7 → (ρ : ℝ) ≤ t ^ 60 →
    d.D y ≤ J ^ (34 / 20 : ℝ) → F.v732368 s → ht s ≤ 3 * J →
    F.w247197 S ≤ J ^ (7 / 4 : ℝ) ∧ d.D (F.v368323 s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ t ^ 67 ∧
      w660772 S (w626543 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v368323 s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5) := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S J t a e p m s hN w579674 hJ htu htp hn hαγ hL hy hR ha hI hk hH hρ
    hD hs w082701
  obtain ⟨w532320, w666504⟩ := hk
  have w632629 : (0 : ℝ) ≤ J := by linarith [hJ]
  have w038255 : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg w632629 _
  have w462571 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := w309428 w632629 j
  have w149917 : J = u ^ 20 := by rw [← w462571]; norm_num
  have w654578 (j : ℕ) (hj : j ≤ 7) : t ^ j ≤ u := (pow_le_pow_right₀ w038255 hj).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans htu)
  have w814052 : (20 : ℝ) ≤ u := by linarith [w654578 1 (by decide), pow_one t]
  have w513829 : u ≤ J := by rw [w149917]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := w666504.trans (w654578 7 (by norm_num))
  have w774246 : (H : ℝ) ≤ u := hH.trans (w654578 7 (by norm_num))
  have kp : (k : ℝ) * ρ ≤ t ^ 67 := calc
    _ ≤ t ^ 7 * t ^ 60 := by gcongr
    _ = _ := by rw [← pow_add]
  have kps : 2 * ((k : ℝ) * ρ) ≤ u ^ 9 := calc
    _ ≤ t * t ^ 67 := mul_le_mul (by linarith only [w579674]) kp (by positivity) (by positivity)
    _ ≤ t ^ 69 := by rw [← pow_succ']; exact pow_le_pow_right₀ w038255 (by decide)
    _ ≤ J ^ (9 / 20 : ℝ) := htp
    _ = u ^ 9 := by rw [← w462571]; norm_num
  have w615223 : (k : ℝ) * ρ ≤ u ^ 9 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans kps
  have h74 : J ^ (7 / 4 : ℝ) = u ^ 35 := by rw [← w462571]; norm_num
  have h32 : J ^ (34 / 20 : ℝ) = u ^ 34 := by rw [← w462571]; norm_num
  have hts' : ht s ≤ u ^ 22 := calc
    _ ≤ 3 * J := w082701
    _ = 3 * u ^ 20 := by rw [w149917]
    _ ≤ u ^ 2 * u ^ 20 := by
      exact mul_le_mul_of_nonneg_right ((by linarith : 3 ≤ u).trans
        (le_self_pow₀ (by linarith) (by decide))) (by positivity)
    _ = _ := by ring
  have hts30 : ht s ≤ u ^ 33 := hts'.trans (pow_le_pow_right₀ (by linarith) (by decide))
  have w446516 : F.w247197 S ≤ u ^ 35 := by
    have h2k : 2 * (k : ℝ) ≤ u := (mul_le_mul_of_nonneg_left w666504 (by norm_num)).trans htu
    refine row_bound w814052 (by positivity) h2k ?_ (hN.w888671.trans (w654578 2 (by norm_num)))
      (by positivity) w615223 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← w462571]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h74 ▸ w446516, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [w149917]; ring]
    exact (w080960 F S s hy hs).2.2.2.trans (node_bound w814052 w446516 (by positivity) kps hts')
  · exact_mod_cast kp
  have w269587 : u ^ 200 ≤ S.w475238 :=
      by rw [show u ^ 200 = J ^ 10 by rw [w149917]; ring]; exact hN.w475238
  have w551070 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.w475238 ∧ 2 * H < S.w475238 := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.w475238 by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.w475238 by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 33 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 33 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, w149917, inv_pow, ← pow_mul]
  refine w260491 S _ _ _ _ _ _ _ _ _
    (w692270 F S s a e p m _ hn hαγ hL hy hR hI w532320 hp hs hT).1 ?_ le_rfl ?_
  ·
    refine w266498 (Nat.one_le_cast.mpr w532320) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 9 ≤ u ^ 10 := by rw [pow_succ' u 9]; gcongr; linarith
      have : u ^ 10 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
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
    rw [show J ^ 5 = u ^ 100 by rw [w149917]; ring]
    linarith [cost_bound w814052 hku (by positivity) w615223 w446516 hη]

end ErdosWoods.Three.Levels
