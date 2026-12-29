import Three.Levels.Clipped
import Three.Levels.Entropy
import Three.Levels.Frame
import P.M81101

/-!
# A weighted elementary lift at length two

This is the second conclusion of P.M81101, adapted from P.M87778.
The pre-clipping rank is bounded by t^48, the final rank by t^43.
The rank budget is J^(20/40) t^6
for the unshifted and shifted rows alike.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

open w403962.w982958
open private w547209 w957093 w603958 w266498 from P.M87778

private theorem joint_error {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (7071/1000 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (htr : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (7071/1000 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have adj : e - L * (3071/1000 / t ^ 3) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
    exact sub_le_iff_le_add.mpr (he.trans_eq (by ring))
  have base := w266498 ht hL hs hK0 hK adj hf htr
  calc
    _ = (s * (e - L * (3071/1000 / t ^ 3) + f) + K * (2 + tr)) + s * (L * (3071/1000 / t ^ 3)) := by ring
    _ ≤ _ := add_le_add_left base _
    _ = _ := by ring


/-- Bound the product of the support size and the total mass directly.
This avoids rounding the weight and the number of rows up to powers of t separately. -/
private theorem supportRank {K ρ b : ℕ} {t w : ℝ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t)
    (hw : 0 ≤ w) (hKw : (K : ℝ) * w ≤ t ^ 3 / 2)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈w * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 8) := by
  have ht0 : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ w * (ρ : ℝ))
  have h7 : t ^ 2 ≤ t ^ (b + 8) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈w * ρ⌉₊ + 1) ≤ K * (w * (ρ : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = (K * w) * ρ + 2 * K := by ring
    _ ≤ t^3/2 * t^(b+5) + 2*t := by gcongr
    _ = t ^ (b + 8)/2 + 2 * t := by ring
    _ ≤ t ^ (b + 8) := by nlinarith only [h7,ht]

theorem rank_bound {J t : ℝ} (h : Residue.Sonata J t) :
    t ^ 48 ≤ J ^ (20 / 40 : ℝ) * t^6 := by
  refine le_trans ?_ (le_mul_of_one_le_right (Real.rpow_nonneg h.Jpos.le _) (one_le_pow₀ h.one))
  have ht := h.pos
  apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ) ≠ 0) (Real.rpow_nonneg h.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.Jpos.le, show (20/40:ℝ) * (40:ℕ) = (↑(20:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.height 20)
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ h.one (by decide)

private lemma row_fee {t L J w967804 s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (w513829 : 0 ≤ J)
    (w073567 : w967804 ≤ L ^ 2 * J / t) (hs0 : 0 ≤ s) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J * t^12) :
    w967804 * s + K * (2 * c * R ^ 2) ≤ (1+s)*(L ^ 2 * J) / t := by
  have w846707 : 0 < t := by linarith
  have h1 : w967804 * s ≤ L ^ 2 * J / t * s :=
    mul_le_mul_of_nonneg_right w073567 hs0
  have hcR : c * R ^ 2 ≤ t ^ 14 * J := by
    refine le_trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))) ?_
    exact le_of_eq (by ring)
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 21 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 14 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 14 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 21 * J := by ring
  have h3 : 2 * t ^ 21 * J ≤ L ^ 2 * J / t := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (2 * t ^ 22) * J := by ring
      _ ≤ (t ^ 20) ^ 2 * J := by
        apply mul_le_mul_of_nonneg_right _ w513829
        calc
          _ ≤ t * t ^ 22 := by gcongr; linarith
          _ ≤ _ := by
            rw [← pow_succ',←pow_mul]
            exact pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := by gcongr
  exact (add_le_add h1 (h2.trans h3)).trans_eq (by ring)

private lemma row_height {t L J M h s : ℝ} {b : ℕ} (ht : 20 ≤ t) (hs : s ≤ t ^ 3) (w767044 : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (w262360 : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (w513829 : (t ^ b) ^ 2 * t ^ 7 ≤ J) (w022844 : 400 ≤ J) :
    (1 + h) * M + (1+s)*(L ^ 2 * J) / t ≤ J ^ 3 / 2 := by
  have w038255 : 1 ≤ t := by linarith
  have w632629 : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : (1+s)*(L ^ 2 * J) / t ≤ 2 * t ^ 2 * L ^ 2 * J := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (2 * t ^ 3) * (L ^ 2 * J) := mul_le_mul_of_nonneg_right (by
        linarith only [hs,one_le_pow₀ w038255 (n:=3)]) (by positivity)
      _ = _ := by ring
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have w000344 : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have w404545 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ w038255 (by decide)
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 2 * t ^ 2) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 2 * t ^ 2),
      mul_le_mul_of_nonneg_left w404545 hB,
      mul_le_mul_of_nonneg_left w000344 (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans w513829) w632629
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + 2 * t ^ 2 * L ^ 2 * J =
      (8 / 5 * t ^ 4 + 2 * t ^ 2) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

theorem weighted (S : w361980 d 2) {σ : Type} [Fintype σ] [DecidableEq σ]
    {J t : ℝ} (Z : σ → w226370) (z : σ → ℝ) (π : ℝ) (a : σ × Fin 2 → ℝ≥0)
    (hN : Budget S 40 J t) (ht : Residue.Sonata J t)
    (hz : ∀ α, z α ∈ S.sizes ∧ w301791 (Z α) (z α) π) (hπ : π ≤ J ^ (-1 / 2 : ℝ))
    (hcard : (Fintype.card σ : ℝ) * 2 ≤ t) (ha' : ∑ x, (a x : ℝ) ≤ 106*t ^ 2)
    (hcost : (Fintype.card σ : ℝ) * 2 * ∑ x, (a x : ℝ) ≤ t ^ 3 / 2) :
    ∃ y, A.w152852 y ∧ w904492.w327685 y ⌊t ^ 43⌋₊ ∧ (expanded S J t).w623600 y ∧
      d.D y ≤ (1 + 4 / t) * ∑ α,
          v296260 2 S.κ (fun j => a (α, j)) * z α +
            (1 + ∑ x, (a x : ℝ)) * ((S.lam : ℝ) ^ 2 * J) / t ∧
      w660772 S Z a y (S.lam * (7071/1000 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5) := by
  have ha : ∑ x, (a x : ℝ) ≤ t ^ 3 := ha'.trans (by
    rw [show t ^ 3 = t * t ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) ht.huge) (sq_nonneg _))
  have w579674 : 20 ≤ t := le_trans (by norm_num) ht.huge
  obtain ⟨-, w472331⟩ := trace_entropy S hN ht (le_trans (by norm_num) ht.huge)
  have w038255 := ht.one
  have w064040 {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ w038255 h
  have w022844 : 400 ≤ J := (le_trans (by norm_num) ht.huge).trans ht.tJ
  have w632629 := ht.Jpos
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK' : (Fintype.card (σ × Fin 2) : ℝ) ≤ t := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK := hK'.trans (le_self_pow₀ w038255 (show 7 ≠ 0 by decide))
  set L : ℝ := (S.lam : ℝ) with w842274
  have w831488 : t ^ 40 ≤ L := by rw [w842274, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ 40 + 1 := by
    rw [w842274, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  let w := ∑ x, (a x : ℝ)
  have hr (x) : ⌈(a x : ℝ) * S.w854715⌉₊ + 1 ≤ ⌈w * (S.w854715 : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ w :=
      Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)
    gcongr
  have hKr := supportRank w579674 hK' ha0 (by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcost) hN.w854715
  have w907243 : Fintype.card (σ × Fin 2) * (⌈w * (S.w854715 : ℝ)⌉₊ + 1) ≤
      (expanded S J t).w128037 :=
    (Nat.le_floor (hKr.trans (rank_bound ht))).trans (le_max_right _ _)
  have hJ1 : 1 ≤ J := ht.one.trans ht.tJ
  have hR : ((expanded S J t).w128037 : ℝ) ≤ J ^ (20 / 40 : ℝ) * t^6 := by
    unfold expanded
    dsimp only
    rw [hN.w128037, max_eq_right]
    · exact Nat.floor_le (by positivity)
    · exact Nat.floor_le_floor ((Real.rpow_le_rpow_of_exponent_le hJ1
        (show (1/4:ℝ) ≤ 20/40 by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht.one)))
  have w037866 : ((expanded S J t).w128037 : ℝ) ^ 2 ≤ J * t^12 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2).trans ?_
    rw [mul_pow, ←Real.rpow_mul_natCast w632629.le, ←pow_mul,
      show (20/40:ℝ)*(2:ℕ) = 1 by norm_num,Real.rpow_one]
  have w592256 : (expanded S J t).w675907 ≤ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    change 8 * ((expanded S J t).w128037 : ℝ) * S.η ≤ _
    have hRJ : ((expanded S J t).w128037 : ℝ) ≤ J := by
      apply le_of_pow_le_pow_left₀ two_ne_zero w632629.le
      exact w037866.trans ((mul_le_mul_of_nonneg_left
        ((w064040 (by decide : 12 ≤ 99)).trans ht.height) w632629.le).trans_eq (sq J).symm)
    rw [hN.η,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [hRJ,le_self_pow₀ hJ1 two_ne_zero,hJ1]
  obtain ⟨w914423, w216166⟩ := w547209 (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg w632629.le _)
  have w190203 : 0 ≤ S.w954447 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.w954447.1, le_max_right π 0, Real.rpow_nonneg w632629.le (-1 / 3 : ℝ)]
  have w094685 : S.w954447 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.w954447.2]
  obtain ⟨y, w674138, w361177, hD, w188411⟩ := w458137 (expanded S J t) Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr w907243 (w094685.trans w216166)
  have hsq : 4 ≤ t := le_trans (by norm_num) ht.huge
  have hbound : w340560 (expanded S J t) z a ≤
      (1 + 4 / t) * ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α + (1+w) * (L ^ 2 * J) / t := by
    rw [w603958, show (expanded S J t).w355152 = 4 / t from hN.w355152, add_assoc]
    refine add_le_add le_rfl ?_
    exact row_fee w579674 ((w064040 (by decide : 20 ≤ 40)).trans w831488) w632629.le hN.w192396.2 ha0
      (Nat.cast_nonneg _) hK hN.w888671 w037866
  have hM : ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [w957093]
    calc _ ≤ ∑ x : σ × Fin 2, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ 2 := by exact_mod_cast x.2.isLt
            linarith only [this, w579674]
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.w001460.2.1.trans hN.w001460.2.2.2) S.w963999
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : w340560 (expanded S J t) z a ≤ J ^ 3 / 2 := by
    have w836084 : L ≤ 2 * t ^ 40 := by linarith [one_le_pow₀ (n := 40) w038255]
    have w531709 : (t ^ 40) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (w064040 (by decide : 40*2 + 7 ≤ 99)).trans ht.height
    exact hbound.trans (row_height w579674 ha (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) w836084 w531709 w022844)
  have htr : 0 ≤ (expanded S J t).w675907 := Real.sqrt_nonneg _
  have hK'' : (Fintype.card (σ × Fin 2) : ℝ) + 1 ≤ t^7 := by
    refine le_trans ?_ (w064040 (by decide : 2 ≤ 7))
    nlinarith only [w579674, hK']
  have hclip := clip_row hN (le_trans (by norm_num) ht.huge) ha' (Z:=Z) w188411
  have hcl := w352097.w755830 w361177 ⌊t^43⌋₊
  have hcl' : ⌊t^43⌋₊ ≤ (expanded S J t).w128037 :=
    (Nat.floor_le_floor ((w064040 (by decide : 43 ≤ 48)).trans (rank_bound ht))).trans (le_max_right _ _)
  have hdeg := (d.w969329 w674138 ⌊t^43⌋₊).trans hD
  refine ⟨_, w674138.v311397 _, hcl, ⟨w674138.v311397 _, hcl.mono hcl', ?_⟩,
    hdeg.trans hbound, w260491 (expanded S J t) Z _ _ _ _ _ _ _ _ hclip ?_ le_rfl ?_⟩
  · refine hdeg.trans (hbound'.trans ?_)
    change J ^ 3 / 2 ≤ S.w710886
    rw [hN.w710886]; linarith [pow_pos w632629 3]
  · rw [← Finset.sum_div]
    refine le_trans ?_ (joint_error w579674 ((w064040 (by omega)).trans w831488) ha0
      (by positivity) hK'' hN.w262189 (w472331 _ w190203 w094685) w592256)
    linarith! only [htr]
  · rw [show (expanded S J t).η = (J⁻¹)^2 from hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos w632629 2]

end ErdosWoods.Three.Levels
