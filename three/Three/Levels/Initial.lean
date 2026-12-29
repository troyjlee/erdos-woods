import Three.Decoupled.Supply
import Three.Levels.Weighted
import Three.Levels.Weights
import Three.Levels.Supply
import P.M29632

/-!
# Initial rows with split height costs

Length-two version of P.M29632, with separate height bounds on the
full weight range and on rows of mass at most 106. No numerical
hypothesis on S.w199728 beyond the level specification is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

namespace Parameters
variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ} (h : Parameters S J t Q)


open private w444176.w541863 from P.M29632

include h

/-- The last mesh point costs almost one height unit, rather than two. -/
theorem grid_upper {z : ℝ} (hz : z ∈ S.sizes) : z ≤ 1001 / 1000 * J := by
  rw [h.sizes] at hz
  have j := h.ht.Jpos
  have small : 10000 * t^2 ≤ J := calc
    _ ≤ t^2 * t^2 := by gcongr; nlinarith only [h.huge]
    _ = t^4 := by ring
    _ ≤ J := (pow_le_pow_right₀ h.ht.one (by decide : 4 ≤ 99)).trans h.ht.height
  have h2 : 10000 ≤ (Q:ℝ)^2 := by nlinarith only [h.q100]
  have h12 : 10000 ≤ (Q:ℝ)^12 := h2.trans (pow_le_pow_right₀ h.q1 (by decide))
  have h11 : 10000 ≤ (Q:ℝ)^11 := h2.trans (pow_le_pow_right₀ h.q1 (by decide))
  have a := div_le_div_of_nonneg_left j.le (by norm_num) h12
  have b := div_le_div_of_nonneg_left j.le (by norm_num) h11
  simp only [w799146, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
  rcases hz with rfl | ⟨i, hi, rfl⟩
  · linarith only [small,j]
  have step : (i:ℝ) * (J/(Q:ℝ)^11) ≤ J + J/(Q:ℝ)^11 := by
    have le : (i:ℝ) ≤ (Q:ℝ)^11+1 := by exact_mod_cast (show i ≤ Q^11+1 by omega)
    refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ J/(Q:ℝ)^11)).trans_eq ?_
    rw [add_mul,mul_div_cancel₀ _ (by positivity),one_mul]
  unfold w227886
  linarith only [step,small,a,b,j]

/-- A single lift supplies both the coarse row and the tighter row used
in the two-scale comparison. Its height loss depends on the actual mass. -/
theorem supplyRowsMass (hlarge : 65536 ≤ Q) :
    let K := frame S J t Q
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
    (a : σ × Fin 2 → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
    4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
    ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 ∧
      (∑ x, (a x : ℝ) ≤ 106 →
        K.w876224 Z a y (K.rowRadius 33) 100 1 ∧
        d.D y ≤ K.w557612 z a + K.w717789 10 * K.w014017 * K.J) ∧
      (∑ x, (a x : ℝ) ≤ 16 →
        K.w876224 Z a y (K.w014017 * (708/100/t^3) * max 1 (∑ x, (a x : ℝ))) 100 1 ∧
        d.D y ≤ K.w557612 z a + (66/t) * K.w014017 ^ 2 * K.J) := by
  dsimp only
  intro σ _ _ Z z a hz hcard hsum
  set K := frame S J t Q
  change 4 * Fintype.card σ ≤ 100 * Q ^ 11 at hcard
  have hc₄ : 4 * (Fintype.card σ : ℝ) ≤ 100*(Q:ℝ)^11 := by exact_mod_cast hcard
  change ∑ x, (a x : ℝ) ≤ 106 * (Q : ℝ)^22 at hsum
  have ht := h.ht.one
  have hJ := h.ht.Jpos
  have hJ₁ := ht.trans h.ht.tJ
  have hq := h.q100
  have hc : (Fintype.card σ : ℝ) * 2 ≤ t := by
    linarith only [h.precision,hc₄,Nat.cast_nonneg (α := ℝ) (Fintype.card σ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) Q) 11]
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hs : s ≤ 106*t^2 := h.space hsum
  have bound : (Fintype.card σ : ℝ) * 2 * s ≤ t^3 / 2 := by
    have kc : (Fintype.card σ : ℝ) * 2 ≤ 100 * (Q:ℝ)^11 := by
      linarith only [hc₄,Nat.cast_nonneg (α := ℝ) (Fintype.card σ)]
    calc
      _ ≤ (100 * (Q:ℝ)^11) * (106 * (Q:ℝ)^22) := mul_le_mul kc hsum hs₀ (by positivity)
      _ = 10600 * (Q:ℝ)^33 := by ring
      _ ≤ 258474853 * (Q:ℝ)^33 / 2 := by
        linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) Q) 33]
      _ ≤ t^3 / 2 := div_le_div_of_nonneg_right h.prec (by norm_num)
  obtain ⟨y,fin,rnk,-,hD,hrep⟩ :=
    weighted S Z z 0 a h.num h.ht hz (Real.rpow_nonneg hJ.le _) hc hs bound
  let L := (S.lam:ℝ)
  let X := L^2 * J
  have hL : 0 ≤ L := S.lam.2
  have hX : 0 ≤ X := by unfold X; positivity
  have tight : K.w557612 z a ≤ (3751 * 1001 / 5000000) * X * s := by
    have hz' : ∀ α, 0 ≤ z α ∧ z α ≤ 1001 / 1000 * J :=
      fun α => ⟨S.w261875 _ (hz α).1, h.grid_upper (hz α).1⟩
    have hκ : S.κ ≤ 3751 / 10000 * L ^ 2 := h.num.w001460.2.1.trans h.num.tight.2
    calc
      _ ≤ 1001 / 1000 * J * (((2:ℕ):ℝ) * S.κ) * s := (w444176.w541863 K z a hz').2
      _ ≤ 1001 / 1000 * J * (2 * (3751 / 10000 * L ^ 2)) * s := by push_cast; gcongr
      _ = 3751 * 1001 / 5000000 * X * s := by unfold X; ring
  have hM : K.w557612 z a ≤ 2 * X * s := by
    refine tight.trans ?_
    gcongr; norm_num
  have hy : d.D y ≤ J ^ (30/16 : ℝ) :=
    hD.trans (h.coarse hs (hM.trans (mul_le_mul_of_nonneg_left hs (by positivity))))
  have rowAt (e : ℝ) (err : L * (7071/1000*s/t^3+(1+s)/t^4) ≤ e) :
      K.w876224 Z a y e 100 1 := by
    refine ⟨⟨fin, rnk.mono ?_, ?_⟩, ?_⟩
    · rw [one_mul]
      exact Nat.floor_le_floor (pow_le_pow_right₀ ht (by decide : 43 ≤ 49))
    · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
      rw [Nat.cast_one, one_mul, ← Real.rpow_two]
      exact hy.trans (Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num))
    · refine w982958.w260491 S Z _ y _ _ _ _ _ _ hrep ?_ ?_ ?_
      · rw [← Finset.sum_div, ← mul_div_assoc]
        exact err
      · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
        have h100 : ((100:ℕ):ℝ) ≤ J ^ (1 / 6 : ℝ) := calc
          _ ≤ t := by norm_num; linarith only [h.huge]
          _ ≤ J ^ (1/16:ℝ) := by simpa using h.pow_root (by decide : 1 ≤ 6)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num)
        refine (mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg hJ.le _)).trans_eq ?_
        rw [← Real.rpow_add hJ]; norm_num
      · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
        rw [Nat.cast_one, one_mul]
        exact pow_le_pow_right₀ hJ₁ (by decide)
  have row (p : ℕ) (err : 8*s/t^3+(1+s)/t^4 ≤ 1/(512*(Q:ℝ)^p)) :
      K.w876224 Z a y (K.rowRadius p) 100 1 := by
    apply rowAt
    have ht0 := h.ht.pos
    have e : 7071/1000*s/t^3+(1+s)/t^4 ≤ 1/(512*(Q:ℝ)^p) := by
      refine le_trans (add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show (7071:ℝ)/1000 ≤ 8 by norm_num) hs₀) (by positivity)) _) err
    exact (mul_le_mul_of_nonneg_left e hL).trans_eq
      (show L * (1/(512*(Q:ℝ)^p)) = L/(Q:ℝ)^p/512 by ring)
  refine ⟨y, ⟨rnk,hy⟩,row 11 (h.error hsum),?_,?_⟩
  · intro hsmall
    refine ⟨row 33 (h.small_error hsmall),?_⟩
    have hM' : K.w557612 z a ≤ 212 * X := calc
      _ ≤ 2 * X * 106 := hM.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
      _ = 212 * X := by ring
    calc
      d.D y ≤ K.w557612 z a + X / (Q:ℝ)^10 := hD.trans (h.fine hlarge hsmall hX hM')
      _ = K.w557612 z a + L / (Q:ℝ)^10 * L * J := by unfold X; ring
  · intro hsmall
    change s ≤ 16 at hsmall
    have ht0 := h.ht.pos
    constructor
    · apply rowAt
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hL
      have tail : (1+s)/t ≤ 9/1000 := by
        rw [div_le_iff₀ ht0]
        linarith only [hsmall,h.huge]
      rw [pow_succ' t 3, ← div_div, ← add_div]
      conv_rhs => rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      change 7071/1000*s + (1+s)/t ≤ (708:ℝ)/100 * max 1 s
      linarith only [tail, le_max_left (1 : ℝ) s, le_max_right (1 : ℝ) s]
    · have hM' := tight.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
      refine hD.trans ?_
      change (1 + 4 / t) * K.w557612 z a + (1+s)*X/t ≤
        K.w557612 z a + (66/t) * L^2 * J
      rw [show (66/t) * L^2 * J = (66/t) * X by unfold X;ring]
      have hs' := mul_le_mul_of_nonneg_right hsmall hX
      field_simp
      linarith only [hM',hs',hX]

theorem supplyRows (hlarge : 65536 ≤ Q) :
    let K := frame S J t Q
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
    (a : σ × Fin 2 → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
    4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
    ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 ∧
      (∑ x, (a x : ℝ) ≤ 106 →
        K.w876224 Z a y (K.rowRadius 33) 100 1 ∧
        d.D y ≤ K.w557612 z a + K.w717789 10 * K.w014017 * K.J) ∧
      (∑ x, (a x : ℝ) ≤ 16 →
        K.w876224 Z a y (K.w014017 * (130 / t^3)) 100 1 ∧
        d.D y ≤ K.w557612 z a + (66/t) * K.w014017 ^ 2 * K.J) := by
  dsimp only
  intro σ _ _ Z z a hz hc ha
  obtain ⟨y,good,row,small,fine⟩ := h.supplyRowsMass hlarge Z z a hz hc ha
  refine ⟨y,good,row,small,fun hs => ?_⟩
  obtain ⟨⟨hr,B,hB,hf⟩,fee⟩ := fine hs
  refine ⟨⟨hr,B,hB,fun P hp hP E hE => (hf P hp hP E hE).trans ?_⟩,fee⟩
  rw [mul_assoc, div_mul_eq_mul_div]
  have ht := h.ht.pos
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by linarith only [max_le (by norm_num : (1:ℝ) ≤ 16) hs]) (by positivity))
    S.lam.2

theorem supplyMass (hlarge : 65536 ≤ Q) {H : ℝ} (hH : 66/t ≤ H) :
    Decoupled.SupplyMass (frame S J t Q) ((S.lam : ℝ) * (708/100/t^3)) H := by
  intro σ _ _ Z z a hz hc ha
  obtain ⟨y, good, row, small, fine⟩ := h.supplyRowsMass hlarge Z z a hz hc ha
  refine ⟨y, good, row, fun hs => ⟨(fine hs).1, (small (by linarith only [hs])).1, ?_⟩⟩
  refine (fine hs).2.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (sq_nonneg _)) h.ht.Jpos.le

theorem supply (hlarge : 65536 ≤ Q) : Supply (frame S J t Q) := by
  intro σ _ _ Z z a hz hc ha
  obtain ⟨y, good, row, small, _⟩ := h.supplyRows hlarge Z z a hz hc ha
  exact ⟨y, good, row, small⟩

theorem supplyDecShort (hlarge : 65536 ≤ Q) {H : ℝ} (hH : 66/t ≤ H) :
    Decoupled.SupplyDec (frame S J t Q) ((S.lam : ℝ) * (130/t^3)) H := by
  intro σ _ _ Z z a hz hc ha
  obtain ⟨y, good, row, small, fine⟩ := h.supplyRows hlarge Z z a hz hc ha
  refine ⟨y, good, row, fun hs => ⟨(fine hs).1, (small (by linarith only [hs])).1, ?_⟩⟩
  refine (fine hs).2.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (sq_nonneg _)) h.ht.Jpos.le

theorem supplyDecTight (hlarge : 65536 ≤ Q) {H : ℝ} (hH : 2418/t ≤ H) :
    Decoupled.SupplyDec (frame S J t Q) ((S.lam : ℝ) * (130/t^3)) H :=
  h.supplyDecShort hlarge ((div_le_div_of_nonneg_right (by norm_num) h.ht.pos.le).trans hH)

theorem supplyDec (hlarge : 65536 ≤ Q) {H : ℝ} (hH : 3217/t ≤ H) :
    Decoupled.SupplyDec (frame S J t Q) ((S.lam : ℝ) * (130/t^3)) H :=
  h.supplyDecTight hlarge ((div_le_div_of_nonneg_right (by norm_num) h.ht.pos.le).trans hH)

end Parameters

end ErdosWoods.Three.Levels
