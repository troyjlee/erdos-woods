import Three.Cutoff.GridSizes
import Three.Levels.Positive
import Three.Levels.Negative
import Three.Levels.Initial
import Three.Arithmetic.Level

/-! # The numerical frame and its three approximation properties -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Cutoff
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {K : w444176 d 2}
variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ}

open w439130.E w357961.w075803.w700974

theorem comparison (h : Levels.Parameters S J t Q) :
    S.w199728 * (Q:ℝ) * 32 ≤ (S.lam:ℝ)/(Q:ℝ)^42 := by
  have tq : 8*(Q:ℝ)^22 ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) h.ht.pos.le
    rw [mul_pow, ← pow_mul]
    norm_num
    exact h.prec
  have bound : 64 * (Q:ℝ)^44 ≤ t^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) tq _)
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num : (64:ℝ) ≤ 8^2) (by positivity)
  have bound := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.q1 (by decide : 43 ≤ 44)) (by norm_num : (0:ℝ) ≤ 64)).trans bound
  have cp := h.num.w199728.2
  have two : Real.sqrt (2 * ((2 : ℕ):ℝ)) = 2 := by
    rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
  rw [two] at cp
  have qpos : 0 < (Q:ℝ) := lt_of_lt_of_le zero_lt_one h.q1
  have tpos := h.ht.pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cp
    (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 32)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (S.lam:ℝ) by positivity))

structure Solution (K : w444176 d 2) : Prop where
  num : K.w919035
  supply : Levels.Supply K
  pos : K.w007501
  neg : K.w291762

theorem solutionSharp {C : ℕ} (hc : 306 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 100 ≤ Q) (h : 512*(Q:ℝ)^66 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  obtain ⟨S,p⟩ := parametersAt d (w403962.w233010.w619976.w196616 d) hc r hQ h
  have hn := p.valid (comparison p)
  exact ⟨A,d,Levels.frame S J t Q,⟨hn,p.supply,p.positive hn,p.negative hn⟩,rfl,rfl⟩

theorem solutionAt {C : ℕ} (hc : 306 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 100 ≤ Q) (h : 512*(Q:ℝ)^86 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  have q1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  exact solutionSharp hc r hQ ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ q1 (by decide : 66 ≤ 86)) (by norm_num : (0:ℝ) ≤ 512)).trans h)

theorem solution (r : Residue.Sizes J t) (hQ : 100 ≤ Q) (h : 512*(Q:ℝ)^86 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J :=
  solutionAt (by decide) r.toAt hQ h

#print axioms solution
end ErdosWoods.Three.Cutoff
