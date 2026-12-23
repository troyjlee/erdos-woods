import Three.Cutoff.GridSizes
import Three.Levels.Positive
import Three.Levels.Negative
import Three.Levels.Initial
import P.M14770
import P.M27266
import P.M55384
import P.M61322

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

theorem comparison (h : Levels.Parameters S J t Q) (hq : 1099511627776 ≤ Q) :
    S.w199728 * 792 * Real.sqrt Q ≤ (S.lam:ℝ)/(Q:ℝ)^22 := by
  have bound : 1584 * Real.sqrt (Q:ℝ) * (Q:ℝ)^22 ≤ t^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
    rw [←pow_mul t,show 2*6 = 3*4 by decide,pow_mul t]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.prec 4)
    rw [mul_pow, mul_pow, show (Real.sqrt (Q:ℝ))^6 = (Q:ℝ)^3 by
      rw [show (6:ℕ) = 2*3 by decide, pow_mul, Real.sq_sqrt (by positivity)],
      mul_pow (512:ℝ), ←pow_mul, mul_assoc, ←pow_add, ←pow_mul,
      show 34*4 = 1+(3+22*6) by decide,pow_add _ 1,pow_one,←mul_assoc]
    have hlarge : (1099511627776:ℝ) ≤ Q := by exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (by positivity)
  have cp := h.num.w199728.2
  have two : Real.sqrt (2 * ((2 : ℕ):ℝ)) = 2 := by
    rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
  rw [two] at cp
  have qpos : 0 < (Q:ℝ) := lt_of_lt_of_le zero_lt_one h.q1
  have tpos := h.ht.pos
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cp (by norm_num : (0:ℝ) ≤ 792))
    (Real.sqrt_nonneg (Q:ℝ))).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (S.lam:ℝ) by positivity))

structure Solution (K : w444176 d 2) : Prop where
  num : K.w919035
  supply : Levels.Supply K
  pos : K.w007501
  neg : K.w291762

theorem solutionSharp {C : ℕ} (hc : 149 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 1099511627776 ≤ Q) (h : 512*(Q:ℝ)^34 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  obtain ⟨S,p⟩ := parametersAt d (w403962.w233010.w619976.w196616 d) hc r (by omega) h
  have hn := p.valid hQ (comparison p hQ)
  exact ⟨A,d,Levels.frame S J t Q,⟨hn,p.supply (by omega),p.positive hn,p.negative hn⟩,rfl,rfl⟩

theorem solutionAt {C : ℕ} (hc : 149 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 1099511627776 ≤ Q) (h : 512*(Q:ℝ)^86 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  have q1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have q2 : (512:ℝ) ≤ (Q:ℝ)^2 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (by exact_mod_cast hQ : (1099511627776:ℝ) ≤ Q) 2)
  apply solutionSharp hc r hQ
  calc
    _ ≤ (Q:ℝ)^2 * (Q:ℝ)^34 := by gcongr
    _ ≤ 512*(Q:ℝ)^86 := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ q1 (by decide : 2+34 ≤ 86)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    _ ≤ _ := h

theorem solution (r : Residue.Sizes J t) (hQ : 1099511627776 ≤ Q) (h : 512*(Q:ℝ)^86 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J :=
  solutionAt (by decide) r.toAt hQ h

#print axioms solution
end ErdosWoods.Three.Cutoff
