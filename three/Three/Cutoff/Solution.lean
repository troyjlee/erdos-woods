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

theorem comparison (h : Levels.Parameters S J t Q) :
    S.w199728 * 792 * 256 ≤ (S.lam:ℝ)/(Q:ℝ)^22 := by
  have bound : 1584 * 256 * (Q:ℝ)^22 ≤ t^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.precision 2)
    rw [mul_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have cp := h.num.w199728.2
  have two : Real.sqrt (2 * ((2 : ℕ):ℝ)) = 2 := by
    rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
  rw [two] at cp
  have qpos : 0 < (Q:ℝ) := lt_of_lt_of_le zero_lt_one h.q1
  have tpos := h.ht.pos
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cp (by norm_num : (0:ℝ) ≤ 792))
    (by norm_num : (0:ℝ) ≤ 256)).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (S.lam:ℝ) by positivity))

structure Solution (K : w444176 d 2) : Prop where
  num : K.w919035
  supply : Levels.Supply K
  pos : K.w007501
  neg : K.w291762

theorem solutionScaled (r : Residue.Scaled J t)
    (hQ : 431359146674410236714672241392314090778194310760649159697657763987456 ≤ Q) (upper : Q ≤ 2^960) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  obtain ⟨S,p⟩ := parametersScaled d (w403962.w233010.w619976.w196616 d) r (by omega) h upper
  have hn := p.validBase (by omega) (comparison p)
  exact ⟨A,d,Levels.frame S J t Q,⟨Levels.withSaving hn (by change 2^228 ≤ Q; exact hQ),p.supply (by omega),p.positive hn,p.negative hn⟩,rfl,rfl⟩

theorem solutionExact {C : ℕ} (hc : 100 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 431359146674410236714672241392314090778194310760649159697657763987456 ≤ Q) (upper : Q ≤ 2^960) (h : 258474853*(Q:ℝ)^33 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  obtain ⟨S,p⟩ := parametersAt d (w403962.w233010.w619976.w196616 d) hc r (by omega) h upper
  have hn := p.validBase (by omega) (comparison p)
  exact ⟨A,d,Levels.frame S J t Q,⟨Levels.withSaving hn (by change 2^228 ≤ Q; exact hQ),p.supply (by omega),p.positive hn,p.negative hn⟩,rfl,rfl⟩

theorem solutionSharp {C : ℕ} (hc : 100 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 431359146674410236714672241392314090778194310760649159697657763987456 ≤ Q) (upper : Q ≤ 2^960) (h : 512*(Q:ℝ)^34 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  apply solutionExact hc r hQ upper
  refine le_trans ?_ h
  rw [pow_succ' _ 33, ←mul_assoc]
  have hl : (431359146674410236714672241392314090778194310760649159697657763987456:ℝ) ≤ Q := by exact_mod_cast hQ
  exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (pow_nonneg (Nat.cast_nonneg _) _)

theorem solutionAt {C : ℕ} (hc : 100 ≤ C) (r : Residue.SizesAt C J t)
    (hQ : 431359146674410236714672241392314090778194310760649159697657763987456 ≤ Q) (upper : Q ≤ 2^960) (h : 512*(Q:ℝ)^86 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J := by
  have q1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have q2 : (512:ℝ) ≤ (Q:ℝ)^2 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (by exact_mod_cast hQ : (431359146674410236714672241392314090778194310760649159697657763987456:ℝ) ≤ Q) 2)
  apply solutionSharp hc r hQ upper
  calc
    _ ≤ (Q:ℝ)^2 * (Q:ℝ)^34 := by gcongr
    _ ≤ 512*(Q:ℝ)^86 := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ q1 (by decide : 2+34 ≤ 86)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    _ ≤ _ := h

theorem solution (r : Residue.Sizes J t) (hQ : 431359146674410236714672241392314090778194310760649159697657763987456 ≤ Q) (upper : Q ≤ 2^960) (h : 512*(Q:ℝ)^86 ≤ t^3) :
    ∃ (A : v746865) (d : v622112 A) (K : w444176 d 2), Solution K ∧ K.Q = Q ∧ K.J = J :=
  solutionAt (by decide) r.toAt hQ upper h

#print axioms solution
end ErdosWoods.Three.Cutoff
