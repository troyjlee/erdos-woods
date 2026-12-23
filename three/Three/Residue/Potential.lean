import P.M89781

/-!
# A smooth exponential potential for rounding

The logarithm of this function has slope at most 1/L and
curvature at most 1/L². One rounding, followed by a perturbation
of size at most 1/L, costs a linear variation plus O(1/L²).
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open Real

def smooth (L a : ℝ) := √(L^2 + a^2)
def score (L a : ℝ) := exp (smooth L a / L)
def weight (L a : ℝ) := score L a / (smooth L a * L)

theorem score_pos (L a : ℝ) : 0 < score L a := Real.exp_pos _

theorem smooth_left (L a : ℝ) : L ≤ smooth L a :=
  Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg a])

theorem smooth_right (L a : ℝ) : a ≤ smooth L a :=
  Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg L])

theorem smooth_sq (L a : ℝ) : smooth L a ^ 2 = L^2+a^2 :=
  Real.sq_sqrt (by positivity)

theorem smooth_le {L a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ b + c) :
    smooth L a ≤ smooth L b + c := by
  have : 0 ≤ smooth L b := Real.sqrt_nonneg _
  refine (pow_le_pow_iff_left₀ (show 0 ≤ smooth L a from Real.sqrt_nonneg _) (by positivity) two_ne_zero).mp ?_
  nlinarith only [smooth_sq L a, smooth_sq L b, pow_le_pow_left₀ ha h 2,
    mul_le_mul_of_nonneg_right (smooth_right L b) hc]

theorem score_mono {L a b : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (h : a ≤ b) :
    score L a ≤ score L b := by
  have h1 : smooth L a ≤ smooth L b := by simpa using smooth_le (L:=L) ha le_rfl (by simpa using h : a ≤ b + 0)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h1 hL.le)

theorem score_change {L a b c : ℝ} (hL : 10 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : b ≤ a + 2) (h₂ : a ≤ b + 2) (hc : b^2 - a^2 ≤ 2*c + 4) :
    score L (b + 1/L) ≤ score L a * (1 + 16 / L^2) + weight L a * c := by
  have lp : 0 < L := by linarith
  have inv : 1/L ≤ 1 := div_le_self one_pos.le (by linarith)
  have h3 : 0 < 1/L := by positivity
  let m := smooth L a
  let n := smooth L (b + 1/L)
  have ml : L ≤ m := smooth_left L a
  have mp := lp.trans_le ml
  have ma : a ≤ m := smooth_right L a
  have nl : n ≤ m + 3 := smooth_le (by positivity) (by norm_num) (by linarith)
  have mn : m ≤ n + 3 := smooth_le ha (by norm_num) (by linarith)
  let s := (n-m)/L
  have hs : |s| ≤ 3/L := by
    rw [show s = _ from rfl,abs_div,abs_of_pos lp]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) lp.le
  have hs' : |s| ≤ 1 := hs.trans ((div_le_iff₀ lp).2 (by linarith))
  have hs2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at hs2
  have e₂ : s^2 ≤ 9/L^2 := hs2.trans_eq (by ring)
  have sub : n^2-m^2 ≤ 2*c + 9 + 2*m/L := by
    have nv : n^2 = L^2 + (b+1/L)^2 := smooth_sq _ _
    have mv : m^2 = L^2 + a^2 := smooth_sq _ _
    have v := mul_le_mul_of_nonneg_right (h₁.trans (add_le_add_left ma _)) h3.le
    rw [div_eq_mul_one_div (2*m)]
    nlinarith only [nv,mv,v,inv,pow_le_pow_left₀ h3.le inv 2,hc]
  have lin : s ≤ c/(m*L) + 7/L^2 := by
    have h : (n-m)*m ≤ c + 7*m/L := by
      have hz : 1 ≤ m/L := (one_le_div lp).2 ml
      simp only [div_eq_mul_inv] at sub hz ⊢
      linarith only [sub,sq_nonneg (n-m),hz]
    unfold s
    field_simp
    convert (show (n-m)*m*L ≤ (c+7*m/L)*L from mul_le_mul_of_nonneg_right h lp.le) using 1
    · ring
    · field_simp
  have up : exp s ≤ 1 + 16/L^2 + c/(m*L) := by
    simp only [div_eq_mul_inv] at lin e₂ ⊢
    linarith only [lin,e₂,(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hs')).2]
  have eq : n/L = m/L+s := by unfold s; ring
  change exp (n/L) ≤ exp (m/L)*(1+16/L^2) + exp (m/L)/(m*L)*c
  rw [eq, exp_add]
  exact (mul_le_mul_of_nonneg_left up (exp_pos _).le).trans_eq (by ring)

end ErdosWoods.Three.Residue
