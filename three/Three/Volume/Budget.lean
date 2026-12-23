import Three.Volume.Coordinates

/-!
# Normalization for the sixteen coordinate box

If u pays for the Gaussian exponent in base two and D is the
reciprocal of d, the factor below pays for a quarter of the box.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961
open Ambient Threshold

def factor (u D : ℕ) : ℕ := 8*2^(u+5)*(8*D^2)^16
def size (u D : ℕ) : ℕ := factor u D*(Bridge.scale+1)*80

theorem factor_pays {A d : ℝ} {u D : ℕ} (hu : 27*A^2/4 ≤ u*Real.log 2)
    (hD : 0 < D) (hd : d = 1/D) :
    2 ≤ (factor u D:ℝ)*(box A d/4) := by
  have h : 1 / (2:ℝ)^u ≤ Real.exp (-27*A^2/4) := by
    rw [one_div,← Real.exp_log (show (0:ℝ) < 2 by norm_num),← Real.exp_nat_mul,
      ← Real.exp_neg,Real.exp_le_exp]
    linarith only [hu]
  rw [box_eq, hd]
  have pos : (0:ℝ) < D := by exact_mod_cast hD
  refine le_trans (b := (factor u D:ℝ) *
    (1/(2:ℝ)^u*((1/(D:ℝ))^2/8)^16/2^5/4)) ?_ ?_
  · simp only [factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    field_simp
    ring_nf
    exact le_rfl
  · gcongr

theorem e_small : e ≤ 1/4 := by norm_num [e]

theorem price (u D : ℕ) :
    (factor u D:ℝ)*(Bridge.scale+1)*5*Fintype.card (G.w036615 depth) ≤ (size u D:ℝ) := by
  rw [coordinate_count,size]
  push_cast
  linarith

theorem coordinates : ∀ i, 0 < depth i ∧ depth i ≤ 2 :=
  fun i => ⟨depth_pos i,depth_le i⟩

structure Inputs (s : Scale) (F : ℝ) (m : ℕ) : Prop where
  nonneg : 0 ≤ F
  km : Bridge.scale+1 ≤ m
  low : (Bridge.scale:ℝ) ≤ (1-e)*(s.base.N*m)
  high : F*Bridge.scale ≤ (1-e)*m
  law : Law depth 2 s e Bridge.scale F m

theorem box_inputs {s : Scale} {A d v : ℝ} {D u : ℕ}
    (hu : 27*A^2/4 ≤ u*Real.log 2) (hD : 0 < D) (hd : d = 1/D) (hv : box A d/4 ≤ v)
    (hn' : 1 ≤ 2^252*s.base.N)
    (hm : 2^1201 ≤ size u D)
    (good : ∀ σ : ℝ, size u D ≤ σ → ∃ P, Good depth s e σ v P) :
    Inputs s (factor u D) (size u D) := by
  have hk : 0 < Bridge.scale := by decide +kernel
  have hk' : Bridge.scale+1 ≤ size u D :=
    le_trans (by decide +kernel : Bridge.scale+1 ≤ 2^1201) hm
  have hm' : (5:ℝ) ≤ size u D := by
    exact_mod_cast le_trans (by decide +kernel : 5 ≤ 2^1201) hm
  have vol : 2 ≤ (factor u D:ℝ)*v :=
    le_trans (factor_pays hu hD hd) (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  refine ⟨Nat.cast_nonneg _,hk',?_,?_,?_⟩
  · have h1 : 2*(Bridge.scale:ℝ)^2 ≤ size u D := by
      exact_mod_cast le_trans (by decide +kernel : 2*Bridge.scale^2 ≤ 2^1201) hm
    rw [← Rule.scale_cast] at hn'
    have h2 : 0 ≤ s.base.N := nonneg_of_mul_nonneg_right
      (zero_le_one.trans hn') (by exact_mod_cast hk : (0:ℝ) < Bridge.scale)
    calc
      (Bridge.scale:ℝ) ≤ Bridge.scale*(Bridge.scale*s.base.N) := by
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hn'
      _ = (1/2)* (s.base.N * (2*Bridge.scale^2)) := by ring
      _ ≤ (1-e)* (s.base.N * size u D) := by
        exact mul_le_mul (by linarith only [e_small]) (mul_le_mul_of_nonneg_left h1 h2)
          (mul_nonneg h2 (mul_nonneg zero_le_two (sq_nonneg _))) (by linarith only [e_small])
  · calc
      (factor u D:ℝ)*Bridge.scale ≤ (1/2)*(factor u D*(Bridge.scale+1)*80) := by
        nlinarith only [Nat.cast_nonneg (α:=ℝ) (factor u D),
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) (factor u D)) (Nat.cast_nonneg (α:=ℝ) Bridge.scale)]
      _ ≤ (1-e)*size u D := by
        have eq : (size u D:ℝ) = factor u D*(Bridge.scale+1)*80 := by rw [size]; push_cast; rfl
        rw [← eq]
        exact mul_le_mul_of_nonneg_right (by linarith only [e_small]) (Nat.cast_nonneg _)
  · exact (calibrate ⟨.s⟩ coordinates hk e_pos (by norm_num [e]) (Nat.cast_nonneg _)
      vol hm' (price u D) good).original e_pos.le e_small

end ErdosWoods.Three.Volume
