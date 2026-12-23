import Three.Residue.Absorption
import P.M16024
import P.M47456
import P.M04764

/-!
# The two-coordinate interpolation minor

On the whole support of a basic interval we have μ ≤ 2 lo. Removing
four copies of the input therefore gives an exact lower minor without
any averaged angular error.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w159237
open w439130.E.w999802
open w357961.w080701.w849039 w357961.w080701.w502244 w357961.w080701.w551233
open private w357961.w080701.w159237.w308274 from P.M47456

namespace Table
variable {p : ℕ} [Fact p.Prime] {η l : ℝ} (h : w080701.w478944 p η l)
  {W : w630197 p} [W.IsDense] {D : v873289 W} (L : w057328 D η l)
  {j : ℕ} {α : ℝ≥0} (ha : (1:ℝ)/2 ≤ α) (hb : α ≤ 1)

include h ha hb in
private theorem gamma_lower {k : ℕ} (hk : 6 ≤ k) :
    let r := w170394 η l * α
    let γ := r • w609296 η l
    ∀ μ, (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
        ((((k : ℝ≥0)-4)*r) • w609296 η l μ) ≤ w991658 k γ μ := by
  intro r γ μ
  have el : Real.exp (v489123 η) ≤ 3/2 := by
    linarith only [h.w433810.2.2, h.w173977]
  have k3 : (6:ℝ) ≤ k := by exact_mod_cast hk
  have k2 : (4:ℝ≥0) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hr : (r:ℝ) = lo η l * α := by
    simp only [r,w170394,NNReal.coe_mul]
    rw [Real.coe_toNNReal _ (w970058 h).le]
  have e : ∀ μ, (γ μ : ℝ) = lo η l * α * w609296 η l μ :=
    fun μ => by simp [γ,hr]
  obtain ⟨profile,val,-⟩ := w357961.w080701.w159237.w308274 h hb
    (show 2 * Real.exp (v489123 η) ≤ k * (α:ℝ) by nlinarith) e μ
  refine ⟨profile,NNReal.coe_le_coe.mp ?_⟩
  rw [val]
  by_cases hw : μ ∈ w247121 η l
  · have hl := (w970058 h).le
    have hm := hw.2.trans_eq (w687288 h)
    rw [w486056 hw, NNReal.coe_one, smul_eq_mul, mul_one, NNReal.coe_mul, NNReal.coe_sub k2, hr]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha hl]
  · simp [w974938 hw]

include h ha hb in
theorem at_origin (j : ℕ) (C : Finset (OnePoint (ZMod p)))
    (h₃ : 6 ≤ C.card) (hn : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ C) :
    let r := w170394 η l * α
    let q := w583508.mul r (L.G (j+1))
    let Y := assay (G:=L.G j) q r C
    let X := phys (G:=L.G j) q r
    w762319 Y ∧ Le (fun E => ((C.card:ℝ≥0)-4) • X E) Y := by
  intro r q Y X
  obtain ⟨O,hG',-⟩ := L.step j
  have hG := L.good j
  have hq := hG'.smul h hG r
  rw [mul_one] at hq
  let m := ((C.card:ℝ≥0)-4)*r
  have hx := hG'.smul h hG m
  rw [mul_one] at hx
  have rpos : 0 < r := mul_pos (Real.toNNReal_pos.mpr (w970058 h)) (NNReal.coe_pos.mp (by linarith only [ha]))
  have mpos : 0 < m := mul_pos (tsub_pos_of_lt (by exact_mod_cast (show 4 < C.card by omega))) rpos
  have compare := absorb h hG hx hq C (by omega) hn (fun μ _ => (gamma_lower h ha hb h₃ μ).1)
    (mul_le_mul_of_nonneg_right tsub_le_self rpos.le) mpos.ne'
    (fun μ _ => (gamma_lower h ha hb h₃ μ).2)
  refine ⟨assay_good h hG hq C (by omega) hn, ?_⟩
  have eq : (fun E => ((C.card:ℝ≥0)-4) • X E) =
      phys (G:=L.G j) (fun E => m • L.G (j+1) E) m := by
    funext E
    simp only [X,phys,q,w583508.mul,w658576,smul_smul,m]
  rw [eq]
  exact compare

end Table
end ErdosWoods.Three.Residue
