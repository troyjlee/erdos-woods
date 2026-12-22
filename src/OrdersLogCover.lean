import OrdersPeriods
import OrdersExpansion

/-!
# Covering a log period by shifted and widened marks

A period only needs to be filled to within the remaining padding.
Any uncovered terminal sliver is caught by the first translated mark.
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


def Visible (F : Finset Band) (L δ x : ℝ) : Prop :=
  ∃ D ∈ F, ∃ k : ℤ, log D.lo + δ ≤ x + k*L ∧ x + k*L < log D.hi

theorem period {q : ℝ} (hq : 1 < q) (hw : 0 < w) (hd : 0 ≤ δ)
    (hl : log q ≤ w + δ)
    (hf : ∀ x ∈ Set.Ico 0 w, Visible F (log q) δ (x+C)) :
    Profile.Covers q (Digits.bands F) := by
  have hq' : 0 < q := zero_lt_one.trans hq
  intro r hr
  obtain ⟨j,hj,hj'⟩ := Profile.covers_Ico hq (exp_pos C) r hr
  let x := log (q^j*r)-C
  have h₀ : 0 ≤ x := by
    unfold x
    exact sub_nonneg.mpr ((log_exp C).symm.trans_le (log_le_log (exp_pos C) hj))
  have h₁ : x < log q := by
    have h := log_lt_log (mul_pos (zpow_pos hq' j) hr) hj'
    rw [log_mul hq'.ne' (exp_pos C).ne',log_exp] at h
    exact sub_lt_iff_lt_add.mpr h
  have use {k : ℤ} {D : Band} (hD : D ∈ F)
      (hlo : log D.lo ≤ x+C+k*log q) (hhi : x+C+k*log q < log D.hi) :
      q^(k+j)*r ∈ Digits.bands F := by
    refine ⟨D,hD,?_⟩
    have h : log (q^(k+j)*r) = x+C+k*log q := by
      rw [zpow_add₀ hq'.ne',mul_assoc,log_mul (zpow_pos hq' _).ne' (by positivity),log_zpow]
      unfold x
      ring
    rw [←h] at hlo hhi
    exact ⟨(log_le_log_iff D.pos (by positivity)).mp hlo,
      (log_lt_log_iff (by positivity) D.hi_pos).mp hhi⟩
  rcases lt_or_ge x w with h|h
  · obtain ⟨D,hD,k,hlo,hhi⟩ := hf x ⟨h₀,h⟩
    exact ⟨k+j,use hD (by linarith) hhi⟩
  obtain ⟨D,hD,k,hlo,hhi⟩ := hf 0 ⟨le_rfl,hw⟩
  exact ⟨k-1+j,use hD (by push_cast; linarith) (by push_cast; linarith)⟩

def Align (L δ t x : ℝ) : Prop := ∃ k : ℤ, |t-x-k*L| ≤ δ

theorem visible {D : Band} {a : ℝ} (ha : 0 < a)
    (he : 0 ≤ ε) (hd : 2*δ ≤ ε) (ht : Align L δ t x)
    (hy : y ∈ Set.Ico (x+log D.lo) (x+log D.hi))
    (hm : pad ((D.scale (exp t) (exp_pos t)).scale a ha) ε he ∈ F) :
    Visible F L δ (y+log a) := by
  obtain ⟨k,hk⟩ := ht
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  refine ⟨_,hm,k,?_⟩
  obtain ⟨h₀,h₁⟩ := hy
  dsimp only [pad,Band.scale]
  have hb (u z : ℝ) (hz : 0 < z) :
      log (exp u * (a * (exp t * z))) = u + (log a + (t + log z)) := by
    rw [log_mul (exp_pos _).ne' (by positivity),log_mul ha.ne' (by positivity),
      log_mul (exp_pos _).ne' hz.ne',log_exp,log_exp]
  rw [hb _ _ D.pos,hb _ _ D.hi_pos]
  constructor <;> linarith

#print axioms period
#print axioms visible
end ErdosWoods.Comparison.Orders.Tree.Tiling
