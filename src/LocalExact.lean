import LocalPositive

/-!
# Exact principal-root distance at a positive flag

The first-order Taylor term has coefficient 12. A hypothetical deeper
root would make the quadratic remainder and that term both too small
for the prescribed valuation of the twelfth-power difference.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
variable {p e : ℕ} [hp : Fact p.Prime] {q : Ratio} {u : PadicAlgCl p}

theorem different_le (hw : 0 < effWeight p e) :
    (padicValNat p 12:ℝ) ≤ depth p e := by
  rcases small_or_large hp.out with rfl|rfl|hl
  · have hb : (4:ℝ) ≤ e := by exact_mod_cast positive_two hw
    norm_num [depth,twelve]
    linarith
  · have hb : (2:ℝ) ≤ e := by exact_mod_cast positive_three hw
    norm_num [depth,twelve]
    linarith
  simp [depth,twelve,show p ≠ 2 by omega,show p ≠ 3 by omega]

theorem exact_distance (j : Jet p) {n : ℕ} (hn : n ≠ 0) {v d : ℝ}
    (ht : VExact p (u^n-1) v) (hu : VBound p (u-1) d)
    (hd : (padicValNat p n:ℝ) ≤ d) (he : v = d + padicValNat p n) :
    VExact p (u-1) d := by
  obtain ⟨w,hw⟩ := VExact.exists (p:=p) (x:=u-1) (by
    intro h
    rw [sub_eq_zero.mp h,one_pow,sub_self] at ht
    exact ht.ne rfl)
  have hle := hw.bound_iff.mp hu
  have h0 : 0 ≤ w := (Nat.cast_nonneg _).trans (hd.trans hle)
  have hrem : VBound p (u^n-1-(n:PadicAlgCl p)*(u-1)) (w+w) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (remainder j hw.bound h0 m).val
  have hlin := ((VExact.natCast (p:=p) hn).mul hw).bound
  have h := (hrem.mono (add_le_add_left (hd.trans hle) w)).add hlin
  rw [sub_add_cancel] at h
  have le := ht.bound_iff.mp h
  rwa [show d = w by linarith]

theorem positive_exact (j : Jet p) (h : q.Primitive) (he : q.z.factorization p = e)
    (hw : 0 < effWeight p e) (ht : u^12 = (q.value:PadicAlgCl p))
    (hu : VBound p (u-1) (depth p e)) :
    JExact (u-1) (depth p e) (depth p e-1) := by
  have hdiff : VExact p (u^12-1) (e:ℝ) := by
    rw [ht,← he]
    exact difference h (Selected.rate_measured (q:=q) (by unfold Selected.rate; rwa [he]))
  exact ⟨exact_distance j (by decide : 12 ≠ 0) hdiff hu (different_le hw)
    (by unfold depth; ring), (positive_jet h he hw ht hu).der⟩

#print axioms positive_exact
end ErdosWoods.Comparison.Orders.Local
