import OrdersShelf

/-!
# From a common tiling to actual covered marker bands
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}


def segment (w : ℝ) (hw : 0 < w) : Band := ⟨1,exp w,one_pos,one_lt_exp_iff.mpr hw⟩

@[simp] theorem segment_len (hw : 0 < w) : (segment w hw).len = w := by
  simp [segment,Band.len_eq]

def displayed (D : Band) (t : ℝ) (a : ℝ) (ha : 0 < a) (he : 0 ≤ ε) : Band :=
  pad ((D.scale (exp t) (exp_pos t)).scale a ha) ε he

theorem shown_length (D : Band) {a : ℝ} (ha : 0 < a) (he : 0 ≤ ε) :
    (displayed D t a ha he).len = D.len + 2*ε := by
  rw [displayed,pad_len,Band.len_scale,Band.len_scale]

theorem whole {q a : ℝ} (hq : 1 < q) (ha : 0 < a) (he : 0 ≤ ε) {D : Band}
    (hw : log q ≤ D.len) : Profile.Covers q (displayed D t a ha he) := by
  apply Band.covers _ hq
  have h : log q ≤ (displayed D t a ha he).len :=
    hw.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*ε)).trans_eq (shown_length _ _ _).symm)
  rw [Band.len_eq,le_sub_iff_add_le,← log_mul
      (zero_lt_one.trans hq).ne' (Band.pos _).ne'] at h
  exact (log_le_log_iff (mul_pos (zero_lt_one.trans hq) (Band.pos _)) (Band.hi_pos _)).mp h

theorem Mesh.Beds.covers {u p : ι → ℝ} {v r : J → ℝ} {q a : ℝ}
    (h : M.Beds U Z W u v)
    (hq : 1 < q) (ha : 0 < a) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : 2*δ ≤ ε)
    (hl : log q ≤ M.room U Z W + δ)
    (ht : Align (log q) δ t 0)
    (hp : ∀ i, Align (log q) δ (p i) (u i))
    (hr : ∀ j ∈ W, Align (log q) δ (r j) (v j))
    (hm₀ : ∀ i ∈ U, displayed (M.band i) t a ha he ∈ F)
    (hm₁ : ∀ i, displayed (M.band i) (p i) a ha he ∈ F)
    (hm₂ : ∀ j ∈ W, displayed (Z j) (r j) a ha he ∈ F) :
    Profile.Covers q (Digits.bands F) := by
  refine period (C:=log a) hq (M.room_pos U Z W) hd hl ?_
  intro y hy
  rcases h y hy with ⟨i,hi,hy'⟩|⟨i,hy'⟩|⟨j,hj,hy'⟩
  · exact visible ha he hd' ht (by simpa using hy') (hm₀ i hi)
  · exact visible ha he hd' (hp i) hy' (hm₁ i)
  exact visible ha he hd' (hr j hj) hy' (hm₂ j hj)

#print axioms Mesh.Beds.covers
end ErdosWoods.Comparison.Orders.Tree.Tiling
