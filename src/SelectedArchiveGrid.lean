import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators

/-! # An exact logarithmic mesh on a past frequency interval -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open OAI.NumberTheory.Beal NeutralSubstitution Real Filter Finset
open scoped Topology Classical
variable {ε κ t : ℝ} {n : ℕ} {I D : Band}

variable (D) (hn : 0 < n)

def meshSize (D : Band) (n : ℕ) : ℝ := D.len / n

theorem mesh_pos (D : Band) (hn : 0 < n) : 0 < meshSize D n :=
  div_pos D.len_pos (by exact_mod_cast hn)

theorem mesh_budget (D : Band) (hn : 0 < n) : (n:ℝ)*meshSize D n = D.len :=
  mul_div_cancel₀ _ (by exact_mod_cast hn.ne')

def segment (D : Band) (hn : 0 < n) (i : Fin n) : Band :=
  logBand (mesh_pos D hn) (log D.lo + i.val*meshSize D n)

theorem segment_len (i : Fin n) : (segment D hn i).len = meshSize D n := by
  rw [segment,Band.len_eq,logBand_hi,logBand_lo,log_mul (exp_pos _).ne'
    (exp_pos _).ne',log_exp,add_sub_cancel_right]

theorem mesh_len : (∑ i, (segment D hn i).len) = D.len := by
  simp [segment_len,mesh_budget _ hn]

theorem segment_body (i : Fin n) (x : ℝ) (hx : 0 < x) :
    x ∈ segment D hn i ↔
      i.val ≤ (log x - log D.lo) / meshSize D n ∧
      (log x - log D.lo) / meshSize D n < (i.val:ℝ)+1 := by
  rw [segment,Band.mem_iff,logBand_lo,logBand_hi,←exp_add,
    ←le_log_iff_exp_le hx,←log_lt_iff_lt_exp hx,le_div_iff₀ (mesh_pos D hn),
    div_lt_iff₀ (mesh_pos D hn)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem segment_le (i : Fin n) : segment D hn i ≤ D := by
  intro x hx
  have hp := (segment D hn i).mem_pos hx
  obtain ⟨h₁,h₂⟩ := (segment_body D hn i x hp).mp hx
  change x ∈ D
  rw [Band.mem_iff, ←log_le_log_iff D.pos hp,←log_lt_log_iff hp D.hi_pos]
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have ha := (div_lt_iff₀ (mesh_pos D hn)).mp (h₂.trans_le hi)
  rw [mesh_budget D hn,Band.len_eq] at ha
  have h₁' := (le_div_iff₀ (mesh_pos D hn)).mp ((Nat.cast_nonneg _).trans h₁)
  rw [zero_mul] at h₁'
  exact ⟨sub_nonneg.mp h₁',by linarith⟩

theorem mesh_cover (x : ℝ) (hx : x ∈ D) : ∃ i, x ∈ segment D hn i := by
  have hp := D.mem_pos hx
  let a := (log x - log D.lo) / meshSize D n
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (log_le_log D.pos hx.1)) (mesh_pos D hn).le
  have hs : ⌊a⌋₊ < n := by
    rw [Nat.floor_lt ha,show a = (log x - log D.lo) / meshSize D n from rfl,div_lt_iff₀ (mesh_pos D hn),mesh_budget D hn,D.len_eq]
    exact sub_lt_sub_right (log_lt_log hp hx.2) _
  exact ⟨⟨⌊a⌋₊,hs⟩,(segment_body D hn _ _ hp).mpr
    ⟨Nat.floor_le ha,Nat.lt_floor_add_one _⟩⟩

end ErdosWoods.Comparison.Orders.Tree.Archive
