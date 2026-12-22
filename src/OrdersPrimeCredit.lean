import OrdersLinearHeight

/-!
# Uniform credit and one short row on every narrow high band
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]

namespace Ledger
variable (M : Ledger ι) (q : ι → ℕ)

theorem tiny : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ i, g < (M.band i).len :=
  eventually_all.mpr fun i =>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (M.band i).len_pos)

theorem cap (hp : Distribution) {g : ℝ} (hg : 0 < g)
    (h : ∀ i, g < (M.band i).len) :
    ∀ᶠ t in atTop, M.total q (logBand hg t) ≤ (logBand hg t).lo * M.target q := by
  have le (i : ι) :
      (1/(M.band i).lo - exp g/(M.band i).hi)/4 < (M.band i).width / 4 := by
    simp only [Band.width,div_lt_div_iff_of_pos_right (show (0:ℝ) < 4 by norm_num),
      sub_lt_sub_iff_left,div_lt_div_iff_of_pos_right (M.band i).hi_pos]
    exact one_lt_exp_iff.mpr hg
  by_cases hq : ∀ i, q i = 0
  · exact .of_forall fun _ => by simp [total,target,hq]
  push Not at hq
  obtain ⟨i,hi⟩ := hq
  have lt : M.density q g < M.target q := by
    simp only [density,target,mul_div_assoc]
    exact Finset.sum_lt_sum
      (fun k _ => mul_le_mul_of_nonneg_left (le k).le (Nat.cast_nonneg _))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (le i)
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi))⟩
  filter_upwards [(M.converge q hp hg h).eventually_le_const lt] with t ht
  exact (div_le_iff₀' (exp_pos _)).mp ht

theorem room (hp : Distribution) {d : ℝ} (hd : d < M.target q)
    (A C : ℝ) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ hg : 0 < g, ∀ᶠ t in atTop,
      C - (M.total q (logBand hg t) +
        ((logBand hg t).lo-(logBand hg t).hi)*A) ≤ -(logBand hg t).hi*d := by
  have hc : ∀ᶠ g in 𝓝 (0:ℝ),
      0 - (M.density q g + (1-exp g)*A) < -exp g*d := by
    have hcont := M.cont q
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa [M.target_eq] using hd
  filter_upwards [M.tiny,eventually_nhdsWithin_of_eventually_nhds hc] with g hlen h
  intro hg
  have lim := (tendsto_const_nhds (x:=C) |>.div_atTop tendsto_exp_atTop).sub
    ((M.converge q hp hg hlen).add_const ((1-exp g)*A))
  filter_upwards [lim.eventually_le_const h] with t ht
  rw [logBand_lo,logBand_hi]
  field_simp at ht ⊢
  linarith

end Ledger

namespace Program
variable (U : Program K ι)

theorem one (hp : Ledger.Distribution) {d : ℝ} (hd : d < U.ledger.target U.q / 2) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ hg : 0 < g,
      ∀ᶠ t in atTop, ∃ x, U.Ready d (logBand hg t) x := by
  obtain ⟨C,B,h⟩ := U.start
  filter_upwards [U.ledger.room U.q hp (show 2*d < U.ledger.target U.q by linarith)
    U.shift (2*C)] with g hg'
  intro hg
  filter_upwards [hg' hg,tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht hB
  exact h _ hB _ (by linarith)

end Program
#print axioms Program.one
end ErdosWoods.Comparison.Orders.Discount
