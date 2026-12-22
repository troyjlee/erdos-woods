import OrdersPrimeCredit

/-!
# Two independent short rows at bounded gaps

The argument compares the heights on overlapping frequency windows.
If no overlap yields two independent rows, the height stays constant
even while its lower bound grows beyond the initial upper bound.
The final width can be any sufficiently small positive number, so
finitely many applications may use the same width.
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
namespace Program
variable (U : Program K ι) {x y : Row K} {d : ℝ}

def HasBasis (d : ℝ) (D : Band) : Prop :=
  ∃ b : Module.Basis (Fin 2) K (Row K), ∀ i, U.Ready d D (b i)

omit [Fintype ι] in
theorem together (hx : U.Ready d D x) (hy : U.Ready d D y)
    (h : rowHeight x ≠ rowHeight y) : U.HasBasis d D := by
  have hi : LinearIndependent K ![x,y] := by
    rw [LinearIndependent.pair_iff' hx.ne]
    rintro a rfl
    have ha : a ≠ 0 := by rintro rfl; exact hy.ne (zero_smul ..)
    exact h (good_sup.height_smul ha x).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi (by simp [Row]),fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i
  · exact hx
  · exact hy

omit [Fintype ι] in
theorem overlap (hd : 0 ≤ d) {g : ℝ} (hg : 0 < g) {s : ℝ}
    (hx : U.Ready d (logBand (add_pos hg hg) s) x)
    (hy : U.Ready d (logBand (add_pos hg hg) (s+g)) y)
    (h : rowHeight x ≠ rowHeight y) : U.HasBasis d (logBand hg (s+g)) := by
  refine U.together (hx.narrow hd ?_) (hy.narrow hd ?_) h
  all_goals
    simp only [Band.le_iff,logBand_lo,logBand_hi,←exp_add,exp_le_exp]
    constructor <;> linarith

theorem two (hp : Ledger.Distribution) {ρ : ℝ} (hs : U.Matches ρ)
    (hd : 0 ≤ d) (hd' : d < U.ledger.target U.q / 2) (hl : U.ledger.target U.q < ρ + d) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ hg : 0 < g,
      ∃ (N : ℕ) (f : Fin N → ℝ),
        ∀ᶠ t in atTop, ∃ i, U.HasBasis d (logBand hg (t + f i)) := by
  obtain ⟨C,hC⟩ := hs.lower
  have hg₂ : Tendsto (fun g : ℝ => g+g) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have h : Tendsto (fun g : ℝ => g+g) (𝓝 0) (𝓝 (0+0)) := tendsto_id.add tendsto_id
      simpa using h.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with g hg
      exact add_pos (show 0 < g from hg) (show 0 < g from hg)
  filter_upwards [hg₂.eventually (U.one hp hd'),hg₂.eventually U.ledger.tiny] with g h hlen
  intro hg
  let a := ρ + d - U.ledger.target U.q
  have ha : 0 < a := sub_pos.mpr hl
  let M := U.S.card * (U.ledger.target U.q + U.shift) + |C|
  obtain ⟨N,hN⟩ : ∃ N : ℕ, M < exp (N*g)*a :=
    ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const ha
      |>.eventually (eventually_gt_atTop M)).exists
  refine ⟨N,fun i => i.val*g+g,?_⟩
  have gb := add_pos hg hg
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp ((h gb).and (U.ledger.cap U.q hp gb hlen))
  filter_upwards [eventually_ge_atTop t₀,eventually_ge_atTop 0] with t ht ht'
  let s (n : ℕ) := t+n*g
  have rows n := ht₀ (s n) (ht.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) hg.le)))
  choose x hx using fun n => (rows n).1
  by_contra! no
  have same (n : ℕ) (hn : n ≤ N) : rowHeight (x 0) = rowHeight (x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (ih (by omega)).trans
      by_contra hne
      have step : s (n+1) = s n + g := by simp [s,add_mul,add_assoc]
      have hy := hx (n+1)
      rw [step] at hy
      apply no ⟨n,hn⟩
      simpa only [s,add_assoc] using U.overlap hd hg (hx n) hy hne
  have hlo := hC (hx N) hd (rows N).2
  have hhi := (hx 0).upper hd (rows 0).2
  apply (mul_lt_mul_of_pos_left hN (exp_pos t)).not_ge
  calc
    _ = (logBand gb (s N)).lo * a := by rw [←mul_assoc,←exp_add]; rfl
    _ ≤ U.S.card * rowHeight (x N) + C := hlo
    _ ≤ U.S.card * ((logBand gb (s 0)).lo * (U.ledger.target U.q + U.shift)) +
        exp t * |C| := by
      rw [←same N le_rfl]
      exact add_le_add (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _))
        ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr ht')))
    _ = exp t * M := by simp [M,s]; ring

end Program
#print axioms Program.two
end ErdosWoods.Comparison.Orders.Discount
