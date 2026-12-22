import OrdersD5Prior

/-! # A uniform logarithmic size envelope for the raw letter waves -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}


/-- An extra condition on the level, independent of the block and of the tuning. -/
def Setup.RangeRoom (S : Setup K D s m B ε) (G : ℕ) : Prop :=
  S.base G ≤ (G:ℝ)^101 ∧ (Fintype.card s.Leaf : ℝ) ≤ G

theorem Setup.range_eventually (S : Setup K D s m B ε) :
    ∀ᶠ G : ℕ in atTop, S.RangeRoom G := by
  let C : ℝ := ((2^m:ℕ):ℝ)*log D
  have h₀ : 0 ≤ Width.start S.v := by
    have h := log_nonneg (by exact_mod_cast Fintype.card_pos : (1:ℝ) ≤ Fintype.card (Res S.v))
    unfold Width.start; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Width.start S.v+C)),
    eventually_ge_atTop 1,eventually_ge_atTop (Fintype.card s.Leaf)] with G hG hg hcard
  refine ⟨?_,by exact_mod_cast hcard⟩
  have hg' : (1:ℝ) ≤ G := by exact_mod_cast hg
  rw [base,width₀,whole,mul_right_comm,Nat.cast_pow G]
  refine le_trans ?_ (absorb hg' (by decide : 100+1 ≤ 101) hG)
  rw [add_mul]
  exact add_le_add_left (le_mul_of_one_le_right h₀ (one_le_pow₀ hg')) _

namespace Program
open Palette
variable {S : Setup K D s m B ε} (P : Program S M A G l)
  {α : Type} {penalty : α → ℝ}


theorem cost_length [IsGalois ℚ K] (h : S.RangeRoom G)
    (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l)
    (i : Fin G → α) (v : Track G (G^2) k) (hv : v.legal) :
    P.method.length (Tree.Source.run (P.V.path S.β v) (P.sources penalty i)) ≤
      (G:ℝ)^102 - 2 := by
  have hs := P.begin_cost hπ i v hv
  have hlength : ∑ j, log (Schedule.factor (P.V.path S.β v) j) ≤ (G:ℝ)^4 := by
    have h₀ := sum_le_sum (s:=univ) fun j _ =>
      (P.V.path_ceiling S.β v (by unfold tolerance; positivity) j).trans (P.runs v hv)
    simp only [sum_const,card_univ,nsmul_eq_mul] at h₀
    exact h₀.trans (absorb P.one (by decide : 3+1 ≤ 4) h.2)
  have h₁ := log_nonneg (le_add_of_nonneg_left (ModO.repConstant_nonneg S.β))
  have h₂ : 0 ≤ Instructions.excess G s k (tolerance G) := by
    unfold Instructions.excess tolerance; positivity
  have h₃ : 0 ≤ ∑ a, penalty (i a) := sum_nonneg fun _ _ => (P.raw_bound hπ _).1
  have h₄ : margin l ≤ (G:ℝ)^101 :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr P.linear) _).trans
      (power_le P.one (by decide : 2 ≤ 101))
  unfold Instructions.width at hs
  linarith only [hs,hlength,h₁,h₂,h₃,h₄,h.1,power_le P.one (by decide : 4 ≤ 101),
    one_le_pow₀ P.one (n:=101),absorb P.one (by decide : 101+1 ≤ 102) P.strong]

#print axioms cost_length
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
