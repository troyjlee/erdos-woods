import Three.Rule.Membership

/-!
# The length comparison from the two project 11 conditions

Here `w877795` is `PrimesSubNormFinrankData` and `w903476` is
`RulesSumCondition_3` in the revision cited by the paper.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Compact (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}


variable {a : Data N} {len : Measure}

theorem lower_rule (data : Family p L a q t len) (hl : 0 < L)
    (h : LowerTest p L (filters p a) (cost (Closed p) (tau p)) (atPoint (goal p a q t))) :
    1 ≤ len source main := by
  obtain ⟨F,hf,works⟩ := h
  refine data.lower .goal Finset.univ (3*e) main F
    ⟨.s,Finset.mem_univ _⟩ le_rfl main_valid main_small ?_ ?_
  · exact (ev_eq (goal p a q t) F).trans_ne hf
  intro G hG
  have he := e_pos
  exact admit q t hl (works G ((Bridge.ordinary (by positivity)).mpr hG))

theorem intHeight_nat {n : ℕ} (hn : 0 < n) : v023688 (n:ℤ) = Real.log n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  rw [v023688,Int.cast_natCast,abs_of_nonneg (by positivity),max_eq_right h]

def ratHeight (a : Data N) (q : ℕ) (v : Label) (i : Axis) :=
  v023688 (nums a q v i) / (7*Real.log N)

theorem height_W (a : Data N) (q : ℕ) (hn : 2 ≤ N) :
    ratHeight a q .goal .W = density a := by
  have u := Nat.pos_of_dvd_of_pos a.dvd (Compact.cubic_pos hn)
  rw [ratHeight,nums,num,intHeight_nat u,density]

abbrev Single (a : Data N) (q : ℕ) (len : Measure) :=
  w903476 table start len (ratHeight a q) (2*e) (1/(scale:ℝ))

theorem inequality (hn : 2 ≤ N) (h : Single a q len) :
    (density a*price-gamma-2*e)*len source main ≤
      density a*price*(len source combined+len source atGoal)+allowance := by
  have hh := h single (List.mem_singleton_self _)
  change ((ratHeight a q .goal .W*price+0)-gamma-2*e)*len source main ≤
      (ratHeight a q .goal .W*price*(len source combined+len source atGoal)+0)+1/(scale:ℝ) at hh
  simpa only [height_W a q hn,add_zero,allowance_eq] using hh

/-- Assemble the comparison with all polynomial tests discharged. -/
def lengths (hn : 2 ≤ N) (hl : 0 < L) (data : Family p L a q t len)
    (rule : Single a q len) : Lengths p L a q t where
  main := len source main
  combined := len source combined
  grid := len source each
  origin := 0
  target := len source atGoal
  comparison := inequality hn rule
  subadditive := le_of_eq (add_zero _).symm
  at_grid := upper_each data hl
  at_origin := fun _ => allowance_pos.le
  at_target := upper_goal data hl
  lower := lower_rule data hl

theorem impossible (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p) (hl : scale ≤ L)
    (avoid : ¬p ∣ Compact.cubic N) (ht : Inverse q p t)
    (data : Family p L a q t len) (rule : Single a q len) : False :=
  Bridge.exclude a hn hq hp hl avoid ht
    (lengths hn (by linarith only [scale_big,hl]) data rule)

#print axioms lengths
#print axioms impossible
end ErdosWoods.Three.Rule
