import Three.Window.Upper

/-! The simultaneous witness at the recovered degree cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open Simultaneous Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)
open Rule (Label Expr Atom Measure first others mem_nodes sites filters goal sampled allowance_eq
  scale_big count_list others_length Valid)
open Threshold (Below Above allowance)

open Rule (Cut piece join_list zero_part)
variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}
variable {a : Data N} {len : Measure}

private theorem refund_grid (ws : List Label) :
    (w213154 (.node first) ws Finset.univ (200000/100000*e) : Expr).map (Volume.refund depth e) =
      w213154 (.node first) ws Finset.univ (200000/100000*e) := by
  have card : (w779380.v834982 depth Finset.univ).card = 16 := by
    have t : w779380.v834982 depth Finset.univ = Finset.univ := by
      ext; simp [w779380.v834982]
    rw [t,Finset.card_univ]
    exact Volume.coordinate_count
  have none : Volume.rebate depth Finset.univ e = 0 := by
    have n : Fintype.card (v973332 depth) = 16 := Volume.coordinate_count
    norm_num [Volume.rebate,card,n]
  induction ws with
  | nil => simp [w213154,w689164.v350108,w689164.map,Volume.refund,none]
  | cons v ws ih =>
    simp only [w213154,w689164.v350108,List.map_cons,List.foldr_cons] at ih ⊢
    have head :
        (w689164.atom (.t v Finset.univ (200000/100000*e)) : Expr).map (Volume.refund depth e) =
        w689164.atom (.t v Finset.univ (200000/100000*e)) := by
      simp [w689164.map,Volume.refund,none]
    exact congrArg₂ w689164.sup head ih

private theorem admit (q : ℕ) (t : ℤ) (hl : 0 < L) {U : RingAt (Closed p)}
    (h : Admitted p L (filters p a) (cost (Closed p) (prices p)) U) :
    ∃ u : U ∈ Cut p L, (⟨U,u⟩ : Cut p L) ∈ piece p L a q t (main.map (Volume.refund depth e)) := by
  obtain ⟨hu,hw,A,B,C,rfl,ha,hb,hc,oa,ob,oc⟩ := h
  have he := e_pos
  have hg := price_pos
  let A' : Cut p L := ⟨A,(Bridge.ordinary hl).mp ha⟩
  let B' : Cut p L := ⟨B,(Bridge.ordinary hl).mp hb⟩
  let C' : Cut p L := ⟨C,(Bridge.ordinary hl).mp hc⟩
  refine ⟨(Bridge.ordinary hl).mp hu,?_⟩
  have ha' : A' ∈ piece p L a q t each := by
    have g := (grid_vanish (P:=A) (sampled p a) (L:=200000/100000*e*L) (by positivity)).mp oa
    apply join_list
    intro v hv
    obtain ⟨j,rfl⟩ := (mem_nodes v).mp hv
    exact g j
  have hb' : B' = 0 := by
    obtain ⟨j,hj,ht⟩ := ob
    have hjp : 0 < j := by exact_mod_cast (lt_of_le_of_lt (show (0:ℝ) ≤ _ by positivity) ht)
    exact Subtype.ext (hj.resolve_left hjp.ne')
  have hc' : C' ∈ piece p L a q t (atOrigin.map (Volume.refund depth e)) := by
    change C' ∈ piece p L a q t (.atom (.t .orig flagSet (price+20002/10000*e -
      Volume.rebate depth flagSet e)))
    rw [show price+20002/10000*e - Volume.rebate depth flagSet e =
        price+10627/10000*e by simp only [Volume.rebate,flag_share,↓reduceIte];ring]
    exact zero_part (c:=price+10627/10000*e) (T:=flagSet) a q t (by positivity) oc
  have hab : A'+B' ∈ piece p L a q t each := by rw [hb',add_zero];exact ha'
  rw [main_eq]
  change A'+B'+C' ∈ piece p L a q t
    (((w213154 (.node first) others Finset.univ (200000/100000*e)).map (Volume.refund depth e)
      ⊓ atOrigin.map (Volume.refund depth e)) ⊔ .atom (.c coeff credit))
  rw [refund_grid]
  refine ⟨Submodule.add_mem_sup hab hc',?_⟩
  have pos : 0 < credit := by unfold credit gamma e;norm_num
  exact (weighted_cost (P:=A+B+C) (mul_pos pos hl)).mp hw

theorem lower_rule (data : Family p L a q t len) (hl : 0 < L)
    (h : LowerTest p L (filters p a) (cost (Closed p) (prices p)) (atPoint (goal p a q t))) :
    1 ≤ len source main := by
  obtain ⟨F,hf,works⟩ := h
  refine data.lower .goal Finset.univ (10626/10000*e) main F
    ⟨.s,Finset.mem_univ _⟩ (by norm_num [e]) (.inl rfl) main_valid main_small ?_ ?_
  · exact (ev_eq (goal p a q t) F).trans_ne hf
  intro G hG
  rw [show (17/16 + 1/10000:ℝ) = 10626/10000 by norm_num] at hG
  have he := e_pos
  obtain ⟨ord,accept⟩ := works G ((Bridge.ordinary (by positivity)).mpr hG)
  refine ⟨(Bridge.ordinary hl).mp ord,fun sub => ?_⟩
  have light := projected_cost he hl hG sub
  exact (admit q t hl (accept ((weighted_cost (by positivity)).mpr light))).choose_spec


open MvPolynomial ErdosWoods.Three.Witt

theorem lower_at (a : Data N) (hn : 2 ≤ N) (big : 1152921504606846976 ≤ L)
    (hp : 1152921504606846976 ≤ p) (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) :
    LowerTest p L (filters p a) (cost (Closed p) (prices p)) (atPoint (goal p a q t)) := by
  obtain ⟨s,m,b⟩ := Grouped.valid a.row
  have pos : ∀ i, 1 ≤ weight a.row i := fun i => s.ge.trans (m.monotone (Fin.zero_le i))
  let φ := atPoint (goal p a q t)
  let z := chart p (Closed p)
  have nz : φ (lo z.s) ≠ 0 := by
    change atPoint (goal p a q t) (lo (point p (Closed p) .s)) ≠ 0
    rw [at_low]
    exact low_s a ht
  have val : φ (lo z.y) = φ (lo z.s)^43 * (φ.comp C) (N:Closed p) := by
    rw [map_natCast]
    change atPoint (goal p a q t) (lo (point p (Closed p) .y)) =
      atPoint (goal p a q t) (lo (point p (Closed p) .s))^43 * (N:Closed p)
    rw [at_low,at_low]
    exact ratio a q t
  have localOrders : z.Local (weight a.row) (filters p a) := local_tests (on_nodes a.row)
  obtain ⟨A,w⟩ := Chart.witness hp pos b (plain p (Closed p)) localOrders
    (weights p (Closed p)) (cost_const _) (cost_const _) nz val (Threshold.outside (Closed p) hn avoid)
  exact lower w (revalue w.weighted) big (by omega)

theorem tested (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p) (hl : scale ≤ L)
    (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) (data : Family p L a q t len) :
    1 ≤ len source main ∧ len source combined + len source atGoal ≤ 3*allowance := by
  have big : 1152921504606846976 ≤ L := by
    apply le_trans _ hl
    exact_mod_cast (show 1152921504606846976 ≤ scale by decide +kernel)
  have pl : 0 < L := by linarith only [big]
  have pp : 1152921504606846976 ≤ p := le_trans (by decide +kernel : 1152921504606846976 ≤ scale) hp.le
  have grid := upper_each data pl (grid_upper a hn hq hp (by positivity) avoid ht)
  have last := upper_goal data
  refine ⟨lower_rule data pl (lower_at a hn big pp avoid ht),?_⟩
  change len source each + len source atGoal ≤ 3*allowance
  linarith only [grid,last,Threshold.allowance_pos]

#print axioms tested
end ErdosWoods.Three.Window
