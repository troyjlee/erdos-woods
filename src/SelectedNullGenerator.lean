import SelectedNullClamp

/-!
# A nonnegative generator with arbitrarily small exterior mass

Any one rational interval on one of the two sides can be prescribed,
leaving an arbitrary gap after the core. The signed realization uses
a finite list independent of the eventual truncation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



structure Generator (b : Bool) (L R U B ε : ℝ) (f : Law) : Prop where
  built : Built f
  nonneg : ∀ c x, 0 ≤ x → 0 ≤ f c x
  core : ∀ c x, 0 ≤ x → x ≤ B →
    f c x = if b = c ∧ L ≤ x ∧ x < R then 1 else 0
  cost : Cheap (exterior U f) ε

private theorem front_interval {L R x : ℝ} (hL : 1 ≤ L) (hR : L < R)
    {T : ℕ} (hT : 0 < T) (h : |slope T| < 1) (b c : Bool)
    (hx : 0 ≤ x) (hxT : x ≤ T) :
    front T b c (x/L) - front T b c (x/R) =
      if b = c ∧ L ≤ x ∧ x < R then 1 else 0 := by
  have hl : 0 < L := by linarith
  have hr : 0 < R := by linarith
  rw [front_exact hT h b c (by positivity) ((div_le_self hx hL).trans hxT),
    front_exact hT h b c (by positivity) ((div_le_self hx (hL.trans hR.le)).trans hxT)]
  simp only [le_div_iff₀ hl,le_div_iff₀ hr,one_mul]
  split_ifs <;> first | tauto | (ring_nf; done) | grind

theorem generator (b : Bool) {L R U ε : ℝ} (qL : RatVal L) (qR : RatVal R)
    (hL : 1 ≤ L) (hR : L < R) (hU : R ≤ U) (B : ℝ) (hε : 0 < ε) :
    ∃ f, Generator b L R U B ε f := by
  obtain ⟨A,hA⟩ := exists_nat_gt (60/ε)
  have ha : 0 < A := by exact_mod_cast (show 0 < (A:ℝ) from lt_trans (by positivity) hA)
  have h₁ := front_small ha (ε:=ε/80) (by positivity)
  have h₂ := slope_zero.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  obtain ⟨T,hT,hT₀,hB,hE,hδ,hs⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B))).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (40/ε))).and
      (h₁.and h₂))))).exists
  have ht : 0 < T := by omega
  have hl : 0 < L := by linarith
  have hr : 0 < R := by linarith
  let f : Law := fun c x => front T b c (x/L) - front T b c (x/R)
  let m := ⌈(ε/40)*T⌉₊
  have hh : Controlled U T (A*T) m (6*T) f := by
    constructor
    · intro c x hx h
      unfold f
      rw [front_interval hL hR ht hs b c hx h.le]
      split <;> norm_num
    · intro c x hx h
      unfold f
      rw [front_interval hL hR ht hs b c (by linarith) h.le]
      simp [not_lt.mpr (hU.trans hx)]
    · intro c x hx h
      push_cast at h
      refine (abs_sub _ _).trans ?_
      have he := hδ b c (x/L) (by positivity) ((div_le_self hx hL).trans h)
      have hg := hδ b c (x/R) (by positivity) ((div_le_self hx (hL.trans hR.le)).trans h)
      change |front T b c (x/L)| + |front T b c (x/R)| ≤ ↑⌈(ε/40)*T⌉₊
      linarith [Nat.le_ceil ((ε/40)*T)]
    · intro c x hx
      refine (abs_sub _ _).trans ?_
      push_cast
      exact (add_le_add (front_bound ht b c (by positivity : 0 ≤ x/L))
        (front_bound ht b c (by positivity : 0 ≤ x/R))).trans (by linarith)
  have hf : Built f := (front_built ht hs b hL qL).sub
    (front_built ht hs b (hL.trans hR.le) qR)
  obtain ⟨g,hg,hn,hc,hp⟩ := hh.lift hf hT (Nat.le_mul_of_pos_left T ha)
  refine ⟨g,hg,hn,fun c x hx h => ?_,hp.bound ?_⟩
  · exact (hc c x hx (by linarith)).trans (front_interval hL hR ht hs b c hx (by linarith))
  have h₃ : 5*(m:ℝ)/T ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    have h' : (m:ℝ) < ε/40*T+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(div_lt_iff₀ hε).mp hE]
  have h₄ : 5*(↑(6*T:ℕ):ℝ)/↑(A*T:ℕ) ≤ ε/2 := by
    push_cast
    rw [show 5*(6*(T:ℝ))/(A*T) = 30/A by field_simp;ring,div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hA]
  linarith

end ErdosWoods.Comparison.Orders.Null
