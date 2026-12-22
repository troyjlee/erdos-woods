import SelectedArchiveMass

/-! # One remote prime pool for all refinements of a past band -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open OAI.NumberTheory.Beal NeutralSubstitution Real Filter Finset
open scoped Topology Classical
variable {ε κ t : ℝ} {n : ℕ} {I D : Band}


def wide (I : Band) : Band where
  lo := I.lo / exp 1
  hi := exp 1 * I.hi
  pos := div_pos I.pos (exp_pos _)
  lt := by
    have h := one_lt_exp_iff.mpr one_pos
    exact (div_lt_self I.pos h).trans (I.lt.trans (lt_mul_of_one_lt_left I.hi_pos h))

theorem wide_mem {p : Nat.Primes} {B : Band} {x : ℝ} (hx : x ∈ D)
    (hd : D.len ≤ 1) (hi : x / p.val ∈ B) :
    p ∈ denominators (wide B) D := by
  have hp := prime_pos p
  have h : D.hi ≤ exp 1 * D.lo := by
    rw [←div_le_iff₀ D.pos,←D.exp_len]
    exact exp_le_exp.mpr hd
  rw [mem_denominators]
  refine ⟨?_,?_⟩
  · change (p.val:ℝ)*(B.lo/exp 1) ≤ _
    rw [←mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm, mul_comm D.lo]
    exact ((le_div_iff₀ hp).mp hi.1).trans (hx.2.le.trans h)
  · change D.hi < (p.val:ℝ)*(exp 1 * B.hi)
    rw [mul_left_comm, mul_comm _ B.hi]
    exact h.trans_lt (mul_lt_mul_of_pos_left
      (hx.1.trans_lt ((div_lt_iff₀ hp).mp hi.2)) (exp_pos _))

def slices (D : Band) := ⌈D.len⌉₊

lemma slices_pos (D : Band) : 0 < slices D := Nat.ceil_pos.mpr D.len_pos

def remote (B D : Band) :=
  univ.biUnion fun i => denominators (wide B) (segment D (slices_pos D) i)

theorem remote_hit {p : Nat.Primes} {B : Band} {x : ℝ} (hx : x ∈ D)
    (hi : x / p.val ∈ B) : p ∈ remote B D := by
  obtain ⟨i,hx'⟩ := mesh_cover D (slices_pos D) x hx
  refine mem_biUnion.mpr ⟨i,mem_univ _,wide_mem hx' ?_ hi⟩
  rw [segment_len,meshSize,div_le_iff₀ (show 0 < (slices D : ℝ) by
    exact_mod_cast slices_pos D),one_mul]
  exact Nat.le_ceil _

theorem remote_large (B : Band) (L : ℝ) :
    ∃ C : ℝ, ∀ D : Band, C ≤ D.lo → ∀ p ∈ remote B D, L ≤ (p.val:ℝ) := by
  obtain ⟨C,hC⟩ := denominators_large (wide B) L
  refine ⟨C,fun D hd p hp => ?_⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact hC _ (hd.trans (Band.le_iff.mp (segment_le D _ i)).1) p hi

theorem cost_union {α β : Type} [DecidableEq β] (s : Finset α) (a : α → Finset β)
    (f : β → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s.biUnion a, f i) ≤ ∑ j ∈ s, ∑ i ∈ a j, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s h ih =>
    rw [biUnion_insert, sum_insert h]
    apply le_trans _ (add_le_add le_rfl ih)
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)

theorem remote_bound (h : PrimeEstimate.Result) (B : Band) :
    ∃ C > (0:ℝ), ∃ L : ℝ, ∀ D : Band, L ≤ D.lo →
      (∑ p ∈ remote B D, log p.val / p.val) ≤ (D.len+1)*C := by
  obtain ⟨C,hc,L,hL⟩ := denominators_sum_bound h (wide B)
  refine ⟨C,hc,L,fun D hd => ?_⟩
  refine (cost_union univ (fun i => denominators (wide B) (segment D (slices_pos D) i)) (fun p : Nat.Primes => log p.val / p.val)
    (fun p => (div_pos (prime_log_pos p) (prime_pos p)).le)).trans ?_
  apply le_trans (sum_le_sum (g:=fun _ => C)
    (fun i _ => hL _ (hd.trans (Band.le_iff.mp (segment_le D _ i)).1)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one D.len_pos.le).le hc.le

#print axioms remote_bound
end ErdosWoods.Comparison.Orders.Tree.Archive
