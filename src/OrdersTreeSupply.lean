import OrdersCircuits

/-!
# Jet propagation through arbitrary finite trees

A terminal may provide its own order. They add at every bilinear gate,
and the total loss in depth is bounded by three to the height of the tree.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

namespace Circuit

private theorem side_budget {l r : ℕ} (hu : 0 ≤ u)
    (ht : 3^(max l r + 1) * u ≤ t) {i : ℕ} (hi : i ≤ max l r) :
    3^i * (3*u) ≤ t := by
  rw [pow_succ,mul_assoc] at ht
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hi) (by positivity)).trans ht

private theorem residual_read {a : Angle} {ha : a.η = η} {l r : Shape}
    {L : Direction η l a.left} {R : Direction η r a.right}
    {x : Circuit K b A L} {y : Circuit K b A R} {z : b → X → 𝓞 K}
    {tz : ∀ i, A.Typed a.mid (z i)} {m : b → b → b → 𝓞 K}
    (hc : (fork (ha:=ha) x y z tz m).background t ≤ S)
    (ht : u ≤ t) (i : b) :
    Tapped S (Jets.output a) κ u (residual x y z tz m i).x := by
  refine read_le (residual x y z tz m i).typed ht (le_trans ?_ hc)
  exact le_trans (Finset.single_le_sum (f:=fun j => Test.tap (residual x y z tz m j) t)
    (fun _ _ => zero_le) (Finset.mem_univ i)) le_add_self

theorem sum_delivery (h : Pitch η) (C : Circuit K b A q) (hk : 0 < κ)
    (hc : C.background t ≤ S) (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (j : s.Leaf → ℕ)
    (hm : ∀ i k, C.terminal i k ∈ deliveries S (q.sector i) κ τ
      (h.path D (s.depth i)) (j i) t) (k : b) :
    C.out k ∈ deliveries S I κ τ D (∑ i, j i) u := by
  induction C generalizing D u k with
  | @leaf I e v tv =>
    have hle : u ≤ t := by simpa [Shape.height] using ht
    let _ : Unique Shape.leaf.Leaf := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
    have x := hm () k
    change v k ∈ deliveries S I κ τ (h.path D 0) (j ()) t at x
    rw [Pitch.path_zero] at x
    exact delivery_le le_rfl hle x
  | @fork a ha l r L R x y z tz m X Y =>
    rw [Shape.height] at ht
    have hle : u ≤ t := (le_mul_of_one_le_left hu
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans ht
    rw [Shape.sum_fork]
    refine delivery_convolution (left:=fun i : b × b =>
      m k i.1 i.2 • x.out i.1) (right:=fun i => y.out i.2)
      hk (tz k) (show 0 ≤ 3*u by positivity) (show 0 ≤ 3*u by positivity)
      (by rw [min_self]; nlinarith [mul_le_mul_of_nonneg_right a.small hu])
      ?_ ?_ (residual_read hc hle k)
    · intro i
      apply Submodule.smul_mem
      apply X (le_trans (le_trans (le_trans le_self_add le_self_add) le_self_add) hc)
        (by positivity) (side_budget hu ht (le_max_left _ _))
      intro p v
      rw [← h.path_step D a ha]
      exact hm (.inl p) v
    · intro i
      apply Y (le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) hc)
        (by positivity) (side_budget hu ht (le_max_right _ _))
      intro p v
      rw [← h.path_step D a ha]
      exact hm (.inr p) v

#print axioms sum_delivery
end Circuit
end ErdosWoods.Comparison.Orders.Tree
