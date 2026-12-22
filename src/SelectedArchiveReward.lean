import SelectedArchiveRemote

/-! # Prime sums for a finite family of possible current positions -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open OAI.NumberTheory.Beal NeutralSubstitution Real Filter Finset
open scoped Topology Classical
variable {ε κ t : ℝ} {n : ℕ} {I D : Band}


def reward (I D : Band) (hn : 0 < n) (p : Nat.Primes) :=
  ∑ i : Fin n, if p ∈ denominators I (segment D hn i)
    then log p.val * (segment D hn i).width else 0

theorem contains_denominator {p : Nat.Primes} {B : Band} (hi : I ≤ B)
    {hn : 0 < n} {i : Fin n} (hp : p ∈ denominators I (segment D hn i)) :
    p ∈ remote B D := by
  have hx : (segment D hn i).lo ∈ segment D hn i := ⟨le_rfl, (segment D hn i).lt⟩
  exact remote_hit (segment_le D hn i hx)
    (hi ((Band.mem_scale ..).mp (denominators_band hp hx)))

theorem reward_sum {U : Finset Nat.Primes} {B : Band} (hn : 0 < n)
    (hi : I ≤ B) (hs : remote B D ⊆ U) :
    ∑ p ∈ U, reward I D hn p =
    ∑ i : Fin n, denLog I (segment D hn i) * (segment D hn i).width := by
  unfold reward
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, denLog, sum_mul]
  congr 1
  ext p
  exact mem_filter.trans ⟨And.right, fun hp => ⟨hs (contains_denominator hi hp),hp⟩⟩

theorem reward_limit (h : PrimeEstimate.Result) (I : Band) (hε : 0 < ε)
    (ℓ : ℝ) (hℓ : 0 < ℓ) : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    ∀ᶠ M : ℝ in atTop, ∀ D : Band, D.len = ℓ → M ≤ D.lo →
      ℓ*((1-ε)*I.width) ≤
        ∑ i : Fin n, denLog I (segment D hn i) * (segment D hn i).width := by
  have ht : Tendsto (fun n : ℕ => ℓ/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (segment_mass h I hε)] with n he
  intro hn
  have hpos : 0 < ℓ / (n:ℝ) := div_pos hℓ (by exact_mod_cast hn)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (he hpos)
  filter_upwards [eventually_ge_atTop (exp t)] with M hM
  intro D hD hL
  have hl : meshSize D n = ℓ/n := congrArg (· / (n:ℝ)) hD
  rw [←hD,←mesh_len D hn, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h₀ : t ≤ log D.lo + i.val*meshSize D n :=
    le_add_of_le_of_nonneg ((le_log_iff_exp_le D.pos).mpr (hM.trans hL))
      (mul_nonneg (Nat.cast_nonneg _) (mesh_pos D hn).le)
  rw [segment_len,hl,segment]
  simp only [hl] at h₀ ⊢
  exact ht _ h₀

#print axioms reward_limit
end ErdosWoods.Comparison.Orders.Tree.Archive
