import SpectralPoolPlaces

/-!
# One short section for every auxiliary place and a prescribed jet modulus
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Auxiliary.Pool
open NumberField Finset Module Real Filter
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Width
open scoped Classical
variable {I : Type} [Fintype I] {G : ℕ} (P : Pool I G)
  (K : Type) [Field K] [NumberField K]

variable {p : Nat.Primes}

theorem away (hg : 1 ≤ G) (hp : (G:ℝ)^6 < log p.val) (j : P.Places K) :
    (P.atPlace K j).resPrime.val < p.val := by
  rw [P.rational]
  have h' : log (P.Q j.1).val < log p.val :=
    ((P.upper j.1).trans (pow_le_pow_right₀ (by exact_mod_cast hg) (by decide : 3 ≤ 6))).trans_lt hp
  by_contra! h
  have hpos := p.property.pos
  exact h'.not_ge (log_le_log (by positivity) (by exact_mod_cast h))

theorem section_bound (hg : 1 ≤ G) (hp : (G:ℝ)^6 < log p.val)
    (l : ℕ) (x : ModO K (p.val^l) × (∀ j, Res (P.atPlace K j))) :
    ∃ y : 𝓞 K, modO (p.val^l) y = x.1 ∧ (∀ j, Res.red (P.atPlace K j) y = x.2 j) ∧
      ∀ σ : K →+* ℂ, ‖σ (y:K)‖ ≤ exp (l * log p.val + (G:ℝ)^6 + overhead K) := by
  let n := ∏ i, (P.Q i).val
  have hn : 0 < n := prod_pos fun i _ => (P.Q i).property.pos
  have ha (j : P.Places K) : ¬ (P.atPlace K j).resPrime.val ∣ p.val^l := by
    intro h
    have h' := (P.atPlace K j).resPrime.property.dvd_of_dvd_pow h
    exact (P.away K hg hp j).ne (((Nat.dvd_prime p.property).mp h').resolve_left
      (P.atPlace K j).resPrime.property.ne_one)
  have hb (j : P.Places K) : (P.atPlace K j).resPrime.val ∣ n := by
    rw [P.rational]
    exact dvd_prod_of_mem (fun i => (P.Q i).val) (mem_univ j.1)
  obtain ⟨y,hy,he,hs⟩ := short_lift (P.places_injective K) (pow_pos p.property.pos l) hn ha hb x
  refine ⟨y,hy,he,fun σ => (hs σ).trans (exp_le_exp.mpr ?_)⟩
  rw [Nat.cast_pow,log_pow]
  exact add_le_add_left (add_le_add_right P.budget _) _

#print axioms section_bound

end ErdosWoods.Comparison.Orders.Auxiliary.Pool
