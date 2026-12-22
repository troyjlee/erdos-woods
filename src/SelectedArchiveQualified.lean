import SelectedArchiveResonance
import SelectedArchiveFamily

/-! # A prime sum becomes the conditional cost of an old marker -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Jets Real
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ σ : Gal(K/ℚ)} {D B : Band}
open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
  {j : s.Leaf} {i : b}

namespace Archive
open NeutralSubstitution Finset
variable {n : ℕ} {z : Raw K b A q} {r : ℝ} {α : Type}

/-- Visible part of one old label under the current supply. -/
def offered (C : α → Band) (S₀ : Finset α) (D : Band) (hn : 0 < n)
    (p : Nat.Primes) := ∑ a ∈ S₀, reward (C a) D hn p

omit [Finite X] [Nonempty X] in
theorem earned {h : ℝ} (hn : 0 < n) (hk : 0 < κ) (C : α → Band) (S₀ : Finset α)
    (hc : ∀ a ∈ S₀, ∀ b ∈ S₀, ∀ x ∈ C a, x ∈ C b → a = b)
    (hd : ∀ a ∈ S₀, 1 / (C a).lo ≤ h)
    (ht : h * (log v.resPrime.val / v.resPrime.val) ≤ t)
    (hs : ∀ a ∈ S₀, ∃ τ B, twist v τ = σ ∧ z.line j τ B t ≤ S ∧
      (C a).scale κ hk ≤ B) :
    Earns v κ t S z j σ (D.scale κ hk) (offered C S₀ D hn v.resPrime) := by
  let p := v.resPrime
  let f (i : Fin n) (a : α) :=
    if p ∈ denominators (C a) (segment D hn i) then log p.val * (segment D hn i).width else 0
  refine ⟨Fin n,inferInstance,fun i => (segment D hn i).scale κ hk,fun i => ∑ a ∈ S₀, f i a,
    ⟨⟨0,hn⟩⟩,?_,?_,?_,?_⟩
  · intro x hx
    simp only [Band.mem_scale] at hx ⊢
    exact mesh_cover D hn _ hx
  · simpa only [Band.len_scale] using! mesh_len D hn
  · intro i
    dsimp only
    by_cases e : ∃ a ∈ S₀, p ∈ denominators (C a) (segment D hn i)
    · right
      obtain ⟨a,ha,hp⟩ := e
      have hu : ∀ b ∈ S₀, b ≠ a → f i b = 0 := by
        intro d h' hd'
        refine ite_eq_right fun hp' => hd' ?_
        have h₀ : (segment D hn i).lo ∈ segment D hn i := ⟨le_rfl,(segment D hn i).lt⟩
        exact hc d h' a ha _ ((Band.mem_scale ..).mp (denominators_band hp' h₀))
          ((Band.mem_scale ..).mp (denominators_band hp h₀))
      rw [sum_eq_single_of_mem a ha hu,show f i a = log p.val * (segment D hn i).width from ite_eq_left hp,Band.width_scale]
      refine ⟨by dsimp [p]; field_simp,?_⟩
      obtain ⟨τ,B,eτ,eB,hB⟩ := hs a ha
      have pp := prime_pos p
      have hget : ∀ w ∈ (segment D hn i).scale κ hk, (w/p.val)/κ ∈ C a := by
        intro w hw
        rw [div_right_comm]
        exact (Band.mem_scale ..).mp (denominators_band hp ((Band.mem_scale ..).mp hw))
      refine ⟨τ,B,eτ,eB,fun w hw => hB ((Band.mem_scale ..).mpr (hget w hw)),?_⟩
      intro w hw
      have hw' := (hget w hw)
      have hw₀ := ((segment D hn i).scale κ hk).mem_pos hw
      apply le_trans _ ht
      calc
        _ = 1 / ((w/p.val)/κ) * (log p.val / p.val) := by dsimp [p] at *; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((one_div_le_one_div_of_le (C a).pos hw'.1).trans (hd a ha))
            (div_nonneg (prime_log_pos _).le pp.le)
    · exact Or.inl (sum_eq_zero fun a ha => ite_eq_right fun hp => e ⟨a,ha,hp⟩)
  · unfold offered reward
    rw [sum_comm]

#print axioms earned
end Archive
end ErdosWoods.Comparison.Orders.Tree
