import SelectedArchiveQualified
import SelectedPlaces

/-! # Averaging translated symbols instead of prescribing Frobenius classes -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open OAI.NumberTheory.Beal NeutralSubstitution Real Filter Finset
open scoped Topology Classical
variable {ε κ t : ℝ} {n : ℕ} {I D : Band}

open NumberField OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Selected
open Jets

variable {K : Type} [Field K] [NumberField K]

def pool (K : Type) [Field K] [NumberField K] (U : Finset Nat.Primes) :=
  U.biUnion fun p => pPlaces K p.val

@[simp] theorem mem_pool {U : Finset Nat.Primes} {v : FinPlace K} :
    v ∈ pool K U ↔ v.resPrime ∈ U := by
  rw [pool,mem_biUnion]
  constructor
  · rintro ⟨p,hp,hv⟩
    rwa [show v.resPrime = p from Subtype.ext (mem_pPlaces.mp hv)]
  · intro h
    exact ⟨_,h,mem_pPlaces.mpr rfl⟩

theorem pool_sum (U : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ v ∈ pool K U, v.place.weight*f v.resPrime = ∑ p ∈ U, f p := by
  rw [pool,sum_biUnion]
  · refine sum_congr rfl fun p _ => ?_
    calc
      _ = ∑ v ∈ pPlaces K p.val, v.place.weight*f p :=
        sum_congr rfl fun v hv => by rw [show v.resPrime = p from Subtype.ext (mem_pPlaces.mp hv)]
      _ = _ := by rw [←sum_mul,prime_mass K p.property,one_mul]
  · intro p _ q _ ne
    refine disjoint_left.mpr fun v hp hq => ne ?_
    exact Subtype.ext ((mem_pPlaces.mp hp).symm.trans (mem_pPlaces.mp hq))

def demand (v : FinPlace K) (σ : Gal(K/ℚ)) : Equiv.Perm Gal(K/ℚ) :=
  Equiv.mulLeft (σ * frob v)⁻¹

theorem rotates (v : FinPlace K) (σ ρ : Gal(K/ℚ)) :
    twist v (ρ * (demand v σ ρ)⁻¹) = σ := by
  change (ρ * ((σ * frob v)⁻¹ * ρ)⁻¹) * (frob v)⁻¹ = σ
  group

variable {α : Type} (C : α → Band) (A : Gal(K/ℚ) → Finset α)
  (D : Band) (hn : 0 < n) (σ : Gal(K/ℚ))

def dividend (ρ : Gal(K/ℚ)) (v : FinPlace K) :=
  offered C (A (demand v σ ρ)) D hn v.resPrime

theorem dividend_exact (U : Finset Nat.Primes) :
    ∑ ρ, ∑ v ∈ pool K U, v.place.weight * dividend C A D hn σ ρ v =
      ∑ g, ∑ i ∈ A g, ∑ p ∈ U, reward (C i) D hn p := by
  rw [sum_comm]
  calc
    _ = ∑ p ∈ U, ∑ g, offered C (A g) D hn p := by
      rw [←pool_sum (K:=K)]
      refine sum_congr rfl fun v _ => ?_
      rw [←mul_sum]
      exact congrArg (v.place.weight * ·)
        (Equiv.sum_comp (demand v σ) (fun g => offered C (A g) D hn v.resPrime))
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_comm

theorem dividend_bound {B : Band} (hb : ∀ i, C i ≤ B)
    (hr : ∀ i, Rich D hn ε (C i))
    {U : Finset Nat.Primes} (hs : remote B D ⊆ U) :
    D.len * ((1-ε) * ∑ g, ∑ i ∈ A g, (C i).width) ≤
      ∑ ρ, ∑ v ∈ pool K U, v.place.weight * dividend C A D hn σ ρ v := by
  rw [dividend_exact]
  simp only [mul_sum]
  exact sum_le_sum fun g _ => sum_le_sum fun i _ => (hr i).sum (hb i) hs

#print axioms dividend_bound
end ErdosWoods.Comparison.Orders.Tree.Archive
