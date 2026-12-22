import SelectedPeriods
import RelativeOrdinary
import SpectralPrices

/-!
# Evaluating the aggregate contact of the two order functions

At the ramified primes every branch pair contributes half a unit.
Otherwise only the matching pairs contribute. Terms beyond the range
of the precomputed prime powers vanish by support of the columns.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open Finset ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Four.Spectral.Contacts
open Relative (contactVal)
open scoped Classical

variable (s : Size)

theorem pair_sum (p q : ℕ) :
    (∑ b : Bool, ∑ c : Bool, contactVal p q b c * (T s (power b) (power c) q:ℝ)) =
      (Finite.pair s p q:ℝ) := by
  simp only [Fintype.sum_bool,contactVal,Finite.pair,power,ite_true,Bool.false_eq_true,
    ite_false,iff_true,iff_false]
  by_cases hp : p ≤ 3
  · simp [hp]; ring
  by_cases he : q%12=1 ∨ q%12=11 <;> simp [hp,he] <;> ring

theorem pair_vanish {p q : ℕ} (hq : limit s ≤ q) : Finite.pair s p q = 0 := by
  have hp1 : 1 = 1 ∨ 1 = (5:ℕ) := .inl rfl
  have hp5 : 5 = 1 ∨ 5 = (5:ℕ) := .inr rfl
  simp [Finite.pair,disjoint hq hp1 hp1,disjoint hq hp1 hp5,
    disjoint hq hp5 hp1,disjoint hq hp5 hp5]

variable (p : Nat.Primes)

theorem gaps_eq :
    (∑ e ∈ range 10, (Finite.pair s p.val (p.val^(e+1)):ℝ)) = Prices.shiftsAt s p.val := by
  let f := fun e : ℕ => (p.val,e+1)
  let g := fun v : ℕ × ℕ => (Finite.pair s v.1 (v.1^v.2):ℝ)
  let S := (powers s).toFinset.filter (fun v => p.val = v.1)
  have eq : Prices.shiftsAt s p.val = ∑ v ∈ S, g v := by
    rw [Prices.shiftsAt,← List.sum_toFinset _ (powers_nodup s)]
    exact (sum_filter (fun v : ℕ × ℕ => p.val = v.1) g).symm
  have sub : S ⊆ (range 10).image f := by
    rintro ⟨l,e⟩ hv
    obtain ⟨hm,hl⟩ := mem_filter.mp hv
    change p.val = l at hl
    subst l
    have ht := List.mem_toFinset.mp hm
    have hp := (powers_mem.mp ht).2.1
    simp only [powers,List.mem_filter,List.mem_product,List.mem_range] at ht
    exact mem_image.mpr ⟨e-1,mem_range.mpr (by omega),Prod.ext rfl (by change e-1+1=e; omega)⟩
  rw [eq,sum_subset sub]
  · rw [sum_image (show Set.InjOn f (range 10 : Finset ℕ) by
      intro i _ j _ he
      exact Nat.succ.inj (congrArg Prod.snd he))]
  · intro x hx nx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    have outside : limit s < p.val^(e+1) := by
      by_contra! he
      exact nx (mem_filter.mpr ⟨List.mem_toFinset.mpr
        (powers_mem.mpr ⟨p.prop,Nat.succ_pos e,he⟩),rfl⟩)
    change (Finite.pair s p.val (p.val^(e+1)):ℝ) = 0
    rw [pair_vanish s outside.le,Rat.cast_zero]

def pairPeriod (e : ℕ) (u : ℝ) :=
  ∑ b : Bool, ∑ c : Bool,
    contactVal p.val (p.val^e) b c * overlapPeriod s p b c e u

def contactPeriod (u : ℝ) :=
  Local.delta p.val * overlapPeriod s p false true 0 u +
    ∑ e ∈ range 10, pairPeriod s p (e+1) u

theorem pairPeriod_total (e : ℕ) :
    Total 1 p.val (pairPeriod s p e) (Finite.pair s p.val (p.val^e):ℝ) := by
  rw [← pair_sum]
  refine Total.sum _ (fun b u => ∑ c : Bool, contactVal p.val (p.val^e) b c *
      overlapPeriod s p b c e u) _ (fun b _ => ?_)
  exact Total.sum _ (fun c u => contactVal p.val (p.val^e) b c *
    overlapPeriod s p b c e u) _ fun c _ => (overlapPeriod_total s p b c e).scale _

theorem contactPeriod_total :
    Total 1 p.val (contactPeriod s p) (Prices.contact s p.val) := by
  rw [Prices.contact,← gaps_eq]
  have h := (overlapPeriod_total s p false true 0).scale (Local.delta p.val)
  rw [pow_zero] at h
  exact h.add (Total.sum _ (fun e => pairPeriod s p (e+1))
    (fun e => (Finite.pair s p.val (p.val^(e+1)):ℝ)) (fun e _ => pairPeriod_total s p (e+1)))

#print axioms contactPeriod_total
end ErdosWoods.Comparison.Orders.Haar
