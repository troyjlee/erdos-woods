import SpectralArea

/-!
# Subdivision removing contacts within a single arithmetic channel

Integer cuts suffice. Distinct local levels in the same panel
differ by at least a factor of two, so a global interval between
successive integers contains at most one of them. The joint packet
still has all its cross contacts.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical
variable {s : Size} (A : Layout s)

def integers (H : ℝ) : Finset ℝ := (range (⌊H⌋₊+1)).image Nat.cast

def Narrow : Prop :=
  ∀ I : A.Piece, ∀ x ∈ I.val, ∀ y ∈ I.val, y < 2*x

theorem narrow (h : integers A.domain.hi ⊆ A.extra) : A.Narrow := by
  intro I x hx y hy
  have hx1 : 1 ≤ x := A.start ▸ (A.cells.under _ I.property hx).1
  have hle : ⌊y⌋₊ ≤ ⌊A.domain.hi⌋₊ := Nat.floor_mono (A.cells.under _ I.property hy).2.le
  have hcut : (⌊y⌋₊:ℝ) ∈ Haar.endpoints s ∪ A.extra :=
    mem_union_right _ (h (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hle))))
  have he := ((A.cells.clean _ I.property).test hy hx hcut).mp
    (Nat.floor_le (I.val.mem_pos hy).le)
  linarith only [he,hx1,Nat.lt_floor_add_one y]

theorem make_narrow (H : ℝ) (hi : (limit s:ℝ) ≤ H) (extra : Finset ℝ) :
    (make s H hi (integers H ∪ extra)).Narrow :=
  narrow _ subset_union_left

theorem single_hit (h : A.Narrow) {I : A.Piece} {p : Nat.Primes} {u : ℝ} {i k : ℕ}
    (hi : i ∈ A.hits p u I) (hk : k ∈ A.hits p u I) : ¬ i < k := by
  intro e
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hk).2
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (I.val.mem_pos h1).le (pow_pos (by exact_mod_cast p.prop.pos) _)
  have hp : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.two_le
  refine (h I _ h1 _ h2).not_ge ?_
  calc
    _ ≤ (p.val:ℝ) * ((p.val:ℝ)^i*u) :=
      mul_le_mul_of_nonneg_right hp (I.val.mem_pos h1).le
    _ = (p.val:ℝ)^(i+1)*u := by rw [pow_succ',mul_assoc]
    _ ≤ (p.val:ℝ)^k*u :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) hu

end ErdosWoods.Comparison.Orders.Discount.Layout
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


theorem channel_contacts (h : A.Narrow) (B : Band) (a : Channel A E n) :
    let U := r.channels v A D t n Y
    Jet.contacts D.Q (U.depth B a) (U.index B a) U.slot = 0 := by
  let U := r.channels v A D t n Y
  have no_pair (x z : Position E) (hx : x ∈ U.index B a) (hz : z ∈ U.index B a) :
      ¬ x < z := by
    dsimp only [U,channels] at hx hz
    split at hx
    next he =>
      rw [ite_eq_left he] at hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hz
      rw [indexOf_lt]
      exact A.single_hit h hi hk
    next => simp at hx
  apply sum_eq_zero
  intro z hz
  apply sum_eq_zero
  intro x hx
  obtain ⟨hx,hxz⟩ := mem_filter.mp hx
  exact (no_pair x z hx hz hxz).elim

theorem channel_fee (h : A.Narrow) (B : Band) :
    (r.channels v A D t n Y).fee B = 0 :=
  sum_eq_zero fun a _ => r.channel_contacts v A D t n Y h B a

#print axioms channel_fee
end ErdosWoods.Comparison.Orders.Radicals
