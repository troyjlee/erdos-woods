import OrdersListeners

/-!
# A triangular criterion for neutral supply

Deep difference taps and packets with current markers are sufficient to
recover any leading restriction modulo the preceding depth blocks. The
relation may involve a nonzero integral denominator and is checked on the
finite alphabet, before any choice of prime or lab.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}
variable [Finite X] [Nonempty X] [Fintype J]
variable {τ : Gal(K/ℚ)} {n : ℕ} {T R : Test K A} {z z' : X → 𝓞 K}
namespace Family
variable (Y : Family K A I) {j : J} {s : Pole K (I j)} {hk : 0 < κ} {δ : ℝ}

def line (s : Pole K (I j)) (x : X) : 𝓞 K := ∑ k, s.row k * Y.signal j x k

def earlier (Y : Family K A I) (j : J) (δ : ℝ) : Set (X → 𝓞 K) :=
  {z | ∃ j' k, Y.depth j + δ ≤ Y.depth j' ∧ z = fun x => Y.signal j' x k}

theorem depth_known (T : Test K A) (j : J) (k : I j) {t : ℝ} (h : t ≤ Y.depth j) :
    Tapped (T + Y.direct 0) Y.cut κ t (fun x => Y.signal j x k) := by
  intro v a ha _ L W x hx
  rw [map_add,Test.read_add,World.sees_sup] at hx
  exact ((Y.scaled hx.2.assigns a).mp hx.2 j k).mono (mul_le_mul_of_nonneg_left h ha.le)

theorem line_known (T : Test K A) (s : Pole K (I j)) (h : 0 ≤ Y.depth j) :
    Tapped (T + Y.direct 0) Y.cut κ 0 (Y.line s) := by
  intro v a ha hb L W x hx
  exact World.hasTapMod_pointwise_sum
    (x:=fun k i w => s.row k * Y.signal j (x i w) k)
    fun k _ => (Y.depth_known T j k h v a ha hb L W x hx).mul_left _

def accessible (T : Test K A) (hk : 0 < κ) (δ : ℝ) (s : Pole K (I j)) :=
  streams T Y.cut κ s.label (s.band.scale κ hk) s.order (Y.depth j + δ) ⊔
    Submodule.span (𝓞 K) (Y.earlier j δ)

theorem accessible_le (T : Test K A) (hk : 0 < κ) (δ : ℝ) (s : Pole K (I j)) :
    Y.accessible T hk δ s ≤ streams (T + Y.direct 0) Y.cut κ s.label
      (s.band.scale κ hk) s.order (Y.depth j + δ) := by
  refine sup_le (le_trans le_sup_left streams_add) (Submodule.span_le.mpr ?_)
  rintro _ ⟨j',k,h,rfl⟩
  exact (Y.depth_known T j' k h).supply

def Routed (T : Test K A) (hk : 0 < κ) (δ : ℝ) (s : Pole K (I j)) :=
  ∃ d : 𝓞 K, d ≠ 0 ∧ d • Y.line s ∈ Y.accessible T hk δ s

theorem routed_at (h : 0 ≤ Y.depth j) (hb : 0 < s.order → Y.Routed T hk δ s) :
    ∀ᶠ v in cofinite, ListensAt (T + Y.direct 0) Y.cut κ s.label (s.band.scale κ hk)
      s.order (Y.depth j + δ) (Y.line s) v := by
  have h₀ : Tapped (T + Y.direct 0) Y.cut κ 0 (Y.line s) := Y.line_known T s h
  rcases Nat.eq_zero_or_pos s.order with hz|hz
  · rw [hz]
    exact h₀.zero
  obtain ⟨d,hd,hh⟩ := hb hz
  exact h₀.clear hd (Y.accessible_le T hk δ s hh)

theorem routed {P₀ : ∀ j, Set (Pole K (I j))}
    (h : ∀ j, 0 ≤ Y.depth j) (hp : ∀ j, (P₀ j).Finite)
    (hb : ∀ j, ∀ s ∈ P₀ j, 0 < s.order → Y.Routed T hk δ s) :
    ∀ᶠ v in cofinite, Y.Supply T hk P₀ δ v := by
  have hall : ∀ᶠ v in cofinite, ∀ j, ∀ s : P₀ j, ListensAt (T + Y.direct 0) Y.cut κ
      s.val.label (s.val.band.scale κ hk) s.val.order (Y.depth j + δ) (Y.line s.val) v := by
    refine eventually_all.mpr fun j => ?_
    let : Finite (P₀ j) := (hp j).to_subtype
    exact eventually_all.mpr fun s => Y.routed_at (h j) (hb j s.val s.property)
  filter_upwards [hall] with v hv
  intro a ha hb L W x hx j s hs
  exact hv j ⟨s,hs⟩ a ha hb L W x hx

end Family
#print axioms Family.routed
end ErdosWoods.Comparison.Orders.Discount
