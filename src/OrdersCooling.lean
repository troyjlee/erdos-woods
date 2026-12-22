import OrdersDiscount

/-!
# Cooling the tests away from the finite flag set

A place is charged only by its cooling factor. At zero factor the
auxiliary rows are integral. At a positive factor, use the available
orders separately on the pole directions they were assigned to.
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
namespace Family
variable (Y : Family K A I) (R : AuxRows K I p) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
variable (hk : 0 < κ)

variable {P₀ : ∀ j, Set (Pole K (I j))} {δ : ℝ} {a : ℝ}

def Supply (T : Test K A) (hk : 0 < κ) (P₀ : ∀ j, Set (Pole K (I j))) (δ : ℝ)
    (v : FinPlace K) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (Z : ScaledModel v κ) (W : World Z.series)
    (x : W.Val (fun _ => X)), W.Sees (((T + Y.direct 0).scale a).read Z) x →
    ∀ j p, p ∈ P₀ j → Sends Z W Y.cut p.label (p.band.scale κ hk)
      p.order (a * (Y.depth j + δ)) (p.stream (Y.channel x j))

def Afford (R : AuxRows K I p) (P₀ : ∀ j, Set (Pole K (I j))) (v : FinPlace K)
    (δ a : ℝ) : Prop :=
  ∀ j σ i k, let f := R.row j σ i k
    (∀ e, v.abv (f.value e) ≤ 1) ∨
      (0 < a ∧ Expansion (P₀ j) v σ (R.part j σ i) f ∧
        ∀ z ∈ P₀ j, z.Resonates v σ (R.part j σ i) →
          ∀ u ∈ R.part j σ i, z.amount v / u ≤ a*δ)

variable [Profiles] [IsGalois ℚ K]
variable (P : System K) (T : Test K A)

theorem outside (ht : T.Pure) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hδ : 0 ≤ δ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 < a → v.abv (discr K) = 1 ∧ Y.Supply T hk P₀ δ v)
    (hr : Afford R P₀ v δ a) :
    (P.W v κ).cost (T + Y.star R hd hk) ≤
      a * P.C.cost (T + Y.direct 0) + (1-a) * P.C.cost (T + Y.star R hd hk) := by
  refine (P.recession_scale v hk ha.2 _).trans (add_le_add ?_ le_rfl)
  rw [←P.C_scale_nonneg ha.1]
  have active : ((T + Y.direct 0).scale a).Pure := by
    rw [Test.Pure,Test.all_scale,Test.all_add]
    exact ⟨ht,Y.direct_pure _⟩
  refine le_trans ?_ (P.dom v hk active)
  refine (P.W_transfer v hk).cost_le fun Z => Read.le_iff.mpr fun W x hx => ?_
  have hx' := hx
  rw [map_add,Test.read_add,World.sees_sup] at hx'
  rw [map_add,Test.read_add]
  refine World.sees_sup.mpr ⟨hx'.1, ?_⟩
  have scaled : (Y.star R hd hk).scale a = Y.phased R hd hk (fun j => a * Y.depth j) := by
    simp only [star,phased,map_sum,Test.win,Test.scale_run]
  rw [scaled]
  refine (Y.reading R hd hk hx.assigns _).mpr fun j σ i k => ?_
  have base := (Y.scaled hx.assigns a).mp hx'.2 j
  rcases hr j σ i k with bound|⟨pos,hrow,room⟩
  · exact Form.tap σ base (.inr bound)
  obtain ⟨good,feed⟩ := hu pos
  refine hrow.read hk good (mul_nonneg ha.1 (ht' j)) (mul_nonneg ha.1 hδ) room base ?_
  intro z hz _
  rw [←mul_add]
  exact feed a pos ha.2 Z W x hx j z hz

end Family
#print axioms Family.outside
end ErdosWoods.Comparison.Orders.Discount
