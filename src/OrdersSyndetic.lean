import OrdersCoolingPlan
import OrdersStarFee
import SelectedCovering
import OAI.NumberTheory.Beal.NeutralSubstitution.Gap

/-!
# Choosing short bases at one common auxiliary prime

We need syndetic short rows for each block and each Galois conjugate
separately. No individual prime in the statement of this hypothesis
has to be picked in advance.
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

def ShortRows (S : Finset (FinPlace K)) (F : FinPlace K → Flag K r)
    (P₀ : Set (Pole K r)) (d : ℝ) (σ : Gal(K/ℚ)) (D : Band) : Prop :=
  ∃ row : r → Form K r,
    (∃ g : Matrix r r K, g * Matrix.of (fun k => (row k).value) = 1) ∧
    (∀ k (v : InfinitePlace K) e, v ((row k).value e) ≤ exp (-(D.hi*d))) ∧
    (∀ v ∈ S, ∀ k, Admissible v σ (F v) D (row k)) ∧
    ∀ v ∉ S, ∀ k, Expansion P₀ v σ D (row k)

namespace Family
variable [Fintype J]
variable (S : Finset (FinPlace K)) (F : FinPlace K → ∀ j, Flag K (I j))
variable (P₀ : ∀ j, Set (Pole K (I j))) (d : J → ℝ)

def Syndetic : Prop :=
  ∃ (g : ℝ) (hg : 0 < g), ∀ j σ, ∃ (n : ℕ) (f : Fin n → ℝ), ∀ᶠ t in atTop, ∃ i,
    ShortRows S (fun v => F v j) (P₀ j) (d j) σ (logBand hg (t+f i))

omit [Fintype J] [∀ j, Fintype (I j)] in
private theorem good_place :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp (discr_unit (K:=K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨b+1,fun p hp => ?_⟩
  obtain ⟨_ | v,he⟩ := Place.base_surjective (K:=K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  exact ⟨v,rfl,of_not_not fun hv => (lt_add_one b).not_ge (hp.trans (hb ⟨v,hv,rfl⟩))⟩

theorem choose_rows (hpnt : PrimeEstimate.Result) (h : Syndetic S F P₀ d) :
    ∃ C > (0:ℝ), ∃ z : ℝ, ∀ R : ℝ,
      ∃ w : FinPlace K, w.abv (discr K) = 1 ∧ R ≤ log w.resPrime.val ∧
        ∃ m : ℕ, (m : ℝ) ≤ C * log w.resPrime.val ∧ ∀ B : ℝ,
          ∃ U : AuxRows K I w.resPrime, U.m = m ∧
            (∀ j σ i, B ≤ (U.part j σ i).lo) ∧
            (∀ j σ i, (U.part j σ i).lo / (U.part j σ i).hi = z) ∧
            Short U d ∧
            (∀ v ∈ S, ∀ j σ i k, Admissible v σ (F v j) (U.part j σ i) (U.row j σ i k)) ∧
            ∀ v ∉ S, ∀ j σ i k, Expansion (P₀ j) v σ (U.part j σ i) (U.row j σ i k) := by
  obtain ⟨g,hg,h⟩ := h
  choose n f valid using h
  let e := Fintype.card Gal(K/ℚ)
  let A (r : J × Gal(K/ℚ)) (t : ℝ) :=
    ShortRows S (fun v => F v r.1) (P₀ r.1) (d r.1) r.2 (logBand hg t)
  obtain ⟨C,hC,hp⟩ := joint_covering hpnt (show 0 < e from Fintype.card_pos)
    (N:=fun r : J × Gal(K/ℚ) => n r.1 r.2)
    (fun r => f r.1 r.2) hg A (fun r => valid r.1 r.2)
  obtain ⟨R₀,hR₀⟩ := good_place (K:=K)
  refine ⟨C,hC,(exp g)⁻¹,fun R => ?_⟩
  obtain ⟨q,hq,m,hm,go⟩ := hp (max R R₀)
  obtain ⟨w,rfl,hu⟩ := hR₀ q ((le_max_right ..).trans hq)
  refine ⟨w,hu,(le_max_left ..).trans hq,m,hm,fun B => ?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp (tendsto_exp_atTop.eventually (eventually_ge_atTop B))
  obtain ⟨t,ok,cycle⟩ := go L
  let parts := fun (j:J) (σ : Gal(K/ℚ)) (i:Fin m) => logBand hg (t (j,σ) i)
  have sr (j : J) (σ : Gal(K/ℚ)) (i : Fin m) :
      ShortRows S (fun v => F v j) (P₀ j) (d j) σ (parts j σ i) := (ok (j,σ) i).2
  unfold ShortRows at sr
  choose row span small flag pole using sr
  exact ⟨⟨m,parts,fun j σ => cycle (j,σ),row,span⟩,rfl,
    fun j σ i => hL _ (ok (j,σ) i).1,
    fun j σ i => by
      change (parts j σ i).lo / (parts j σ i).hi = _
      unfold parts
      rw [logBand_lo,logBand_hi]
      field_simp,
    fun j σ i => small j σ i,
    fun v hv j σ i => flag j σ i v hv,
    fun v hv j σ i => pole j σ i v hv⟩

end Family
#print axioms Family.choose_rows
end ErdosWoods.Comparison.Orders.Discount
