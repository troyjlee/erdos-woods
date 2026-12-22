import OrdersBothAxes
import OrdersWheel

/-!
# Integral representatives for independent two-column pole data

One cell is a single prime-length interval in one trace column. Entries at
different labels belonging to that column may use different integral
matrices. The neutral depth only depends on the masses of the cells.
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
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
open Jets
variable {t₀ : ℚ} (r₀ : Radicals t₀ K) (σ : Gal(K/ℚ))

structure Sheet (K : Type) [Field K] [NumberField K] (ι : Type) where
  col : ι → Bool
  band : ι → Band
  apart : ∀ i j, col i = col j → ∀ u : ℝ, u ∈ band i → u ∈ band j → i = j
  main : ι → ℕ
  offset : ι → ℕ
  mark : Gal(K/ℚ) → ι → Pairing (𝓞 K)
  ne : ∀ τ i, (mark τ i).det ≠ 0
  basis : FinPlace K → Pairing (𝓞 K)
  det : ∀ v, (basis v).det = 1
  shift : FinPlace K → ℝ
  pos : ∀ v, 0 ≤ shift v
  /-- True selects the fourth-root character. False selects the trace. -/
  hand : Bool := false

namespace Sheet
variable (Y : Sheet K ι)

def ledger (Y : Sheet K ι) (r₀ : Radicals t₀ K) (σ : Gal(K/ℚ)) : Ledger (ι × Bool) where
  band i := Y.band i.1
  cls i := progression Y.hand (axis r₀ σ Y.hand) (Y.col i.1) i.2
  unit i := by generalize axis r₀ σ Y.hand = a; cases Y.hand <;> cases a <;> cases Y.col i.1 <;> cases i.2 <;> decide
  low i := by generalize axis r₀ σ Y.hand = a; cases Y.hand <;> cases a <;> cases Y.col i.1 <;> cases i.2 <;> decide
  apart i j hc u hu hw := by
    obtain ⟨e,e'⟩ := (progression_eq ..).mp hc
    exact Prod.ext (Y.apart i.1 j.1 e u hu hw) e'

def mass (q : ι → ℕ) := ∑ i, q i * (Y.band i).width

theorem target (q : ι → ℕ) :
    (Y.ledger r₀ σ).target (fun i => q i.1) = Y.mass q / 2 := by
  rw [Ledger.target,Fintype.sum_prod_type,mass,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  dsimp only [ledger]
  ring

def gain (n : ℕ) := Y.mass Y.offset / 2 + n * (Y.mass Y.main / 4)

def flag (n : ℕ) (v : FinPlace K) : Flag K (Rows n) where
  basis := rho n (Y.basis v)
  weight k := (2*(k.val:ℝ)-n) * Y.shift v

def pole (n : ℕ) (τ : Gal(K/ℚ)) (i : ι) (k : Rows n) : Pole K (Rows n) where
  label := τ
  band := Y.band i
  order := Y.offset i + k.val * Y.main i
  row := rho n (Y.mark τ i) k

def poles (n : ℕ) : Set (Pole K (Rows n)) :=
  {z | ∃ τ i k, axis r₀ τ Y.hand = Y.col i ∧ z = Y.pole n τ i k}

theorem finite (n : ℕ) : (Y.poles r₀ n).Finite := by
  let f : (Gal(K/ℚ) × ι × Rows n) → Pole K (Rows n) :=
    fun j => Y.pole n j.1 j.2.1 j.2.2
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨τ,i,k,_,rfl⟩
  exact ⟨(τ,i,k),rfl⟩

theorem bound (v : FinPlace K) (x : 𝓞 K) : v.abv (Program.embed σ x) ≤ 1 := by
  have h : Program.embed σ x = (galRestrict ℤ ℚ K (𝓞 K) σ x:K) :=
    (algebraMap_galRestrict_apply ℤ σ x).symm
  rw [h]
  exact v.abv_le_one _

theorem map_det (M : Pairing (𝓞 K)) :
    (M.map (Program.embed σ)).det = Program.embed σ M.det := by
  simp only [Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]

def anchor (v : FinPlace K) : Anchor K where
  basis := (Y.basis v).map (Program.embed σ)
  det := by rw [map_det,Y.det,map_one]
  integral w i k := bound σ w _
  shift := Y.shift v
  pos := Y.pos v

theorem regular :
    ∀ᶠ v : FinPlace K in cofinite, ∀ i τ, v.abv ((Y.mark τ i).map (Program.embed σ)).det = 1 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun τ => ?_
  refine (Place.eventually_iff_fin (P:=fun v : Place K =>
    v.abv ((Y.mark τ i).map (Program.embed σ)).det = 1)).mp (Place.eventually_one ?_)
  rw [map_det]
  exact (map_ne_zero_iff σ σ.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Y.ne τ i))

variable [IsGalois ℚ K] (S : Finset (FinPlace K))

def program (Y : Sheet K ι) (r₀ : Radicals t₀ K) (σ : Gal(K/ℚ)) (S : Finset (FinPlace K)) :
    Program K (ι × Bool) where
  ledger := Y.ledger r₀ σ
  S := S
  U := Y.anchor σ
  q j := Y.main j.1
  G j v := (Y.mark (σ⁻¹ * frob v) j.1).map (Program.embed σ)
  integral _ v _ _ := bound σ v _
  unit := (Y.regular σ).mono fun _ h j => h j.1 _

omit [IsGalois ℚ K] in
theorem gain_eq (n : ℕ) :
    (Y.program r₀ σ S).gain (fun j => Y.offset j.1) n = Y.gain n := by
  change (Y.ledger r₀ σ).target _ + (n:ℝ) * ((Y.ledger r₀ σ).target
    (fun j => Y.main j.1) / 2) = _
  rw [target,target,gain]
  ring

theorem compatible (n : ℕ) :
    (Y.program r₀ σ S).Compatible (fun j => Y.offset j.1) n (Y.flag n) (Y.poles r₀ n) σ where
  basis _ _ := rho_map _ _ _
  shifts _ _ _ := rfl
  allowed := by
    filter_upwards [frob_axis r₀ σ Y.hand] with v h
    intro D j hj k
    refine ⟨Y.pole n (σ⁻¹ * frob v) j.1 k,
      ⟨_,_,_,h _ _ (Finset.mem_filter.mp hj).2,rfl⟩,
      ⟨by simp [pole,twist],(Y.ledger r₀ σ).active hj⟩,rfl,?_⟩
    intro l
    exact congrArg (fun M => M k l) (rho_map n (Program.embed σ) (Y.mark (σ⁻¹ * frob v) j.1))

end Sheet
#print axioms Sheet.compatible
end ErdosWoods.Comparison.Orders.Discount
