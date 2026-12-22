import OrdersStream

/-!
# Simultaneous supply is a module of integral functions

The module includes deeply tapped signals and any integral combination of
marked packet coordinates, with no bound on their coefficients. A row
which is already known at floor zero can be saturated without cost.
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

def ListensAt (T : Test K A) (c : Cut) (κ : ℝ) (τ : Gal(K/ℚ)) (D : Band)
    (n : ℕ) (t : ℝ) (z : X → 𝓞 K) (v : FinPlace K) :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (L : ScaledModel v κ) (W : World L.series)
    (x : W.Val (fun _ => X)), W.Sees ((T.scale a).read L) x →
      Sends L W c τ D n (a*t) (fun i w => z (x i w))

def streams (T : Test K A) (c : Cut) (κ : ℝ) (τ : Gal(K/ℚ)) (D : Band)
    (n : ℕ) (t : ℝ) : Submodule (𝓞 K) (X → 𝓞 K) where
  carrier := {z | ∀ᶠ v in cofinite, ListensAt T c κ τ D n t z v}
  add_mem' {x y} h k := by
    have h' : ∀ᶠ v in cofinite, ListensAt T c κ τ D n t x v := h
    have k' : ∀ᶠ v in cofinite, ListensAt T c κ τ D n t y v := k
    exact (h'.and k').mono fun v hv a ha hb L W x hx =>
      Sends.add (hv.1 a ha hb L W x hx) (hv.2 a ha hb L W x hx)
  zero_mem' := by
    change ∀ᶠ v in cofinite, ListensAt T c κ τ D n t 0 v
    exact Eventually.of_forall fun _ _ _ _ _ _ _ _ => Sends.zero
  smul_mem' d x h := by
    have h' : ∀ᶠ v in cofinite, ListensAt T c κ τ D n t x v := h
    exact h'.mono fun v hv a ha hb L W y hy => Sends.smul (hv a ha hb L W y hy) d

def Tapped (T : Test K A) (c : Cut) (κ t : ℝ) (z : X → 𝓞 K) :=
  ∀ v : FinPlace K, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (L : ScaledModel v κ) (W : World L.series)
    (x : W.Val (fun _ => X)), W.Sees ((T.scale a).read L) x →
      W.HasTapMod c (a*t) 0 (fun i w => z (x i w))

theorem Tapped.supply (h : Tapped T c κ t z) :
    z ∈ streams T c κ τ D n t := by
  change ∀ᶠ v in cofinite, ListensAt T c κ τ D n t z v
  exact Eventually.of_forall fun v a ha hb L W x hx => Sends.tap (h v a ha hb L W x hx)

theorem Tapped.zero (h : Tapped T c κ 0 z) :
    z ∈ streams T c κ τ D 0 t := by
  change ∀ᶠ v in cofinite, ListensAt T c κ τ D 0 t z v
  refine Eventually.of_forall fun v a ha hb L W x hx => Sends.level_zero ?_
  simpa only [mul_zero] using h v a ha hb L W x hx

theorem Tapped.clear (h : Tapped T c κ 0 z)
    {d : 𝓞 K} (hd : d ≠ 0) (hm : d • z ∈ streams T c κ τ D n t) :
    z ∈ streams T c κ τ D n t := by
  have h' : ∀ᶠ v in cofinite, ListensAt T c κ τ D n t (d • z) v := hm
  have hu : ∀ᶠ v : FinPlace K in cofinite, v.abv (τ⁻¹ d) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one ((map_ne_zero_iff τ⁻¹ τ⁻¹.injective).mpr
      (RingOfIntegers.coe_ne_zero_iff.mpr hd)))
  refine (hu.and h').mono fun v hv a ha hb L W x hx =>
    Sends.clear hv.1 ?_ (hv.2 a ha hb L W x hx)
  simpa only [mul_zero] using h v a ha hb L W x hx

theorem streams_add :
    streams T c κ τ D n t ⊔ streams R c κ τ D n t ≤ streams (T+R) c κ τ D n t := by
  refine sup_le ?_ ?_
  · intro z hz
    have h : ∀ᶠ v in cofinite, ListensAt T c κ τ D n t z v := hz
    refine h.mono fun v hv a ha hb L W x hx => hv a ha hb L W x ?_
    rw [map_add,Test.read_add,World.sees_sup] at hx
    exact hx.1
  · intro z hz
    have h : ∀ᶠ v in cofinite, ListensAt R c κ τ D n t z v := hz
    refine h.mono fun v hv a ha hb L W x hx => hv a ha hb L W x ?_
    rw [map_add,Test.read_add,World.sees_sup] at hx
    exact hx.2

#print axioms Tapped.clear
end ErdosWoods.Comparison.Orders.Discount
