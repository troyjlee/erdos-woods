import OrdersPrefixReady

/-! # Conditions on the stage independent of the chosen reading system -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

open Sweep.Bands
variable {S : Setup K D s m B ε}
    {R : Type} [Fintype R]

structure Setup.PrefixRoom (S : Setup K D s m B ε) (G : ℕ) : Prop where
  range : S.RangeRoom G
  large : D ≤ G
  extra : Auxiliary.overhead K ≤ G
  free : ∀ v : FinPlace K, G < v.resPrime.val → v.abv (discr K) = 1

theorem Setup.prefix_eventually (S : Setup K D s m B ε) :
    ∀ᶠ G : ℕ in atTop, S.PrefixRoom G := by
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have he : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one hd)
  let small := (eventually_cofinite.mp he).toFinset
  filter_upwards [S.range_eventually,eventually_ge_atTop D,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Auxiliary.overhead K)),
      eventually_ge_atTop (small.sup fun v => v.resPrime.val)] with G hr hD hK hG
  refine ⟨hr,hD,hK,?_⟩
  intro v hv
  by_contra h
  have hm : v ∈ small := by simp [small,h]
  exact (not_le_of_gt hv) ((Finset.le_sup (f:=fun v => v.resPrime.val) hm).trans hG)

#print axioms Setup.prefix_eventually
end ErdosWoods.Comparison.Orders.Tree.Tuning
