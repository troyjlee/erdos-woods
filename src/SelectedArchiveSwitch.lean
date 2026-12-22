import SelectedArchiveReceive
/-! # Interchange the reserve coordinates of otherwise independent experiments -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
open Filtration (Column)
open ErdosWoods.Comparison.Orders.Metric
variable {K : Type} [Field K] [NumberField K] {I : Sector}
  {α m : Type} [Fintype α] [Fintype m]
  {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series}

variable {Z : Type} [Fintype Z] [Nonempty Z] {R : Env Z}
  {M₀ M₁ M₂ : Machine K (A.prod R) (α × m) γ N}
  {F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))}
  {B : Matrix (Column N) (Column N) (𝓞 K)}

def switch (A : Env X) (R : Env Z) : Exchange (A.prod R) where
  swap :=
    { toFun := fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2))
      invFun := fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  iso _ _ _ := by simp only [Env.prod_rel,Equiv.coe_fn_mk]; tauto

structure Paired (L : ScaledModel v κ)
    (M₀ M₁ M₂ : Machine K (A.prod R) (α × m) γ N) : Prop where
  first : ∃ S : Test K A, (revenue M₀).read L = (S.pull Env.local_fst).read L
  second : ∃ S : Test K R, (revenue M₁).read L = (S.pull Env.local_snd).read L
  cut : ∃ I, M₀.cut = .full I
  cut₁ : M₁.cut = M₀.cut
  cut₂ : M₂.cut = M₀.cut
  d₁ : M₁.d = M₀.d
  d₂ : M₂.d = M₀.d
  step : M₂.U = M₀.U
  time : M₂.t = M₀.t
  modulus : M₁.modulus = M₀.modulus
  width : M₁.prefixDepth = M₀.prefixDepth
  pair : ∀ i (x y : X × Z), M₂.signal i (x.1,y.2) =
    M₀.signal i x + M₁.signal i y

local notation "pair" => switch A R
local notation "rev0" => revenue M₀
local notation "rev1" => revenue M₁
local notation "rows" => bridge M₂ F
local notation "inter" => revenue M₀ + revenue M₁ + bridge M₂ F
open Discount.Exchange

theorem Paired.recovered (M : Paired L M₀ M₁ M₂) :
    (pair).Recovered (rev0 + rev1 + rows) 0 L ((rev1).read L) := by
  intro W z hz
  obtain ⟨S,hs⟩ := M.second
  have he := ((pair).mixed_iff W).mp hz
  rw [Test.read_add,Test.read_add,World.sees_sup,World.sees_sup] at he
  have hp := he.2.1.1.2
  rw [hs,Test.read_pull,World.sees_comap (.of_forall fun _ => Env.local_snd)] at hp ⊢
  exact ⟨hz.assigned.2,hp.2⟩

theorem Paired.original (M : Paired L M₀ M₁ M₂)
    {z : W.Val (fun _ => (X × Z) × (X × Z))}
    (hz : (pair).Mixed L (rev0 + rev1 + rows) 0 W z) :
    W.Sees ((rev0).read L) (left W z) := by
  obtain ⟨S,hs⟩ := M.first
  have he := ((pair).mixed_iff W).mp hz
  rw [Test.read_add,Test.read_add,World.sees_sup,World.sees_sup] at he
  have hp := he.2.1.1.1
  rw [hs,Test.read_pull,World.sees_comap (.of_forall fun _ => Env.local_fst)] at hp ⊢
  exact ⟨hz.assigned.1,hp.2⟩

end ErdosWoods.Comparison.Orders.Tree.Polar
