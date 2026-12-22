import OrdersPriceSplice

/-!
# Completing many observations after a product exchange

The slots need not be independent. Each extension is charged over its
own recovered measurement, and the baseline archive is paid just once.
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
open SpectralBound
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {S E R V : Test K A}

structure Exchange (A : Env X) where
  swap : X × X ≃ X × X
  iso : (A.prod A).IsIso (A.prod A) swap

namespace Exchange
variable (B : Exchange A)

def Mixed (L : ScaledModel v κ) (R V : Test K A) (W : World L.series)
    (z : W.Val (fun _ => X × X)) : Prop :=
  W.Sees (pairRead L R V B.swap) z

abbrev left (W : World L.series) (z : W.Val (fun _ => X × X)) : W.Val (fun _ => X) :=
  fun i ω => (z i ω).1

abbrev right (W : World L.series) (z : W.Val (fun _ => X × X)) : W.Val (fun _ => X) :=
  fun i ω => (z i ω).2

theorem mixed_iff (W : World L.series) {z : W.Val (fun _ => X × X)} :
    B.Mixed L R V W z ↔
      W.Assigns (fun _ => A.prod A) z ∧
      W.Sees (R.read L) (fun i ω => (B.swap (z i ω)).1) ∧
      W.Sees (V.read L) (fun i ω => (B.swap (z i ω)).2) := by
  rw [Mixed,pairRead,World.sees_comap (.of_forall fun _ => B.iso.local),World.sees_prod]

variable {B}

theorem Mixed.assigned {z : W.Val (fun _ => X × X)} (h : B.Mixed L R V W z) :
    W.Assigns (fun _ => A) (left W z) ∧ W.Assigns (fun _ => A) (right W z) :=
  World.assigns_prod.mp h.assigns

variable (B)

/-- Data visible on the second copy after the exchange. -/
def Recovered (R V : Test K A) (L : ScaledModel v κ) (P : Local L A) : Prop :=
  ∀ (W : World L.series) (z : W.Val (fun _ => X × X)),
    B.Mixed L R V W z → W.Sees P (right W z)

/-- The original test on the first copy is available given the
complete second argument, at a finite height. -/
def Restores (R V S : Test K A) (L : ScaledModel v κ) (D : ℝ) : Prop :=
  ∀ (W : World L.series) (z : W.Val (fun _ => X × X)),
    B.Mixed L R V W z → W.At (up D) (right W z) → W.Sees (S.read L) (left W z)

variable {B}

theorem Recovered.le {P : Local L A} (h : B.Recovered R V L P) :
    P.right (fun _ => A) ≤ pairRead L R V B.swap := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [World.sees_right]
  exact ⟨hz.assigns,h W z hz⟩

theorem Restores.le {D : ℝ} (h : B.Restores R V S L D) :
    (S.read L).left (fun _ => A) ≤
      pairRead L R V B.swap ⊔
        (Read.tap (A:=fun _ => A) (up D) (fun _ => id)).right (fun _ => A) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [World.sees_left]
  rw [World.sees_sup,World.sees_right,World.sees_tap] at hz
  exact ⟨hz.1.assigns,h W z hz.1 hz.2.2.2⟩

variable {J : Type} [Fintype J]

theorem all {P : J → Local L A} (base : B.Recovered R V L (V.read L))
    (hp : ∀ j, B.Recovered R V L (P j)) :
    B.Recovered R V L (V.read L ⊔ Finset.univ.sup P) := by
  intro W z hz
  rw [World.sees_sup,World.sees_finset_sup]
  exact ⟨base W z hz,hz.assigned.2,fun j _ => hp j W z hz⟩

def combine {D : ℝ} (rst : B.Restores R V S L D) (base : B.Recovered R V L (V.read L))
    (extra : J → Test K A) (P : J → Local L A)
    (added gain : J → ℝ)
    (hp : ∀ j, B.Recovered R V L (P j))
    (paid : ∀ j, Afford ((extra j).read L) (P j) (added j - gain j)) :
    Splice L S (V + ∑ j, extra j) R V (∑ j, added j) (∑ j, gain j) where
  swap := B.swap
  iso := B.iso
  probe := V.read L ⊔ Finset.univ.sup P
  extra := Read.tap (up D) (fun _ => id)
  signal := rst.le
  reserve := (all base hp).le
  upgrade := by
    rw [← Finset.sum_sub_distrib,Test.read_add,Test.read_sum,sup_comm]
    refine (Afford.sum ?_).attach.mono (sup_le_sup le_rfl le_sup_left) le_rfl
    intro j
    exact (paid j).mono le_rfl (le_sup_of_le_right (Finset.le_sup (f:=P) (Finset.mem_univ j)))

#print axioms combine
end Exchange
end ErdosWoods.Comparison.Orders.Discount
