import OrdersPrefixPool

/-! # One selected configuration on the nominal and extended intervals -/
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

namespace Program
variable (P : Program S M A G l) (Y : Auxiliary.Pool R G)


open Palette Instructions

variable {α : Type} [Fintype α] [DecidableEq α]
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
    {g : ℝ} (Z : P.V.Display G (G^2) G g) (W : System K)
    (p : Fin G) (C : Config P.V symbol penalty H (depth G) G (G^2))


structure Picked : Prop where
  room : S.PrefixRoom G
  ready : P.PrefixReady Y
  hb : ∀ i, |column M A symbol penalty i| ≤ depth G
  hH : 0 ≤ H
  hh : 2*H^2 ≤ (l:ℝ)
  hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l
  tight : Tight S.β P.method (P.sources penalty) P.eps Z W (positions D G) symbol penalty H
    (depth G) (Tuning.time G) (Tuning.high G) (span G) (S.base G) (bound K l)
  longer : Tight S.β P.method (P.sources penalty) P.eps Z W (more D G) symbol penalty H
    (depth G) (Tuning.time G) (Tuning.high G) (span G) (S.base G) (bound K l)
  calibrated : ∀ i, Calibrated S.β P.method (P.sources penalty) P.eps Z W penalty
    (Tuning.time G) (Tuning.high G) (span G) (S.base G) 1 (positions D G i)
  wins : C.Wins p P.V S.β P.method (P.sources penalty) P.eps Z W (positions D G) hb hH
    (Tuning.time G) (Tuning.high G) (span G) (S.base G) (depth G) (loss K l)

theorem pick [IsGalois ℚ K] [Profiles] [Nonempty α]
    (h : S.PrefixRoom G)
    (hb : ∀ i, |column M A symbol penalty i| ≤ depth G)
    (hH : 0 ≤ H) (hh : 2*H^2 ≤ (l:ℝ))
    (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l) :
    ∀ᶠ g : ℝ in atTop, ∀ (Z : P.V.Display G (G^2) G g) (W : System K),
      ∃ (p : Fin G) (C : Config P.V symbol penalty H (depth G) G (G^2)),
        P.Picked Y Z W p C := by
  have J := P.prefix_ready Y h
  have hg := P.pos
  let : NeZero (G^40) := ⟨by positivity⟩
  let : NeZero (G^40+G^8) := ⟨by positivity⟩
  have small (i : Fin (G^40+G^8)) := P.prefix_size h i.isLt
  have h' := P.select hb hH hh hπ J.hj le_rfl (positions D G) (fun _ => P.floor)
    J.hℓ J.hr J.hp (fun _ => J.h₁) J.rdy
  have h'' := P.select hb hH hh hπ J.hj le_rfl (more D G) (fun _ => P.floor)
    (fun i => (small i).1) (fun i => (small i).2.1)
    (fun i => (small i).2.2.trans (power_le P.one (by decide)))
    (fun _ => J.h₁) (fun i => P.modulus_ready Y h i)
  filter_upwards [h',h'',P.recover (positions D G) hπ J.hr] with g h₁ h₂ h₃
  intro Z W
  obtain ⟨ht,p,C,hc⟩ := h₁ Z W
  exact ⟨p,C,h,J,hb,hH,hh,hπ,ht,(h₂ Z W).1,h₃ Z W,hc⟩

#print axioms pick
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
