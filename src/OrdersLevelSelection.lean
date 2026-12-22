import OrdersLevelError

/-! # Simultaneous recovery and selection on all sufficiently large gaps -/
set_option maxRecDepth 13000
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

namespace Program
open Palette
variable {S : Setup K D s m B ε} (P : Program S M A G l)
  {α : Type} {penalty : α → ℝ}

open Instructions Sweep.Bands

variable [Fintype α] [Nonempty α] [DecidableEq α] {symbol : α → Fin (k+1)}
    {J : Type} [Fintype J] [Nonempty J] {H : ℝ}
    {j : ℕ} [IsGalois ℚ K] [Profiles]
    {e : Type} [Fintype e] {Aux : e → Type}
    [∀ a, Finite (Aux a)] [∀ a, AddCommGroup (Aux a)]
    {red : ∀ a, 𝓞 K →+ Aux a}

theorem select (hb : ∀ i, |column M A symbol penalty i| ≤ depth G)
    (hH : 0 ≤ H) (hh : 2*H^2 ≤ (l:ℝ))
    (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l)
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (r : J → ℕ) (lower : J → ℝ)
    (hℓ : ∀ i, 0 < r i)
    (hr : ∀ i, r i ∣ D^(G^98))
    (hp : ∀ i, log (r i) ≤ G^95) (h₁ : ∀ i, lower i ≤ G^95)
    (rdy : ∀ i, ReadyAt (P.V.clock.site none) red (r i) j (lower i)) :
    ∀ᶠ g : ℝ in atTop, ∀ (Z : P.V.Display G (G^2) G g) (W : System K),
      Tight S.β P.method (P.sources penalty) P.eps Z W r symbol penalty H (depth G)
        (Tuning.time G) (Tuning.high G) (span G) (S.base G) (bound K l) ∧
      ∃ (p : Fin G) (D' : Config P.V symbol penalty H (depth G) G (G^2)),
        D'.Wins p P.V S.β P.method (P.sources penalty) P.eps Z W r hb hH
          (Tuning.time G) (Tuning.high G) (span G) (S.base G) (depth G) (loss K l) := by
  have hg := P.pos
  have hg' : (10:ℝ) ≤ G := (by norm_num : (10:ℝ) ≤ 12).trans P.strong
  have hl : (0:ℝ) < l := lt_of_lt_of_le (by norm_num) P.large
  have ha := P.inference hh
  have hs := P.margins hh
  have hw : 0 ≤ S.base G := le_trans (by positivity) P.low
  let : NeZero (S.batch G) := ⟨P.packet.hb.ne'⟩
  have H' := Instructions.level (b:=deficit l) (ρ:=unit G) S.β P.method (P.sources penalty) P.eps r hb hH
    hg (pow_pos hg 2) P.tile.mesh (pitch_small hg') P.pad hj hm lower hℓ rdy
    (fun i => ⟨_,hr i⟩) (by unfold depth;positivity) hw (by unfold margin;positivity)
    (P.raw_bound hπ) (fun i => clearance (by linarith) P.low (h₁ i) (hp i))
    (P.begin_cost hπ) (by unfold precision;positivity) hs.1 (by unfold deficit;positivity)
    (by unfold depth;positivity) hs.2 (by unfold tolerance;positivity) P.fit
    (by unfold span;positivity) P.time (power_le P.one (by decide))
    (by unfold unit;positivity) (P.small penalty) (P.recover r hπ hr)
  filter_upwards [H'] with g hg
  intro Z W
  obtain ⟨hp,p,D,hD⟩ := hg Z W
  refine ⟨fun C h i => ?_,p,D,fun b F => (hD b F).trans
    (add_le_add_right (P.selected_error ha) _)⟩
  refine ⟨fun z hz h' => ((hp C h i).1 z hz h').trans ha,?_⟩
  intro z z' ρ hρ h₁ h₂ h₃
  exact ((hp C h i).2 z z' ρ hρ h₁ h₂ h₃).trans (by gcongr)

#print axioms select
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
