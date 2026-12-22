import OrdersPowerUniform
import OrdersLevelInputs

/-! # The mean square after a full run of register insertions -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Discount Radicals Schedule
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {X Y : Type} [Fintype X] [Fintype Y]
  {b : Type} [Fintype b] {A : Env X} {E : Env Y} {η : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {j : s.Leaf} {r : ℝ}

open Width Circuit
namespace Residue.Family
variable {v : FinPlace K} {a m D d o : ℕ}
  {L : Low K D} {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
  (R : Rig L v) (F : Family v D d o s m) (ha : 0 < a)
  {B ε : ℝ} {χ : Type} {U : Steps K D s χ}

theorem run_power (hm : s.height ≤ m) (hg : F.Good (margin β) B ε)
    (h : Stable β U) (l : s.Leaf) (q : Direction η s I)
    (hr : s.share l * width (v:=v) (m:=m) (D:=D) a + sphereTerm K + ε +
      log (factor U l) ≤ r) :
    ∀ [Fintype (Source.run U (F.seed β R a ha q)).X],
      Active.Energy l (Source.run U (F.seed β R a ha q)).signal r := by
  intro _
  let z := F.seed β R a ha q
  exact F.drift_energy β R ha (q:=q) (z.project_local U) l (z.independent U) hm hg
    (Source.run U z).signal (factor_pos U l) (fun y i => z.drift h l i y) hr

#print axioms run_power
end Residue.Family

namespace Tuning
open Residue

theorem power_setup (K : Type) [Field K] [NumberField K] {D m : ℕ} {ε : ℝ}
    (hD : 1 < D) (hm : s.height ≤ m) (hε : 0 < ε) :
    ∃ (B : ℝ) (S : Setup K D s m B ε), ModO.repConstant S.β + B = Family.margin S.β := by
  obtain ⟨β,c,hc,hβ⟩ := Family.calibrated_basis K
  obtain ⟨L⟩ := low_exists (K:=K) hD
  obtain ⟨v,R,C,hC,size,hs,hf⟩ := Family.exists_family L s m (Family.margin_nonneg β) hε
  exact ⟨_,⟨β,c,hc,hβ,L,v,R,C,hC,size,hs,hm,hf⟩,rfl⟩

#print axioms power_setup
end Tuning
end ErdosWoods.Comparison.Orders.Tree
