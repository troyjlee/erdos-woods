import SpectralSampleAverage
import SelectedArchiveTrial
import OrdersPickedPrice

/-! # Paying for all raw values before taking linear combinations -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.PacketBatch
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real Sweep Polar Filter Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {η : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {m : Type} [Fintype m] {χ Ω : Type} [Fintype Ω]
  (B : PacketBatch K m q χ Ω) {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
  {d w : ℝ}


def listenAll (d : ℝ) :=
  ∑ k, ∑ i, Test.tap (K:=K) ⟨.full I,_,B.typed k i,0⟩ d

theorem wave_visible (k : m) (i : Ω) :
    (fun y => B.waves k y i) ∈ visible (𝓞 K) ((B.listenAll d).read L) d := by
  rw [mem_visible, listenAll]
  simp only [Test.read_sum,read_literal]
  exact (le_sup (f:=fun j => see L.series B.env d (fun y => B.waves k y j)) (mem_univ i)).trans
    (le_sup (f:=fun k => univ.sup fun j => see L.series B.env d (fun y => B.waves k y j))
      (mem_univ k))

theorem wave_cost (hd : 0 ≤ d) (hw : ∀ k i, log (Set.range fun y => B.waves k y i).ncard ≤ w) :
    ((B.listenAll d).read L).UB ⊥
      (Asymptotic.const L.U (I.mass * Fintype.card Ω * Fintype.card m * d * w)) := by
  have h₀ (k : m) (i : Ω) :
      (see L.series B.env d (fun y => B.waves k y i)).UB ⊥
        (Asymptotic.const L.U (I.mass*d*w)) := by
    have h := Read.tap_ub (L:=L.series) (up d) (up 0)
      (f:=fun _ y => B.waves k y i) (A:=fun _ => B.env) (Eventually.of_forall fun _ => B.typed k i)
    have hs : Read.tap (up 0) (fun _ y => B.waves k y i) ≤ (⊥ : Reading L.series B.env) := by
      rw [up_zero]
      exact Read.le_iff.mpr fun _ _ hh => World.sees_tap.mpr ⟨hh.assigns, hh.assigns.zero.map _⟩
    refine (h.mono le_rfl hs).weaken ?_
    simpa [Asymptotic.mk_const,hd] using (show Asymptotic.const L.U
      (I.mass*d*log (Set.range fun y => B.waves k y i).ncard) ≤ Asymptotic.const L.U (I.mass*d*w)
      from Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left (hw k i) (mul_nonneg I.mass_pos.le hd)))
  have h₁ (k : m) := Read.ub_finset_sup (d:=univ) (fun i _ => h₀ k i)
  have h₂ := Read.ub_finset_sup (d:=univ) (fun k _ => h₁ k)
  simp only [listenAll,Test.read_sum,read_literal]
  refine (h₂.mono le_rfl (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  simp only [←map_sum,Asymptotic.const_le,sum_const,card_univ,nsmul_eq_mul]
  exact (by ring : _ = _).le

#print axioms wave_cost
end ErdosWoods.Comparison.Orders.Tree.PacketBatch
