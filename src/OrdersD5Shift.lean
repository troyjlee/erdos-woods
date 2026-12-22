import SpectralPacketBatch

/-! # Recovering literal prefixes from transformed ones -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.PacketBatch
open NumberField Module Finset OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real Schedule Sweep Sweep.Bands Implementation
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {η ε : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {m : Type} [Fintype m]
  {χ Ω R : Type} [Fintype Ω] [Fintype R]
  (B : PacketBatch K m q χ Ω) (T : PanelTime K s χ) (P : System K)

variable {κ : ℝ} {v : FinPlace K} (L : ScaledModel v κ)
    (W : Matrix R Ω (𝓞 K)) (d : R → ℝ) (ℓ ξ : ℕ)
    [NeZero ℓ] [NeZero ξ]


def shifted : Reading L.series B.env :=
  univ.sup fun i => univ.sup fun k =>
    see L.series B.env T.prefixDepth (modO ℓ ∘ form W (B.waves k) i)

theorem shifted_le : B.shifted T L W ℓ ≤ (B.assayAt T ℓ W d).read L := by
  refine Finset.sup_le fun i _ => Finset.sup_le fun k _ => ?_
  rw [assayAt,prior,Test.read_add,Test.read_add]
  exact le_sup_of_le_left (le_sup_of_le_left (linear_prefix (L:=L) (y:=B.waves)
    (k:=k) (i:=i) le_rfl (fun a => slate_front B.impl (B.marksAt T)
      ℓ T.prefixDepth T.markerDepth T.backgroundDepth L k a)))

omit [NeZero ξ] in
theorem shifted_recover [DecidableEq Ω] {W' : Matrix Ω R (𝓞 K)} (hw : W' * W = 1) :
    (B.assayAt T ℓ W d).read L ≤
      (B.assayAt T ξ W d).read L ⊔ B.shifted T L W ℓ := by
  simp only [assayAt,prior,slate,Test.read_add]
  refine sup_le (sup_le (sup_le (sup_le ?_ (le_sup_of_le_right ?_)) ?_) ?_) ?_


  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left)))
  · rw [Test.read_sum]
    refine Finset.sup_le fun i _ => ?_
    rw [Circuit.prefix_read]
    refine Read.le_iff.mpr fun X z hz => World.sees_tap.mpr ⟨hz.assigns,World.at_pi.mpr ?_⟩
    intro k
    let y := fun k x j => form W (B.waves k) j x
    have hy : form W' (y k) i = fun x => B.waves k x i := by
      funext x
      simp only [form,y,Matrix.mulVec_mulVec,hw,Matrix.one_mulVec]
    have hx : see L.series B.env T.prefixDepth
        (modO ℓ ∘ form W' (y k) i) ≤ B.shifted T L W ℓ :=
      linear_prefix (L:=L) (y:=y) (k:=k) le_rfl (fun j =>
        le_trans (Finset.le_sup (f:=fun k =>
          see L.series B.env T.prefixDepth (modO ℓ ∘ form W (B.waves k) j))
          (mem_univ k)) (Finset.le_sup (f:=fun i => univ.sup fun k =>
            see L.series B.env T.prefixDepth (modO ℓ ∘ form W (B.waves k) i)) (mem_univ j)))
    rw [hy] at hx
    exact (World.sees_tap.mp (hz.mono hx)).2
  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  · exact le_sup_of_le_left le_sup_right

#print axioms shifted_recover
end ErdosWoods.Comparison.Orders.Tree.PacketBatch
