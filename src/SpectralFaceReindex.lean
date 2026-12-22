import SpectralFaceSum

/-!
# Transport an admissible factor through a relabeling
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette.Face
open Finset NumberField Real Matrix
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical
variable {ι K R U : Type} [Fintype ι] [Field K] [NumberField K]
  [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U]
  {s : Shape} {k : ℕ} {Z : Mesh ι} {C : Pattern K s k ι} {P : Nat.Primes}
  {sym : R → Fin (k+1)} {fee : R → ℝ} {sym' : U → Fin (k+1)} {fee' : U → ℝ}
  {H B : ℝ} (F : Face Z C P sym fee H B) (G : Face Z C P sym' fee' H B)

variable (e : U ≃ R)

def priorAt (i : U) := (F.pred (e i)).map e.symm.toEmbedding

omit [Fintype U] [DecidableEq U] in
theorem block_reindex :
    Block F.op (F.op.submatrix e e) F.pred (F.priorAt e) e.symm.toEmbedding := by
  refine ⟨fun i j => ?_,fun i j hj => ?_,fun i j hj => ?_⟩
  · simp
  · exact False.elim (hj (e.symm.surjective j))
  · simp only [priorAt,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    exact Finset.mem_map_of_mem _ hj

omit [Fintype U] [DecidableEq U] in
theorem priorAt_iff (i j : U) : j ∈ F.priorAt e i ↔ e j ∈ F.pred (e i) := by
  simp [priorAt]

def reindex : Face Z C P (sym ∘ e) (fee ∘ e) H B where
  op := F.op.submatrix e e
  reversible := by
    obtain ⟨L,hl⟩ := F.reversible
    exact ⟨L.submatrix e e,by rw [Matrix.submatrix_mul_equiv,hl,Matrix.submatrix_one_equiv]⟩
  pred := F.priorAt e
  prior := by
    obtain ⟨f,hf⟩ := F.prior
    exact ⟨f ∘ e,fun i j hij => hf _ _ ((priorAt_iff F e i j).mp hij)⟩
  credit z l i := F.credit z l (e i)
  matched z l := by
    obtain ⟨f,hf⟩ := F.matched z l
    refine ⟨(e.trans f).trans e.symm, fun i => ?_⟩
    simp only [hf,multiplicity,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  pivots z l i hi := by
    have h := (block_reindex F e).witness (F.pivots z l)
      (s':=multiplicity C (sym ∘ e) z l) (fun j => by simp [multiplicity]) (e i) hi
    simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using h
  logs i := F.logs (e i)
  predicts i σ := by
    have he : ∀ j, column Z C (sym ∘ e) (fee ∘ e) (e.symm.toEmbedding j) =
        column Z C sym fee j := by
      intro j
      simp [column,mass,multiplicity]
    have hp := (block_reindex F e).estimate F.predicts he (e i) σ
    simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hp
  volume σ := by
    rw [e.sum_comp (fun i => F.logs i σ),F.volume]
    exact (e.sum_comp (column Z C sym fee)).symm
  bounded i := F.bounded (e i)
  depth i := F.depth (e i)
  valid i := F.valid (e i)
  ordered i j hij := F.ordered _ _ ((priorAt_iff F e i j).mp hij)

theorem profit_reindex (i : U) : (F.reindex e).profit i = F.profit (e i) := rfl

#print axioms profit_reindex
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette.Face
