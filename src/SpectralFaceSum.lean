import SpectralFactorBlock

/-!
# Admissible factors on disjoint alphabets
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

def bothPrior : R ⊕ U → Finset (R ⊕ U) :=
  Sum.elim (fun i => (F.pred i).map .inl) (fun j => (G.pred j).map .inr)

theorem block_left : Block F.op (fromBlocks F.op 0 0 G.op)
    F.pred (bothPrior F G) .inl := by
  refine ⟨fun _ _ => rfl,?_,fun i j he => Finset.mem_map_of_mem _ he⟩
  rintro i (j|j) hj
  · exact False.elim (hj ⟨j,rfl⟩)
  rfl

theorem block_right : Block G.op (fromBlocks F.op 0 0 G.op)
    G.pred (bothPrior F G) .inr := by
  refine ⟨fun _ _ => rfl,?_,fun i j he => Finset.mem_map_of_mem _ he⟩
  rintro i (j|j) hj
  · rfl
  exact False.elim (hj ⟨j,rfl⟩)

theorem both_order {T : Type} {r : T → T → Prop} {f : R → T} {g : U → T}
    (hf : ∀ i j, j ∈ F.pred i → r (f i) (f j))
    (hg : ∀ i j, j ∈ G.pred i → r (g i) (g j)) :
    ∀ i j, j ∈ bothPrior F G i → r (Sum.elim f g i) (Sum.elim f g j) := by
  rintro (i|i) j h
  · obtain ⟨l,hl,rfl⟩ := mem_map.mp h
    exact hf i l hl
  · obtain ⟨l,hl,rfl⟩ := mem_map.mp h
    exact hg i l hl

def sum : Face Z C P (Sum.elim sym sym') (Sum.elim fee fee') H B where
  op := fromBlocks F.op 0 0 G.op
  reversible := by
    obtain ⟨L,hl⟩ := F.reversible
    obtain ⟨M,hm⟩ := G.reversible
    exact ⟨fromBlocks L 0 0 M,by simp [fromBlocks_multiply,hl,hm]⟩
  pred := bothPrior F G
  prior := by
    obtain ⟨f,hf⟩ := F.prior
    obtain ⟨g,hg⟩ := G.prior
    exact ⟨Sum.elim f g,both_order F G (r:=fun a b => b < a) hf hg⟩
  credit z l := Sum.elim (F.credit z l) (G.credit z l)
  matched z l := by
    obtain ⟨f,hf⟩ := F.matched z l
    obtain ⟨g,hg⟩ := G.matched z l
    exact ⟨Equiv.sumCongr f g,Sum.rec hf hg⟩
  pivots z l := by
    rintro (i|i) hi
    · exact (block_left F G).witness (F.pivots z l) (fun _ => rfl) i hi
    · exact (block_right F G).witness (G.pivots z l) (fun _ => rfl) i hi
  logs := Sum.elim F.logs G.logs
  predicts := by
    rintro (i|i) σ
    · exact (block_left F G).estimate F.predicts (fun _ => rfl) i σ
    · exact (block_right F G).estimate G.predicts (fun _ => rfl) i σ
  volume σ := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (F.volume σ) (G.volume σ)
  bounded := Sum.rec F.bounded G.bounded
  depth := Sum.elim F.depth G.depth
  valid := Sum.rec F.valid G.valid
  ordered := both_order F G (r:=(· ≤ ·)) F.ordered G.ordered

theorem profit_sum (i : R ⊕ U) : (F.sum G).profit i = Sum.elim F.profit G.profit i := by
  cases i <;> rfl

#print axioms profit_sum
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette.Face
