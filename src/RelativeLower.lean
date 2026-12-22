import RelativeStep

/-!
# The benchmark for any actual history of the relative packet

The incremental bound removes half the logarithmic determinant.
What remains is exactly the accumulated reading, with one pole
correction per request. This conclusion holds for any choice of
pivots and depends only on the order of the stages.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Selected Relative Descent Local Haar
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E)
  {s : Size} {u : ℝ} {x : Slot} {b : Bool} {i n : ℕ}
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt (Row.ratio y j) v.resPrime u)

theorem period_count (s : Size) (hu : 1 ≤ u) (i : ℕ) (b : Bool) :
    (r.period v s u).count (r.indexAt v i b) = multiplicity s v.resPrime b i u :=
  packet_count _ _ _ _ hu b

theorem period_increments (hy : Row.Ready y s.cut) (hu : u ∈ Set.Ico (1:ℝ) v.resPrime.val) :
    increments (r.period v s u) (r.requestCost v s u) D.P (r.relativeAt v D T s) := by
  have hq := Row.primitive hy.positive j
  have hs := Row.small hy j
  have ht := value_lt hq hs
  intro k L hn hlow
  obtain ⟨i,σ⟩ := k
  obtain ⟨b,rfl⟩ := (r.branch (extend v.embedding)).surjective σ
  change L.count (r.indexAt v i b) < (r.period v s u).count (r.indexAt v i b) at hn
  rw [r.period_count v s hu.1] at hn
  obtain ⟨x,hx⟩ : ∃ x, active s v.resPrime b i u = some x := by
    apply Option.ne_none_iff_exists'.mp
    intro h
    rw [← multiplicity_zero_iff] at h
    omega
  obtain ⟨l,z,hr,hl,hd⟩ := r.read_coords v D.m D.U D.V (r.table v s u) hq hs
    (active_some.mp hx).1 i b (r.table_at v hx)
  refine ⟨_,det_shift hd T.val T.pos,?_⟩
  intro a d w h he
  have h₁ := r.earlier_of_before v D T hq hs hu.1 (i:=i) (b:=b) hlow h
  have h₂ := r.raw_step v D T hy.positive ht hu.2 hx hn hr hl h₁ he
  rw [← show r.indexAt v i b = (i,r.branch (extend v.embedding) b) from rfl]
  rw [r.request_at v hu.1 hx,r.request_at v hu.1 hx,Nat.cast_add,Nat.cast_one]
  dsimp only at h₂
  convert h₂ using 1
  ring

def rawSum (s : Size) (u : ℝ) : ℝ :=
  ∑ i ∈ (r.period v s u).toFinset, discount i (r.requestCost v s u i ((r.period v s u).count i))

theorem relative_lower (hy : Row.Ready y s.cut) (hu : u ∈ Set.Ico (1:ℝ) v.resPrime.val)
    {M : Pairing D.P.R} {z : ℝ} {g : ℕ → ℝ}
    (H : Symmetric.History D.P (r.relativeAt v D T s) (r.period v s u).reverse M z g) :
    r.rawSum v s u ≤ z :=
  history_lower (r.request_zero v s u) (r.period_increments v D T hy hu)
    (packet_order _ _ _ _) H

theorem relative_exists (hy : Row.Ready y s.cut) (hu : u ∈ Set.Ico (1:ℝ) v.resPrime.val) :
    ∃ M z g, Symmetric.History D.P (r.relativeAt v D T s) (r.period v s u).reverse M z g ∧
      r.rawSum v s u ≤ z := by
  obtain ⟨M,z,g,H⟩ := Symmetric.history_exists D.P _ (r.relativeAt_det v D T s)
    (r.period v s u).reverse
  exact ⟨M,z,g,H,r.relative_lower v D T hy hu H⟩

#print axioms relative_exists
end ErdosWoods.Comparison.Orders.Radicals
