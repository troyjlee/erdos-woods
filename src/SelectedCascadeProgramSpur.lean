import SelectedCascadeProgramTrain
/-! Freeze the initial positions and charge all later corrections to the receiving rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D]
  {R : S.Run T L} {Δ : Finset D}
open Jacobi.Trail Tape


namespace Plot
variable {C : Plot S T Δ}
namespace Installed
variable (I : Installed C R)

open Matrix

theorem side {d e : Δ} {q} (h : I.kit.first d e ≠ 0) (hq : Tiny L q 1)
    (f : Hop Δ N) :
    C.Spur R I.wave d (constant R q *
      (I.table.low (root e) (dst f) * I.forward (dst f))) := by
  obtain ⟨hs,ht,hb⟩ := I.sparse.first d e h
  change C.Spur _ _ _ (constant R q *
    (constant R (I.kit.low (root e) (dst f)) * _))
  by_cases hu : I.kit.low (root e) (dst f) = 0
  · simp only [hu,map_zero,zero_mul,mul_zero]; exact .zero
  obtain ⟨hc,hd⟩ := I.sparse.low _ _ hu
  have hx := (hd.resolve_left (dst_ne_root f e).symm)
  have he : ((board P Δ).freq (dst f)).lo < (P.base d).lo := by
    apply lt_of_lt_of_le _ hb
    simpa [Board.freq,root,board] using hx
  have hi : ¬ Board.tail (root (N:=N) e) := by
    have hn := f.2.isLt
    simp [Board.tail,root]
    omega
  obtain ⟨j,hj⟩ : ∃ j : Fin N, j.castSucc = f.2.succ := by
    have hne : f.2.succ ≠ Fin.last N := fun hp => hi (hc.tail.mpr hp)
    exact ⟨⟨f.2.val+1,by simp [Fin.ext_iff] at hne;omega⟩,rfl⟩
  rw [←mul_assoc,←map_mul]
  have hv : dst f = src (f.1,j) := by simp [src,dst,hj]
  rw [hv] at he hc ⊢
  have ho : j.castSucc ≠ 0 := by rw [hj]; exact Fin.succ_ne_zero _
  have hp : (board P Δ).time d = (board P Δ).age (src (f.1,j)) :=
    ht.trans ((Board.age_root _ _).symm.trans hc.age)
  exact .side f.1 j (hc.tag.symm.trans hs.symm) hp ho he one_pos
    ((hq.mul (I.unit.low _ _)).mono (by simp))

def row := I.table.row (board P Δ) I.vars I.turn (letters R Δ) I.y I.forward

theorem advance {d e : Δ} {q}
    (h : I.kit.first d e ≠ 0) (hq : Tiny L q 1) :
    C.Spur R I.wave d (constant R q *
      I.table.plus (board P Δ) I.vars (letters R Δ) I.y I.forward e) := by
  obtain ⟨hs,ht,hb⟩ := I.sparse.first d e h
  rw [Kit.plus,mul_add,mul_sum,mul_sum]
  refine .add (.sum (fun i _ => I.side h hq i)) (.sum ?_)
  intro t ht'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ht'
  have hbefore : (board P Δ).time d < t := ht.trans_lt h₂
  exact I.reflect (I.frozen d hbefore h₁) hs.symm (hq.mono zero_le_one)

theorem bill_row (hδ : Tiny L I.δ (1-C.W)) (d : Δ) {a} (ha : Peg L a C.W) :
    ∃ b, C.Spur R I.wave d b ∧
      amplify L a (I.row d) = amplify L a (I.forward (root d)) + b := by
  rw [←const_mul,row,Kit.row,mul_add,←mul_assoc,mulVec,dotProduct,mul_sum]
  refine ⟨_,.sum ?_,rfl⟩
  intro e _
  change C.Spur _ _ _ (constant R a * constant R I.δ *
    (constant R (I.kit.first d e) * _))
  by_cases h : I.kit.first d e = 0
  · simp only [h,map_zero,zero_mul,mul_zero]; exact .zero
  rw [←mul_assoc,←map_mul,←map_mul]
  apply I.advance h
  exact ((ha.tiny.mul hδ).mul (I.unit.first _ _)).mono (by linarith)

#print axioms bill_row
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
