import SelectedCascadeQBoundary
/-! Earlier paid readings determine every attenuated entry needed at the next stage. -/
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
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}
namespace Plot
open Tape


variable [Profiles] {C : Plot S T Δ} {V : World L.series} {x : V.Val R.Data}
  {d e b : Δ} {i j : Fin N} {k : Fin (N+1)} {z : Wave R Δ}

namespace Queue
variable (H : Queue C R d)


theorem later (Y : Rack C R) (hs : V.Sees (Ladder.seed R) x)
    (hy : P.sector e = P.sector d) (he : P.start d < step P e k) :
    H.Due Y.z V x (H.fed Y.z (e,k)) := by
  change H.Due _ _ _ (amplify L (H.key e k) (Y.z e k))
  cases k using Fin.lastCases with
  | last => rw [Y.train.tail]; exact H.letter hs hy he
  | cast i =>
    obtain ⟨a,ha,hz⟩ := Y.train.send e i
    rw [hz,amplify_add]
    exact Weave.add (H.letter hs hy he) (H.amplify_fragment hs hy he ha)

theorem notice (Y : Rack C R) (hs : V.Sees (Ladder.seed R) x)
    (done : ∀ (e : Δ) j, step P e j = P.start d →
      Heard R.env V x (P.sector e) ((C.lead e).high j) (Y.adjusted e j)) :
    C.Notice R Y.z V x d := by
  choose key h using fun (e : Δ) j => peg L (C.lock (P.start d) e j)
  let H : Queue C R d := ⟨key,h⟩
  have he : Peg L (H.key d 0) (C.tax d) := by
    have hh := H.exactKey d 0
    rwa [C.root_lock d rfl] at hh
  refine ⟨_,he,?_⟩
  have hm : (d,0) ∈ waiting (P:=P) d := mem_filter.mpr ⟨mem_univ _,rfl,by simp [step]⟩
  refine Weave.resolve (z:=H.fed Y.z) (C.bell_radial _) ?_ hm

  rintro ⟨e,j⟩ hj
  obtain ⟨hy,hj⟩ := (mem_filter.mp hj).2
  change P.start d ≤ step P e j at hj
  rcases hj.eq_or_lt with h'|h'
  · have hf := done e j h'.symm
    cases j using Fin.cases with
    | zero =>
      apply H.root Y hs hy
      · simpa [step] using h'.symm
      simpa only [Pad.high_zero,Pad.high_succ,Rack.adjusted,↓reduceIte] using hf
    | succ i =>
      apply H.interior Y hy h'.symm
      simpa only [Pad.high_zero,Pad.high_succ,Rack.adjusted,Fin.succ_ne_zero,↓reduceIte] using hf
  exact H.later Y hs hy h'

#print axioms notice
end Queue
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
