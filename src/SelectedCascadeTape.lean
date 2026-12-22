import SelectedCascadeTerms
import SelectedCascadeHeard

/-! Taps available at a slot, before the edge transform. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}


namespace Tape

abbrev Batch (R : S.Run T L) := Raw L (fun m => P.Assign (R.b m))

variable (R : S.Run T L) (d : D)

def noise (j : Fin (N+1)) : Batch R :=
  fun _ y => R.σ (Seed.value R.F (y.2 ⟨d,j,P.core d⟩))

def signal (i : Fin N) : Batch R :=
  fun _ y => L.emb ((P.win d).x (y.1 (P.page d i)))

def letter : Fin (N+1) → Batch R := Fin.lastCases 0 (signal R d)
def input (j : Fin (N+1)) : Batch R := letter R d j + noise R d j

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
@[simp] theorem tail : input R d (Fin.last N) = noise R d (Fin.last N) := by
  simp [input,letter]

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
@[simp] theorem basic (i : Fin N) :
    input R d i.castSucc = signal R d i + noise R d i.castSucc := by
  simp [input,letter]

omit [Finite X] [Nonempty X] in
theorem clean_noise (j) : Clean L R.env (P.sector d) (noise R d j) := by
  constructor
  · exact fun m y => (L.lab m).mem_O_of_isIntegral
      ((Seed.value_integral R.F (y.2 ⟨d,j,P.core d⟩)).map R.σ.toIntAlgHom)
  · intro k y z h
    have he := h.2 ⟨d,j,P.core d⟩ (P.win d).cut.le
    unfold noise
    rw [he]

omit [Finite X] [Nonempty X] in
theorem clean_signal (i) : Clean L R.env (P.sector d) (signal R d i) := by
  constructor
  · exact fun m y => (L.lab m).mem_O_of_isIntegral
      (((P.win d).x (y.1 (P.page d i))).property.map L.emb.toIntAlgHom)
  · intro k y z h
    unfold signal
    rw [(P.win d).typed (h.1 (P.page d i))]

omit [Finite X] [Nonempty X] in
theorem clean_input (j) : Clean L R.env (P.sector d) (input R d j) := by
  cases j using Fin.lastCases with
  | last => rw [tail]; exact clean_noise ..
  | cast i => rw [basic]; exact (clean_signal ..).add (clean_noise ..)

variable [Profiles]
variable {R d} {V : World L.series} {x : V.Val R.Data}

theorem tapped (hg : R.live = true) (G : Grant S T d) (hs : V.Sees (Ladder.seed R) x) (j) :
    Heard R.env V x (P.sector d) (G.f.low j) (input R d j) := by
  obtain ⟨hp,hn⟩ := World.sees_prod.mp hs
  have hnoise (k) : Heard R.env V x (P.sector d) (G.f.low k) (noise R d k) :=
    ⟨clean_noise R d k,G.noise R k hn⟩
  cases j using Fin.lastCases with
  | last => rw [tail]; exact hnoise _
  | cast i =>
    rw [basic]
    refine Heard.add ⟨clean_signal ..,?_⟩ (hnoise _)
    refine (G.signal R i hp).congr (Eventually.of_forall fun k => ?_)
    funext w
    simp only [Mux.Schedule.Run.sIn, Mux.Schedule.Run.sig, hg, ite_true,
      reduce,signal,L.red_emb]

#print axioms tapped
end Tape
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
