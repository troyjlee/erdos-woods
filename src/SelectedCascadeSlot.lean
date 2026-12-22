import SelectedCascadeTape

/-! An arbitrary admissible recoding of the input or its conjugate
is available through the original tap. -/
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
variable {d : D} {i : Fin N}

/-- Factor through the page letter and the noise coordinate. -/
def Local (R : S.Run T L) (d : D) (i : Fin N) (a : Batch R) :=
  ∃ f : ∀ m, X → Seed (R.b m) → L.B,
    ∀ m x, a m x = f m (x.1 (P.page d i)) (x.2 ⟨d,i.castSucc,P.core d⟩)

omit [Fintype J] [Fintype D] [Finite X] [Nonempty X] in
theorem source (R : S.Run T L) (d : D) (i : Fin N) :
    Local R d i (input R d i.castSucc) := by
  rw [basic]
  exact ⟨fun _ x y => L.emb ((P.win d).x x) + R.σ (Seed.value R.F y),fun _ _ => rfl⟩

variable [Profiles] {V : World L.series} {x : V.Val R.Data} {a : Batch R}

theorem Local.receive (ha : Local R d i a) (G : Grant S T d)
    (hs : V.Sees (Ladder.seed R) x) :
    V.At (up (G.f.level i.castSucc)) (fun k w => reduce L a k (x k w)) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨hp,hn⟩ := World.sees_prod.mp hs
  have hb := (R.sees_pages false).mp hp
  have hx := (R.sees_pageBase.mp hb.1 (P.page d i)).assigns.zero
  have hy := (R.sees_noiseBase.mp hn ⟨d,i.castSucc,P.core d⟩).zero
  rw [World.shift_at,sub_neg_eq_add,zero_add,Mux.Schedule.Run.at_slot] at hx
  rw [World.shift_at,sub_neg_eq_add,zero_add] at hy
  have he := G.reserve i.castSucc
  rw [G.curve] at he
  have hp' := hx.cool (b := up (G.f.level i.castSucc)) (by
    simpa only [temp_up] using fun _ => G.price i)
  have hn' := hy.cool (b := up (G.f.level i.castSucc)) (by
    intro r; rw [temp_up,temp_up]; exact he)
  simp only [reduce,hf]
  exact hp'.map₂ hn' (fun k a b => L.red k (f k.1 a b))

theorem extra (hs : V.Sees (Ladder.seed R) x) (hg : R.live = true) {C : Plot S T Δ}
    {d : Δ} {f : ℝ → ℝ} (hf : Radial 0 f) (hn : C.Needed d i f) :
    Heard R.env V x (P.sector d) f (input R d i.castSucc) := by
  rcases hn with rfl|⟨hn,_⟩
  · exact tapped hg (C.lead d).toGrant hs _
  have h := clean_input R d i.castSucc
  exact ⟨h,(World.has_tap.mpr ⟨hs.assigns.typed h.reduced,
    (source R d i).receive (C.lead d).toGrant hs⟩).mono (L.win_le_tap hf hn)⟩

#print axioms extra
end Tape
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
