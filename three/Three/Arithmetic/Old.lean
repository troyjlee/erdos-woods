import Three.Arithmetic.Selection
import Three.Volume.Scale

/-! # Precision saving for the original local scales -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open w357961.w903466
open w403962.w816080 (w444176 w374670 w900112 w193822 w062109 w826137
  w564372 v235887)

variable {A : v746865} {d : v622112 A}


open Volume

theorem atoms_old {ι V : Type} [Fintype ι] [DecidableEq ι] [Zero V] (dep : ι → ℕ)
    (s : w816080) (x : w667447 ι V) : Scale.S dep (.ofOld s) x = G.w816080.S dep s x := by
  cases x <;> rfl

theorem realize_old {ι V : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {p n : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
    (s : w816080) (ζ : w075803.w745122 W n)
    (X : G.w536022 dep → w080701.w131897 → ZMod (p^n)) (σ : ℝ)
    (y' : V → ι → ℤ) (x : w689164 (w667447 ι V)) :
    realize (.ofOld s) ζ X σ y' x = G.w634623 s ζ X σ y' x := by
  simp only [realize,G.w634623,atoms_old]

theorem frames_old (hk : Bounded T s k) (ha : OriginBound T a₀)
    (hm : 1 ≤ m) (hu : k ≤ u) (pay : k^5*m ≤ u^6) (hj : 0 < J)
    (data : Frames T s k (width k) m D J (delta u) (w486619 T a₀ s)) :
    Comparison T a₀ (.ofOld s) m D J := by
  intro M hm₀ hM
  obtain ⟨q,hq,avoid,qsize,produce⟩ := data M hm₀ hM
  refine ⟨q,hq,avoid,qsize,?_⟩
  intro y e adm
  obtain ⟨L,p,hp,hp',W,ζ,σ,X,cop,exactness,uniform,low,high,fits⟩ := produce y e adm
  refine ⟨p,hp,hp',W,ζ,σ,X,cop,exactness,uniform,low,high,?_⟩
  intro y' lift
  simp only [realize_old]
  exact readout hk ha hm hu pay hj adm lift L (fits y' lift)

theorem from_lift (K : w444176 d T.n) (hK : K.w141924)
    (hk : Bounded T s k) (ha : OriginBound T a₀)
    (hm : 1 ≤ m) (hu : k ≤ u) (pay : k^5*m ≤ u^6)
    (hr : K.Q = rate u) (budget : K.Q^12 ≤ D) :
    Comparison T a₀ (.ofOld s) m D K.J := by
  obtain ⟨ok,total,_⟩ := w048371 hk ha
  exact frames_old hk ha hm hu pay hK.w322204.w705503
    (approximate K hK hk hu hr budget pay (fun x hx => (ok x hx).1) total)

#print axioms from_lift
end ErdosWoods.Three.Arithmetic
