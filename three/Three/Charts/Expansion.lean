import Three.Arithmetic.Readout
import Three.Volume.Scale

/-!
# Expanding the local comparison with an independent box width

The new outer boundary only changes the cut on the last set of
atoms. We transport the remaining validity checks from P.M02721.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom LatticeData)
variable {T : w673368} {s : Scale} {k m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open w403962.w300987 (w310499 w709725 w208978)

abbrev Expr (T : w673368) := w689164 (w667447 T.ι T.V)

def expand (T : w673368) (s : Scale) (b : Bool) (x : Expr T) : w689164 (Atom T) :=
  x.v011456 fun a => Scale.S T.dep s
    (G.w984794 (fun v => ((v,b) : w541061.w300491 T)) a)

def Regular (T : w673368) (k : ℕ) (v : Option T.V) (x : Atom T) : Prop :=
  Allowed T k x ∧ w541061.w588642.v561655 T v x

theorem threshold (h : Bounded T s.base k) (hd : s.δ ≤ 1) :
    |s.base.A + s.δ*s.base.N| ≤ 2*(k:ℝ)^3 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (Nat.le_trans h.wf.card.2.2 h.k)
  have upper := (mul_le_of_le_one_left s.base.w161285.le hd).trans h.N
  rw [abs_of_nonneg (add_nonneg s.base.w722946.le (mul_nonneg s.δ_pos.le s.base.w161285.le))]
  linarith only [h.A,upper,hk,le_self_pow₀ hk (by decide : (3:ℕ) ≠ 0)]

theorem outer (h : Bounded T s.base k) (hd : s.δ ≤ 1) (v : Option T.V) :
    (Scale.v129527 T.dep s : w689164 (Atom T)).v783589 (Regular T k v) := by
  have old := (w310499 (w510588 h)).2
  have keep (a : Atom T) (ha : Allowed T k a ∧ w541061.w588642.v414455 T a) :
      Regular T k v a := by
    cases v with
    | none => exact ⟨ha.1,congrArg Prod.snd ha.2.1⟩
    | some z => exact ⟨ha.1,.inr ha.2⟩
  have first := (w689164.w103885 ..).mp old.2
  refine ⟨old.1.mono keep,(w689164.w103885 ..).mpr ⟨keep _ first.1,
    List.forall_mem_map.mpr fun β hβ => ?_⟩⟩
  have orig := List.forall_mem_map.mp first.2 β hβ
  apply keep
  exact ⟨⟨orig.1.1,orig.1.2.1,threshold h hd,orig.1.2.2.2⟩,orig.2⟩

theorem lower (h : Bounded T s.base k) (hd : s.δ ≤ 1) (x : Expr T)
    (hx : x.v783589 (fun a => a.v364617 T.k ∧ a.w231743 T.small)) :
    (expand T s false x).v783589 (Regular T k none) := by
  refine w689164.v783589.v011456 (fun ℓ hℓ => ?_) hx
  have prev := w709725 T s.base k (w510588 h) (.atom ℓ) hℓ
  cases ℓ <;> exact ⟨prev.1,outer h hd none⟩

theorem upper (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (z : T.V) (U : Finset T.ι) (θ : ℝ)
    (hx : (w667447.t z U θ : w667447 T.ι T.V).v364617 T.k) :
    (expand T s true (.atom (.t z U θ))).v783589 (Regular T k (some z)) :=
  ⟨(w208978 T s.base k (w510588 h) z U θ hx).1,outer h hd (some z)⟩

#print axioms lower
#print axioms upper
end ErdosWoods.Three.Charts
