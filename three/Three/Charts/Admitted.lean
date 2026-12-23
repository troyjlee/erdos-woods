import Three.Charts.Forms

/-! # Support conditions for the four tests and their subexpressions -/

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

open w403962.w300987 (w440872 w303583)
open Arithmetic (OriginBound)

namespace Test
variable (a : Test T w)


theorem src_ok (h : Bounded T s.base k) (hd : s.δ ≤ 1) (ho : OriginBound T a₀) :
    (expand T s true (a.src a₀)).v783589 (Regular T k (some a.r.z)) :=
  upper h hd _ _ _ (w272076 h ho a.mem)

theorem target_ok (h : Bounded T s.base k) (hd : s.δ ≤ 1) :
    (expand T s false a.target).v783589 (Regular T k none) :=
  lower h hd _ (h.wf.rule a.r a.mem).2.1

theorem body_ok (h : Bounded T s.base k) (hd : s.δ ≤ 1) :
    (expand T s false a.f.P).v783589 (Regular T k none) :=
  lower h hd _ ((w440872 T h.wf _ a.mem).2 _ a.fmem).1

theorem shift_ok (h : Bounded T s.base k) (hd : s.δ ≤ 1) :
    (expand T s false a.shifted).v783589 (Regular T k none) :=
  lower h hd (.atom (.t T.o {a.f.ϖ} (a.f.g+a.r.θ)))
    ⟨((w440872 T h.wf _ a.mem).2 _ a.fmem).2,h.wf.zero⟩

theorem flag_ok (h : Bounded T s.base k) (hd : s.δ ≤ 1) :
    (expand T s true a.flag).v783589 (Regular T k (some a.r.z)) :=
  upper h hd _ _ _ ((w303583 T h.wf T.k le_rfl _ a.mem).2.2.2.2.2.2 _ a.fmem).2.2.2.2

theorem admitted (h : Bounded T s.base k) (hd : s.δ ≤ 1) (ho : OriginBound T a₀) :
    ∀ x ∈ a.list s a₀, x.v783589 (Allowed T k) := by
  have src := (a.src_ok h hd ho).mono (q':=Allowed T k) (fun _ v => v.1)
  intro x hx
  simp only [list,List.mem_cons,List.not_mem_nil] at hx
  rcases hx with rfl|rfl|rfl|rfl|hm
  · exact src
  · exact ⟨src,(a.target_ok h hd).mono fun _ v => v.1⟩
  · exact ⟨src,(a.body_ok h hd).mono fun _ v => v.1⟩
  · exact ⟨src,(a.flag_ok h hd).mono fun _ v => v.1⟩
  · contradiction

#print axioms admitted
end Test
end ErdosWoods.Three.Charts
