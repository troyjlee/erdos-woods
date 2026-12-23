import Three.Charts.Counting
import Three.Arithmetic.Adjusted

/-! # Four local tests for one rule with one factor -/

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


structure Test (T : w673368) (w : ℕ) where
  r : v922959 T.ι T.V
  f : w793557 T.ι T.V
  single : T.rules = [r]
  factor : r.pl = [f]
  card : Fintype.card (G.w036615 T.dep) = 19
  budget : 97*(2*w756867 f.P+11) ≤ w
  price : f.g ≤ 1
  cost : r.γ ≤ 1

namespace Test
variable (a : Test T w)

theorem card22 (t : Test T w) : Fintype.card (G.w036615 T.dep) ≤ 22 :=
  t.card.le.trans (by decide)

theorem mem : a.r ∈ T.rules := by simp only [a.single,List.mem_singleton]

theorem fmem : a.f ∈ a.r.pl := by simp only [a.factor,List.mem_singleton]

theorem width (a : Test T w) : 97 ≤ w := by have := a.budget; omega

def src (a₀ : T.V → ℝ) : Expr T := v466245 a₀ a.r
def target : Expr T := a.r.K T.o
def shifted : Expr T := .atom (.t T.o {a.f.ϖ} (a.f.g + a.r.θ))
def flag : Expr T := .atom (.t a.r.z {a.f.ϖ} a.r.θ)

theorem target_count (h : T.v855993) :
    w756867 a.target = w756867 a.f.P + 2 := by
  have e := (w440872 T h _ a.mem).1
  rw [a.factor,List.map_singleton,List.sum_singleton] at e
  unfold target
  omega

def list (s : Scale) (a₀ : T.V → ℝ) : List (w689164 (Atom T)) :=
  let S := expand T s true (a.src a₀)
  [S, S ⊓ expand T s false a.target, S ⊓ expand T s false a.f.P,
      S ⊓ expand T s true a.flag]

theorem sizes (s : Scale) (a₀ : T.V → ℝ) (h : T.v855993) :
    ((a.list s a₀).map w756867).sum ≤ w := by
  let S := expand T s true (a.src a₀)
  change w756867 S + ((w756867 S + w756867 (expand T s false a.target)) +
    ((w756867 S + w756867 (expand T s false a.f.P)) +
    ((w756867 S + w756867 (expand T s true a.flag)) + 0))) ≤ w
  dsimp only [S]
  simp only [count a.card, a.target_count h]
  rw [show w756867 (a.src a₀) = 1 from rfl, show w756867 a.flag = 1 from rfl]
  have := a.budget
  omega

theorem each (s : Scale) (a₀ : T.V → ℝ) (h : T.v855993) :
    ∀ x ∈ a.list s a₀, w756867 x ≤ w := by
  intro x hx
  have goal := a.sizes s a₀ h
  simp only [list,List.mem_cons,List.not_mem_nil] at hx
  simp only [list,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at goal
  rcases hx with rfl|rfl|rfl|rfl|hm <;> first | contradiction | omega

theorem pairs (s : Scale) (a₀ : T.V → ℝ) (h : T.v855993) :
    w756867 (expand T s true (a.src a₀)) + w756867 (expand T s false a.target) ≤ w ∧
    w756867 (expand T s false a.f.P) + w756867 (expand T s false a.shifted) ≤ w := by
  simp only [count a.card,a.target_count h]
  rw [show w756867 (a.src a₀) = 1 from rfl, show w756867 a.shifted = 1 from rfl]
  have := a.budget
  omega

end Test
end ErdosWoods.Three.Charts
