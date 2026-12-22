import OrdersSweepAnchor

/-!
# Folding the displayed bands into the fundamental period
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone Jets
open NumberField Real Finset
open scoped Classical
variable {p : Nat.Primes} {A Y : Type} [Fintype A] [Fintype Y]
variable {t : Y → ℝ} {H : ℝ}

namespace Seam
variable (S : Seam p t H)
variable (group : A → Y) (D : A → Band)


def atTime (y : Y) := t y - S.index y * log p.val
def folded (a : A) := (D a).scale (exp (S.atTime (group a))) (exp_pos _)

def base := Strip.period p (exp S.origin) (exp_pos _)

omit [Fintype A] [Fintype Y] in
theorem frame {a : A} (h : 1 ≤ (D a).lo ∧ log (D a).hi ≤ H) :
    S.folded group D a ≤ S.base := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  apply Band.le_iff.mpr
  rw [folded,Band.lo_scale,Band.hi_scale]
  constructor
  · exact (exp_le_exp.mpr (S.early (group a))).trans
      (le_mul_of_one_le_right (exp_pos _).le h.1)
  · rw [←exp_log (D a).hi_pos,←exp_add]
    change exp _ ≤ p.val * exp S.origin
    rw [mul_comm (p.val:ℝ),←exp_log hp,←exp_add,exp_le_exp]
    exact (add_le_add_right h.2 _).trans (S.late _)

omit [Fintype A] [Fintype Y] in
theorem inside {a : A} (h : 1 ≤ (D a).lo ∧ log (D a).hi ≤ H)
    {x : ℝ} (hx : x ∈ D a) :
    log x ∈ Set.Icc 0 H :=
  ⟨log_nonneg (h.1.trans hx.1),(log_le_log ((D a).mem_pos hx) hx.2.le).trans h.2⟩

omit [Fintype A] [Fintype Y] in
theorem apart (h : ∀ a, 1 ≤ (D a).lo ∧ log (D a).hi ≤ H) (hs : Simple p t H)
    (hu : ∀ a c, group a = group c →
      ∀ x : ℝ, x ∈ D a → x ∈ D c → a = c)
    {a c : A} (hn : a ≠ c) :
    Disjoint (S.folded group D a : Set ℝ) (S.folded group D c : Set ℝ) := by
  refine Set.disjoint_left.mpr fun r hr hr' => ?_
  change r ∈ S.folded group D a at hr
  change r ∈ S.folded group D c at hr'
  have hp := (S.folded group D a).mem_pos hr
  rw [folded,Band.mem_scale] at hr hr'
  obtain ⟨he,_⟩ := hs.unique _ _ _ _
    (S.index (group a) - S.index (group c) : ℤ) (inside D (h a) hr) (inside D (h c) hr')
    (show t (group a) + _ - (t (group c) + _) = _ by
      rw [log_div hp.ne' (exp_pos _).ne',log_div hp.ne' (exp_pos _).ne',log_exp,log_exp]
      unfold atTime;push_cast;ring)
  rw [he] at hr
  exact hn (hu a c he _ hr hr')

def bands (h : ∀ a, 1 ≤ (D a).lo ∧ log (D a).hi ≤ H) (hs : Simple p t H)
    (hu : ∀ a c, group a = group c → ∀ x : ℝ, x ∈ D a → x ∈ D c → a = c) :
    Bands p A where
  base := S.base
  period := rfl
  band := S.folded group D
  under a := S.frame group D (h a)
  apart _ _ := S.apart group D h hs hu
  shift a := S.index (group a)

#print axioms bands
end Seam
end ErdosWoods.Comparison.Orders.Tree.Sweep
