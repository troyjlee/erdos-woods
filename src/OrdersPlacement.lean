import OrdersDisplay

/-!
# Simultaneous placement with an explicit disjointness budget
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} {V : Palette D M A δ}

variable {n c : ℕ}
variable {H g : ℝ}

open Filter

def space (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
    (s : Shape) (n c : ℕ) (H : ℝ) :=
  (H+2) * ((n:ℝ) * ((c:ℝ) + Fintype.card s.Leaf *
    (finrank ℚ K * (Fintype.card ι + H/log 2))))

/-- Level count, candidate count and the desired spacing can be chosen
after the tolerance parameter. In particular no other geometry depends
on the auxiliary shaping prime q. -/
theorem place [IsGalois ℚ K] (M : Mesh ι) (A : Pattern K s k ι) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (q : ℕ), q.Prime → ∀ (n c : ℕ) (g P : ℝ),
      C*t ≤ P → space K ι s n c (C*t) ≤ P → 12*finrank ℚ K*P ≤ exp t →
      ∃ V : Palette (D*q) M A (exp (-t)),
        (∀ i, V.clock.level i ≤ C*t) ∧
        P ≤ V.clock.peak ∧ V.clock.peak ≤ 12*finrank ℚ K*P ∧
        Nonempty (V.Display n c (C*t) g) := by
  obtain ⟨C,hC,h⟩ := Clock.assemble K M k hD
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 0] with t ht ht₀
  intro q hq n c g P hlo hfit hhi
  obtain ⟨Y,hY,h₁,h₂,h₃⟩ := ht q hq P hlo hhi
  obtain ⟨V,rfl⟩ := build hY A hD hq ht₀
  exact ⟨V,h₁,h₂,h₃,V.display (exp_le_one_iff.mpr (by linarith only [ht₀]))
    (by positivity) (h₁ _) (hfit.trans h₂) g⟩

def InBounds (M : Mesh ι) :=
  ∀ i, 1 ≤ (M.band i).lo ∧ log (M.band i).hi ≤ M.high

theorem base_range (U : Ladder K D M P r δ) (x : U.Piece) :
    1 = (U.base x).lo ∧ log (U.base x).hi ≤ r (Fin.last k) := by
  have h : 1 = (U.base x).lo := by cases x <;> rfl
  refine ⟨h,?_⟩
  have hc : (U.base x).len ≤ U.size :=
    Finset.single_le_sum (f:=fun i => (U.base i).len) (fun i _ => (U.base i).len_pos.le)
      (mem_univ x)
  rw [Band.len_eq,←h,log_one,sub_zero] at hc
  exact hc.trans ((le_add_of_nonneg_left M.pos.le).trans U.total)

theorem filler_range (V : Palette D M A δ) (hm : InBounds M)
    (hV : V.clock.level (Fin.last k) ≤ H) (z : V.Item) :
    1 ≤ (V.band z).lo ∧ log (V.band z).hi ≤ H := by
  rcases z with ⟨j,τ,x|x⟩
  · have hv : M.high ≤ H :=
      (le_add_of_nonneg_right (show 0 ≤ (V.tape j τ).size from
        sum_nonneg fun i _ => (Band.len_pos _).le)).trans ((V.tape j τ).total.trans hV)
    exact ⟨(hm x).1,(hm x).2.trans hv⟩
  · have hz := base_range (V.tape j τ) x
    exact ⟨hz.1.le,hz.2.trans hV⟩

#print axioms place
#print axioms filler_range
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
