import OrdersRuns
import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-!
# A uniform archimedean bound for any sequence of rational digits
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]


variable {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))
  {m n : ℕ} {x y z : 𝓞 K}

def Drift (m : ℕ) (x y : 𝓞 K) : Prop := ∀ σ : K →+* ℂ,
  ‖σ y - (m:ℂ)*σ x‖ ≤ 2*((m:ℝ)-1)*(finrank ℚ K * ModO.repConstant β)

theorem Drift.one (x : 𝓞 K) : Drift β 1 x x := by
  simp [Drift]

variable {β}

theorem Drift.trans (h : Drift β m x y) (g : Drift β n y z) :
    Drift β (n*m) x z := by
  intro σ
  rw [Nat.cast_mul,Nat.cast_mul,
    show σ z - (n:ℂ)*m * σ x = σ z - n * σ y + n * (σ y - m * σ x) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  refine (add_le_add (g σ) (mul_le_mul_of_nonneg_left (h σ) (by positivity : (0:ℝ) ≤ n))).trans ?_
  exact le_of_eq (by ring)

namespace Sites

theorem count (S : Sites K p ι) (hp : p.Prime) : Fintype.card ι ≤ finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  refine le_trans ?_ (card_pPlaces_le K p)
  rw [← Fintype.card_coe]
  let w (i : ι) : ↥(pPlaces K p) := ⟨S.label i • S.place i,by simp [S.base]⟩
  exact Fintype.card_le_of_injective w fun i j h => S.unique (congrArg Subtype.val h)

variable (S : Sites K p ι) (β)

theorem drift (hp : p.Prime) {A : Finset ι} (ha : A.Nonempty)
    (z : 𝓞 K) (x : ∀ i, Res (S.place i)) : Drift β p z (S.stage β A z x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro σ
  change ‖(σ.comp (algebraMap (𝓞 K) K)) _ - (p:ℂ) * (σ.comp (algebraMap (𝓞 K) K)) z‖ ≤ _
  rw [stage,ite_eq_left ha,map_add,map_mul,map_natCast,add_sub_cancel_left]
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hA : (A.card:ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (Finset.card_le_univ A).trans (S.count hp)
  have hβ := ModO.repConstant_nonneg β
  refine (S.group_size β A x σ).trans ?_
  rw [mul_comm (A.card * ModO.repConstant β)]
  exact mul_le_mul (by linarith only [hp'])
    (mul_le_mul_of_nonneg_right hA hβ) (by positivity) (by linarith only [hp'])

#print axioms drift
end Sites
end ErdosWoods.Comparison.Orders.Tree
