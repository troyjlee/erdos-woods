import Three.Precision.Estimates

/-! # Normalizing height, slope and Liouville errors at the actual expression size -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Precision
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)
open w403962 w403962.w816080
open w439130.G (w036615)
open Arithmetic (Atom Allowed Bounded LatticeData Query send)
variable {A : v746865} {d : v622112 A} {n k w D : ℕ} {ε : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {K : w444176 d n}


variable {T : w673368} {s : w560388.w816080}

def Controlled (T : w673368) (s : w560388.w816080) : Prop :=
  ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g*s.N ∧ f.g*s.N ≤ 1

theorem controlled (test : Charts.Test T w) (hk : Bounded T s k) : Controlled T s := by
  intro r hr
  have valid := hk.wf.rule r hr
  have hK := valid.2.1
  unfold v922959.K at hK
  rw [w689164.w103885] at hK
  have hc : (w667447.c r.ω r.γ : w667447 T.ι T.V).v364617 T.k :=
    ((w689164.w902125 _ _).mp hK.1).1
  refine ⟨hc.1,fun f hf => ?_⟩
  have good := valid.2.2 f hf
  refine ⟨good.1,mul_nonneg good.2 s.w161285.le,?_⟩
  refine (mul_le_of_le_one_right good.2 hk.N).trans ?_
  rw [test.single,List.mem_singleton] at hr
  subst r
  rw [test.factor,List.mem_singleton] at hf
  exact hf.symm ▸ test.price

theorem height (x : ℤ) : v023688 x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [v023688]
  have g : (1:ℝ) ≤ |(x:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hx
  rw [v023688,max_eq_right g,Nat.cast_natAbs,Int.cast_abs]

theorem sum_list {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a::l => by
    change ∑ i : Fin (l.length+1), F (a::l)[(i:ℕ)] = _
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons,← sum_list F l]
    simp

theorem divide {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I x y : ℝ}
    (hp : 0 < σ) (hj : 0 < J) (hs : ∑ i, (lm i * (g i * σ)*R - ln i) ≤ I)
    (h : I ≤ γ*σ*J*R - x - y + ε*(σ*J)) :
    ((∑ i, lm i/J*g i) - γ)*R ≤ ∑ i, ln i/(σ*J) - x/(σ*J) - y/(σ*J) + ε := by
  have p := mul_pos hp hj
  have eq : ∑ i, lm i * (g i * σ)*R = σ*J*((∑ i, lm i/J*g i)*R) := by
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [Finset.sum_sub_distrib,eq] at hs
  rw [← Finset.sum_div,← sub_div,← sub_div,← sub_le_iff_le_add,le_div_iff₀ p]
  linarith only [hs,h]

#print axioms controlled
end ErdosWoods.Three.Precision
