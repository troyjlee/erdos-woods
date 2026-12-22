import OrdersSweepUnits
import OrdersSweepRows

/-!
# Pivots with a short algebraic denominator
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField


open OAI.NumberTheory.Transcendence.Arith Filter
open Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K}
variable {T : Frame L.series P b} {I : Sector} {W : World L.series}
variable {m j : ℕ} {t h : ℝ}

open Matrix
variable {X Y R : Type} [Fintype X] [Fintype R] [Fintype Y] [Nonempty X]
variable {E : Env X} {U : Reading L.series E}
variable {s : Jets.Slot v.resPrime K} {g : Strip b} {k : ℕ}
variable {M : Matrix R Y (𝓞 K)} {x : X → Y → 𝓞 K}


def channel (T : Frame L.series P b) (I : Sector) (U : Reading L.series E)
    (s : Jets.Slot v.resPrime K) (k : ℕ) (g : Strip b) :
    Submodule (𝓞 K) (X → 𝓞 K) where
  carrier := {f | ∀ (W : World L.series) (y : W.Val (fun _ => X)), W.Sees U y →
    W.Supplies (.full I) (T.jet I s k g) (T.push W (fun d ω => f (y d ω)))}
  zero_mem' := by
    intro W y _
    change W.Supplies _ _ (T.push W 0)
    rw [map_zero]
    exact World.has_zero
  add_mem' := by
    intro f f' hf hf' W y hy
    change W.Supplies _ _ (T.push W
      ((fun d ω => f (y d ω)) + (fun d ω => f' (y d ω))))
    rw [map_add]
    exact (hf W y hy).add (hf' W y hy)
  smul_mem' := by
    intro c f hf W y hy
    exact Frame.supply_smul (T.stable_jet _ _ _ _) (hf W y hy) c

theorem channel_of_tap {f : X → 𝓞 K} (hf : E.Typed I f)
    (hu : see L.series E h f ≤ U) (hc : g.Ceil h) :
    f ∈ channel T I U s k g := by
  intro W y hy
  exact tap_jet hc (hy.assigns.typed (.of_forall fun _ => hf))
    (hy.assigns.zero.map (fun _ => f)) (World.sees_tap.mp (hy.mono hu)).2

theorem channel_divide [IsGalois ℚ K] {d : 𝓞 K} {f : X → 𝓞 K}
    (hd : d ≠ 0) (h : |(Algebra.norm ℤ d : ℝ)| < v.resPrime.val)
    (hf : d • f ∈ channel T I U s k g) : f ∈ channel T I U s k g := by
  intro W y hy
  exact recoverPivot hd h (T.stable_jet _ _ _ _) (hf W y hy)
omit [Fintype X] [Nonempty X] [NumberField K] in
theorem eliminate (S : Submodule (𝓞 K) (X → 𝓞 K))
    {d : 𝓞 K} {i : R} {c : R → 𝓞 K}
    (hx : ∀ a, (fun u => x u a) ∉ S → d * M i a = ∑ j, c j * M j a)
    (hp : ∀ j, c j ≠ 0 → form M x j ∈ S) :
    d • form M x i ∈ S := by
  let F := ∑ j, c j • form M x j
  have hF : F ∈ S := by
    refine S.sum_mem fun j _ => ?_
    by_cases h : c j = 0
    · rw [h,zero_smul]
      exact S.zero_mem
    exact S.smul_mem _ (hp j h)
  rw [← S.sub_mem_iff_left hF]
  have eq : d • form M x i - F =
      ∑ a, (d*M i a - ∑ j, c j * M j a) • fun u => x u a := by
    funext u
    simp only [F,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,form,Matrix.mulVec,
      dotProduct,smul_eq_mul,sub_mul,sum_mul,mul_sum,sum_sub_distrib,mul_assoc]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun (j:R) (a:Y) => c j * (M j a * x u a))]
  rw [eq]
  refine S.sum_mem fun a _ => ?_
  by_cases h : (fun u => x u a) ∈ S
  · exact S.smul_mem _ h
  rw [hx a h,sub_self,zero_smul]
  exact S.zero_mem

#print axioms eliminate
#print axioms channel_divide
end ErdosWoods.Comparison.Orders.Tree.Sweep
