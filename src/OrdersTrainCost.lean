import OrdersTrainLength
import OrdersC4Full

/-!
# Uniform error accounts for a family of packets

The size of an intermediate alphabet enters the cost of fresh registers
only through the logarithmic length. This length is controlled uniformly
using the greatest number of levels in a track.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}
open Circuit WindowPrice ProbeCalculus Cone
variable {η c ℓ : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
open Tiling Filter
variable {ρ δ e t' H M : ℝ} {k z c' : ℕ} {ι' : Type} [Fintype ι']
  {mesh : Mesh ι'} {A' : Pattern K s k ι'}
  (V : Palette D mesh A' δ) (p : Palette.Track z c' k)
  (hℓ : 0 ≤ ℓ)

open Schedule
variable {χ : Type} {J J' : Steps K D s χ}

open Real ProbeCalculus

def tailCost (C c ℓ w N : ℝ) :=
  gates s * tariff (Fin b) ι N
    (startup (m:=m) (s:=s) (b:=b) β R a C c ℓ + Fintype.card s.Leaf * w) ℓ

theorem train_loss (hf : F.Good B C ε) (hC : 0 ≤ C)
    (hc : Converts β c) (hc' : 0 ≤ c) (hm : s.height ≤ m) (hJ : Stable β J)
    {w N : ℝ} (hp : ∀ j, log (factor J j) ≤ w) (hN : 0 ≤ N) :
    (F.compiler β R hℓ).loss (Tree.Source.run J (F.seed β R a ha q)) N ≤
      tailCost (m:=m) (s:=s) (b:=b) β R a C c ℓ w N := by
  have hu := F.train_length (q:=q) β R a ha hℓ hf hC hc hc' hm hJ
  have ha' := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hp j
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha'
  have hh := hu.trans (add_le_add_right ha' _)
  unfold tailCost Method.loss tariff SectorTap.fee
  simp only [compiler]
  gcongr
  exact hh

variable {α : Type} [Fintype α] (r : α → Palette.Track z c' k)
  (u : Palette.Track z c' k)

theorem train_debit [IsGalois ℚ K] (q : Direction η s I)
    (hf : F.Good B C ε) (hC : 0 ≤ C) (hc : Converts β c)
    (hc' : 0 ≤ c) (hm : s.height ≤ m) (hd : 0 ≤ δ) {w N : ℝ}
    (hp : ∀ i, ((r i ++ u).length:ℝ) *
      (V.clock.level (Fin.last k) + mesh.high + k*δ) ≤ w) (hN : 0 ≤ N) :
    let x := fun _ : α => F.seed β R a ha q
    (F.compiler β R hℓ).debit N (V.path β u) (V.sources β x r) ≤
      2*(V.path β u).length * (Fintype.card α *
      tailCost (m:=m) (s:=s) (b:=b) β R a C c ℓ w N) := by
  intro x
  apply Method.debit_bound
  intro J hJ
  unfold Method.waste
  conv_rhs => rw [←nsmul_eq_mul, ← Finset.card_univ (α:=α),← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have ht : V.path β (r i) ++ J <+: V.path β (r i ++ u) := by
    rw [Palette.path_append]
    obtain ⟨s',h⟩ := hJ
    exact ⟨s',by rw [List.append_assoc,h]⟩
  simp only [Method.advance,Palette.sources,←Tree.Source.run_append,x]
  apply F.train_loss β R a ha hℓ hf hC hc hc' hm
    ((V.path_safe β _).of_prefix ht) _ hN
  intro j
  refine (Real.log_le_log (Nat.cast_pos.mpr (factor_pos _ _))
    (Nat.cast_le.mpr (factor_le ht _))).trans ?_
  exact (V.path_ceiling β _ hd _).trans (hp i)

#print axioms train_debit
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
