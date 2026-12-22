import OrdersRadix

/-!
# Step certification for conjugate residue digits

The same transition works for background rows and rows carrying a
digit.  This is used to deliver one block of conjugate residues while
keeping every packet on the same multiplier.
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

namespace Sites
variable (S : Sites K p ι)
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))


variable {A B : Finset ι} {v : FinPlace K} {J : Finset Gal(K/ℚ)}

omit [Fintype ι] in
theorem from_label {i : ι} (h : S.place i = v) {x y : 𝓞 K}
    (he : Res.red v ((S.label i)⁻¹ • x) = Res.red v ((S.label i)⁻¹ • y)) :
    S.coord i x = S.coord i y := by
  subst v
  exact he

theorem extract (hd : Disjoint A B) (hb : B.Nonempty)
    (hv : ∀ i ∈ B, S.place i = v) (hj : ∀ i ∈ B, S.label i ∈ J)
    (z z' : 𝓞 K) (x x' : ∀ i, Res (S.place i))
    (he : ∀ τ ∈ J, Res.red v (τ⁻¹ • S.stage β (A ∪ B) z x) =
      Res.red v (τ⁻¹ • S.stage β (A ∪ B) z' x')) :
    S.stage β (A ∪ B) z x - scale p A K * S.stage β A z x =
      S.stage β (A ∪ B) z' x' - scale p A K * S.stage β A z' x' := by
  rw [S.advance β hd hb,S.advance β hd hb]
  refine Finset.sum_congr rfl fun i hi => congrArg (S.digit β i) ?_
  have h := S.from_label (hv i hi) (he _ (hj i hi))
  have hb' := (Finset.mem_union_right A hi)
  rwa [S.stage_read β hb',S.stage_read β hb'] at h

theorem unique_digits (hd : Disjoint A B) (hb : B.Nonempty)
    (z z' : 𝓞 K) (x x' : ∀ i, Res (S.place i))
    (he : S.stage β (A ∪ B) z x - scale p A K * S.stage β A z x =
      S.stage β (A ∪ B) z' x' - scale p A K * S.stage β A z' x') :
    ∀ i ∈ B, x i = x' i := by
  rw [S.advance β hd hb,S.advance β hd hb] at he
  intro i hi
  have h := congrArg (S.coord i) he
  rwa [groupRead,groupRead,ite_eq_left hi,ite_eq_left hi] at h

variable [NeZero p]

theorem group_size (A : Finset ι) (x : ∀ i, Res (S.place i)) (σ : K →+* ℂ) :
    ‖σ (S.group β A x)‖ ≤ A.card * ModO.repConstant β * p := by
  unfold group
  change ‖(σ.comp (algebraMap (𝓞 K) K)) _‖ ≤ _
  rw [map_sum,mul_assoc]
  exact (norm_sum_le _ _).trans (by
    simpa [digit] using Finset.sum_le_sum (s:=A)
      (g:=fun _ => ModO.repConstant β * (p:ℝ))
      (fun i _ => S.size β (Pi.single i (x i)) σ))

theorem span (ha : A.Nonempty) (z : 𝓞 K) (x : ∀ i, Res (S.place i)) (σ : K →+* ℂ) :
    ‖σ (S.stage β A z x)‖ ≤ (‖σ z‖ + A.card * ModO.repConstant β) * p := by
  change ‖(σ.comp (algebraMap (𝓞 K) K)) _‖ ≤ _
  rw [stage,ite_eq_left ha,map_add,map_mul,map_natCast,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (S.group_size β A x σ))
  rw [norm_mul,Complex.norm_natCast,mul_comm]
  exact le_rfl

#print axioms extract
#print axioms span
end Sites
end ErdosWoods.Comparison.Orders.Tree
