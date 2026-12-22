import OrdersMachine
import OrdersCircuits

/-!
# Passing the original packet orders to neutral substitution

Each needed line in the leading block is produced from the single
layer at its own order. Earlier blocks are paid by deeper taps.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open Filtration (Column)
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K]
variable {β γ α X : Type} [Fintype β] [Fintype γ] [Fintype α] [Finite X] [Nonempty X]
variable {A : Env X} {N : β → ℕ} {E : γ → Column N → 𝓞 K}
  {J : β → Type} [∀ j, Fintype (J j)] {q : ℚ} {r₀ : Radicals q K}
namespace Machine
variable {M : Machine K A α γ N} {κ δ : ℝ}
variable {a : α} {j : β} {Z : Pole K (Rows (N j))}
  {k : γ → ℕ} {hk : 0 < κ} {o : Column N → ℕ} {P : β → Pairing (𝓞 K)}
  {c : 𝓞 K}

def eval (M : Machine K A α γ N) (a : α) (F : Column N → 𝓞 K) (x : X) :=
  ∑ l, F l * (M.signal a x).2 l

theorem difference_seen {t : ℝ} (h : t ≤ M.d a + M.U) (i : γ) :
    Tapped M.T M.cut κ t (fun x => (M.signal a x).1 i) := by
  apply Tree.Circuit.read_le ((M.typed a).post (fun y => y.1 i)) h
  unfold T common
  refine le_trans ?_ le_self_add
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a))
  refine le_trans ?_ le_add_self
  exact Finset.single_le_sum (f:=fun i => Test.tap (M.difference a i) (M.d a+M.U))
    (fun _ _ => zero_le) (Finset.mem_univ i)

theorem available (h : M.Served E hk Z.label Z.band k) (hu : M.t j + δ ≤ M.U)
    {i : γ} (hi : Z.order ≤ k i) :
    M.eval a (E i) ∈ M.Y.accessible (j:=(a,j)) M.T hk δ Z := by
  apply (show streams _ _ _ _ _ _ _ ≤ _ from le_sup_left)
  have hd : M.d a + M.t j + δ ≤ M.d a + M.U := by rw [add_assoc]; gcongr
  have hx := delivered (c:=M.cut) (delivery_le le_rfl hd (h a i _ hi))
  have hz := (difference_seen (κ:=κ) hd i).supply (τ:=Z.label)
    (D:=Z.band.scale κ hk) (n:=Z.order)
  have he : M.eval a (E i) = M.original E a i - fun x => (M.signal a x).1 i := by
    funext x
    simp [eval,original,Jet.joined]
  rw [he]
  exact Submodule.sub_mem _ hx hz

variable [LinearOrder β]

theorem lifted (F : Filtration.Lift E k o P c)
    (h : M.Served E hk Z.label Z.band k) (hu : M.t j + δ ≤ M.U)
    (z : Column N) (hz : Z.order ≤ o z) (hZ : 0 < Z.order) :
    M.eval a (F.U z) ∈ M.Y.accessible (j:=(a,j)) M.T hk δ Z := by
  let B := F.layer Z.order hZ
  let i := B.e.symm ⟨z,hz⟩
  have he : M.eval a (F.U z) = ∑ l, B.C i l • M.eval a (E l.val) := by
    funext x
    have hr (j : Column N) : F.U z j = ∑ l, B.C i l * E l.val j := by
      simpa only [i,Equiv.apply_symm_apply] using B.row i j
    simp only [eval,hr,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
      Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [he]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _
    (B.C i l) (available h hu l.property)

theorem routed_of_lift (F : Filtration.Lift E k o P c)
    (h : M.Served E hk Z.label Z.band k) (hu : M.t j + δ ≤ M.U)
    (gap : ∀ i < j, M.t j + δ ≤ M.t i) (z : Rows (N j))
    (hz : Z.order ≤ o ⟨j,z⟩) (hZ : 0 < Z.order) (hr : Z.row = rho (N j) (P j) z) :
    M.Y.Routed (j:=(a,j)) M.T hk δ Z := by
  let z' : Column N := ⟨j,z⟩
  have hp := hZ.trans_le hz
  let R := M.Y.accessible (j:=(a,j)) M.T hk δ Z
  let g (i : β) (x : X) :=
    ∑ l : Rows (N i), F.U z' ⟨i,l⟩ * (M.signal a x).2 ⟨i,l⟩
  have hj : g j = c • M.Y.line (j:=(a,j)) Z := by
    funext x
    simp only [g,z',F.leading j z hp,Pi.smul_apply,Family.line,hr,smul_eq_mul,Y,
      Finset.mul_sum,mul_assoc]
  have sum : (∑ i, g i) = M.eval a (F.U z') := by
    funext x
    rw [Finset.sum_apply,eval,Fintype.sum_sigma]
  have hg (i : β) (hi : i ≠ j) : g i ∈ R := by
    rcases hi.lt_or_gt with hl|hl
    · have hv : g i = ∑ l : Rows (N i), F.U z' ⟨i,l⟩ •
          (fun x => (M.signal a x).2 ⟨i,l⟩) := by
        funext x
        simp [g]
      rw [hv]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
      refine (show Submodule.span (𝓞 K) (M.Y.earlier (a,j) δ) ≤ R from le_sup_right)
        (Submodule.subset_span ⟨(a,i),l,?_,rfl⟩)
      change M.d a + M.t j + δ ≤ M.d a + M.t i
      rw [add_assoc]
      gcongr
      exact gap i hl
    · have hv : g i = 0 := by
        funext x
        change _ = (0:𝓞 K)
        exact Finset.sum_eq_zero fun l _ => by
          rw [F.later z' hp ⟨i,l⟩ hl,zero_mul]
      rw [hv]
      exact R.zero_mem
  have htail : ∑ i ∈ Finset.univ.erase j, g i ∈ R :=
    R.sum_mem fun i hi => hg i (Finset.mem_erase.mp hi).1
  have ht : (∑ i, g i) ∈ R := by
    rw [sum]
    exact lifted F h hu _ hz hZ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at ht
  exact ⟨c,F.nonzero,hj ▸ (R.add_mem_iff_left htail).mp ht⟩

#print axioms routed_of_lift
end Machine
end ErdosWoods.Comparison.Orders.Discount
