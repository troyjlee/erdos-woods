import OrdersSlotFiltration
import OrdersPrefixPanels

/-! # Block components of integral forms and flag taps -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {V : α → r → 𝓞 K} {U : γ → r → 𝓞 K} {q : α → ℕ} {o : γ → ℕ}

open OAI.NumberTheory.Transcendence.Arith ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {m : ℕ} [NeZero m]

omit [LinearOrder β] [Fintype β] in
def project (N : β → ℕ) (h : β) (X : ι → Type) [∀ i, AddCommGroup (X i)] (i : ι) :
    (Column N → X i) →+ (Rows (N h) → X i) where
  toFun x a := x ⟨h,a⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [LinearOrder β] [NeZero m] [NumberField K] in
theorem form_project (v : Column N → 𝓞 K) :
    (fun _ : ι => form m v) = ∑ h : β, fun i : ι =>
      (form m (fun a => v ⟨h,a⟩)).comp (project N h (fun _ => ModO K m) i) := by
  funext i
  apply AddMonoidHom.ext
  intro x
  simp only [Finset.sum_apply,AddMonoidHom.finsetSum_apply,AddMonoidHom.comp_apply]
  change (∑ a, modO m (v a) * x a) = ∑ h : β, ∑ a : Rows (N h), modO m (v ⟨h,a⟩) * x ⟨h,a⟩
  exact Fintype.sum_sigma _

omit [NeZero m] [NumberField K] in
theorem diagonal_project (A : (h : β) → Matrix (Rows (N h)) (Rows (N h)) (𝓞 K))
    (h : β) (a : Rows (N h)) (i : ι) :
    form m (Matrix.blockDiagonal' A ⟨h,a⟩) =
      (form m (A h a)).comp (project N h (fun _ => ModO K m) i) := by
  apply AddMonoidHom.ext
  intro x
  change (∑ u, modO m (Matrix.blockDiagonal' A ⟨h,a⟩ u) * x u) =
    ∑ k, modO m (A h a k) * x ⟨h,k⟩
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem h (Finset.mem_univ h)]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro k _ hk
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm]

theorem listen_project (A : (h : β) → Matrix (Rows (N h)) (Rows (N h)) (𝓞 K))
    (d : Column N → ℝ) (h : β) :
    (listen (L:=L) I (Rows (N h)) m (A h) (fun a => d ⟨h,a⟩)).pull
      (project N h (fun _ => ModO K m)) ≤
      listen I (Column N) m (Matrix.blockDiagonal' A) d := by
  rw [listen,pull_finset_sup]
  refine Finset.sup_le fun a _ => ?_
  rw [pull_pull]
  have he : (fun i : ι => (form m (A h a)).comp (project N h (fun _ => ModO K m) i)) =
      fun _ => form m (Matrix.blockDiagonal' A ⟨h,a⟩) := funext fun i => (diagonal_project A h a i).symm
  rw [he]
  exact Finset.le_sup (f:=fun j => (BProbe.tap (L:=L) (I:=I) (d j)).pull fun _ =>
    form m (Matrix.blockDiagonal' A j)) (Finset.mem_univ (⟨h,a⟩ : Column N))

#print axioms listen_project
end ErdosWoods.Comparison.Orders.Jet
