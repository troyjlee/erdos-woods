import OrdersBaseline

/-! # A single stage for every extension -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

section
variable {X Y J : Type} [Fintype J] [Nonempty J] {A : ℝ}

theorem stop (hn : 0 < n) (ext : X → Fin n → Y → X) (f : ℕ → X → ℝ) (x₀ : X)
    (h : ∀ a x, |f a x| ≤ A) :
    ∃ (p : Fin n) (x : X), ∀ y, f (p.val + 1) (ext x p y) ≤ f p.val x + 2*A/n := by
  by_contra! hbad
  let e := 2*A/n
  have high (m : ℕ) (hm : m ≤ n) : ∃ x, f 0 x₀ + m*e ≤ f m x ∧
      (0 < m → f 0 x₀ + m*e < f m x) := by
    induction m with
    | zero => exact ⟨x₀,by simp⟩
    | succ m ih =>
      obtain ⟨x,hx,_⟩ := ih (by omega)
      obtain ⟨y,hy⟩ := hbad ⟨m,hm⟩ x
      have hxy : f 0 x₀ + (m+1:ℕ)*e < f (m+1) (ext x ⟨m,hm⟩ y) := by
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
        exact lt_of_le_of_lt (add_le_add_left hx _) hy
      exact ⟨_,hxy.le,fun _ => hxy⟩
  obtain ⟨x,_,hx⟩ := high n le_rfl
  have htotal : (n:ℝ)*e = 2*A := mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  linarith only [(abs_le.mp (h n x)).2,(abs_le.mp (h 0 x₀)).1,hx hn,htotal]

theorem expect_abs_le {f : J → ℝ} (hf : ∀ j, |f j| ≤ A) :
    |𝔼 j, f j| ≤ A :=
  abs_le.mpr ⟨Finset.le_expect univ_nonempty (fun j _ => (abs_le.mp (hf j)).1),
    Finset.expect_le univ_nonempty (fun j _ => (abs_le.mp (hf j)).2)⟩

end

#print axioms stop
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
