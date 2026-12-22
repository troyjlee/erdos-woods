import SpectralCarry

/-!
# Integration of finite integer profiles starting at an arbitrary shift

The summation convention for the carry uses positive integer
indices up to and including M. Terms strictly below the chosen
integer lower endpoint vanish.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open OAI.NumberTheory.Beal Finset Real Haar
open scoped Classical
variable {M q : ℕ} {b : ℝ}

theorem unit_total (hq : 0 < q) (hb : (q:ℝ) < b) (hM : (↑(M+1:ℕ):ℝ) ≤ b)
    (g : ℕ → ℝ) (low : ∀ n, n < q → g n = 0)
    (f : ℝ → ℝ) (hf : ∀ z ∈ Set.Ico (q:ℝ) b, f z = if ⌊z⌋₊ ≤ M then g ⌊z⌋₊ else 0) :
    Total q b f (rows M (fun n => g n * thick n)) := by
  let B : Band := ⟨q,b,by exact_mod_cast hq,hb⟩
  let w (n : ℕ) (z : ℝ) :=
    if z ∈ Set.Ico (max (q:ℝ) (n:ℝ)) (↑(n+1:ℕ):ℝ) then g n else 0
  have hw (n : ℕ) (hn : n ≤ M) :
      Total q b (w n) (g n * thick n) := by
    have he := Total.pulse B.pos B.lt.le (le_max_left B.lo (n:ℝ))
      ((show (↑(n+1:ℕ):ℝ) ≤ ↑(M+1:ℕ) by exact_mod_cast Nat.add_le_add_right hn 1).trans hM)
      (g n)
    change Total q b (w n) (if max (q:ℝ) (n:ℝ) < ↑(n+1:ℕ) then
      g n * (1/max (q:ℝ) (n:ℝ) - 1/↑(n+1:ℕ)) else 0) at he
    rcases le_or_gt q n with h|h
    · rw [max_eq_right (by exact_mod_cast h : (q:ℝ) ≤ n),
        ite_eq_left (by exact_mod_cast Nat.lt_succ_self n : (n:ℝ) < ↑(n+1:ℕ))] at he
      exact he
    · simpa only [low _ h,zero_mul,ite_self] using he
  have hsum := Total.sum (range M) (fun i => w (i+1)) (fun i => g (i+1) * thick (i+1))
    (fun i hi => hw (i+1) (mem_range.mp hi))
  apply Total.onPanel (I:=B) hsum
  intro z hz
  have hqz : (q:ℝ) ≤ z := hz.1
  have hp : 0 < ⌊z⌋₊ := hq.trans_le (Nat.le_floor hqz)
  have he (i : ℕ) : w (i+1) z = if i = ⌊z⌋₊-1 then g (i+1) else 0 := by
    have hiff : z ∈ Set.Ico (max (q:ℝ) ↑(i+1:ℕ)) ↑(i+1+1:ℕ) ↔ i = ⌊z⌋₊-1 := by
      rw [Set.mem_Ico,max_le_iff,and_iff_right hqz,Nat.cast_succ (i+1),
        ← Nat.floor_eq_iff (B.mem_pos hz).le]
      omega
    simp only [w,hiff]
  rw [hf z hz]
  simp only [he,sum_ite_eq',mem_range,Nat.sub_add_cancel hp,
    show ⌊z⌋₊-1 < M ↔ ⌊z⌋₊ ≤ M by omega]

#print axioms unit_total
end ErdosWoods.Comparison.Orders.Trace
