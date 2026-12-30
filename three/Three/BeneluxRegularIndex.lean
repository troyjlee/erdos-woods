import Three.BeneluxRegularChain

/-! # Divisor restrictions on the second regular orbit

For the orbit starting at (t−1,1), the sum of the coordinates after k moves
is t F(2k+1), where F is the Fibonacci recurrence with coefficient t.
If both coordinates are squares, F(2k+1) divides R⁴+1. This constrains
every divisor of the index, independently of its size. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Regular
open scoped NumberTheorySymbols

def continuant (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => continuant t k+t*continuant t (k+1)

private theorem plus (t m n : ℕ) :
    continuant t (m+n+1) = continuant t m * continuant t n +
      continuant t (m+1) * continuant t (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [continuant]
  | one =>
    rw [continuant.eq_3 t m]
    simp [continuant,mul_comm]
  | more k h g =>
    rw [show m+(k+2)+1=(m+k+1)+2 by omega,continuant.eq_3 t (m+k+1),
      h,show m+k+1+1=m+(k+1)+1 by omega,g,continuant.eq_3 t (k+1),continuant.eq_3 t k]
    ring

theorem continuant_dvd (t : ℕ) {m n : ℕ} (d : m ∣ n) :
    continuant t m ∣ continuant t n := by
  obtain ⟨a,rfl⟩ := d
  induction a with
  | zero => simp [continuant]
  | succ a h =>
    rcases m with _|m
    · simp
    rw [Nat.mul_succ,show m.succ*a+m.succ=m+m.succ*a+1 by omega,plus]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

theorem continuant_index {a t k : ℕ} (e : a+1=t) :
    (pair t a k).1 + (pair t a k).2 = t*continuant t (2*k+1) ∧
    (pair t a k).2 + continuant t (2*k) = continuant t (2*k+1) := by
  induction k with
  | zero => simp [pair,continuant,e]
  | succ k ih =>
    obtain ⟨h,g⟩ := ih
    rw [pair_step,show 2*k.succ=2*k+2 by omega,continuant.eq_3 t (2*k+1),continuant.eq_3 t (2*k)]
    simp only
    constructor
    · linear_combination (t^2+t+1)*h - t^2*g
    · linear_combination t*h + g - t*g

theorem continuant_fourth {a t k R S : ℕ} (e : a+1=t)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) (b : pair t a k=(R^2,S^2)) :
    continuant t (2*k+1) ∣ R^4+1 := by
  have m := (continuant_index (k:=k) e).1
  rw [b] at m
  change R^2+S^2=t*_ at m
  refine ⟨a*R^2+S^2,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<t)
  rw [←mul_assoc,←m]
  subst t
  linarith only [eq]

theorem odd_fourth_factor {m r : ℕ} (o : m%2=1) (h : m ∣ r^4+1) : m%8=1 := by
  have d : (m:ℤ)∣(r:ℤ)^4+1 := by exact_mod_cast h
  have f : (r:ℤ)^4 ≡ -1 [ZMOD m] := by
    exact (Int.modEq_iff_dvd.mpr (by simpa using d : (m:ℤ)∣(r:ℤ)^4 - -1)).symm
  have g : ((r:ℤ)-r^3)^2 ≡ 2 [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    refine d.trans ⟨2-(r:ℤ)^2,by ring⟩
  have c := jacobiSym.mod_left' f
  have b := jacobiSym.mod_left' g
  rw [jacobiSym.pow_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr o),ZMod.χ₄_nat_eq_if_mod_four] at c
  rw [jacobiSym.pow_left,jacobiSym.at_two (Nat.odd_iff.mpr o),ZMod.χ₈_nat_eq_if_mod_eight] at b
  have h1 : 0≤J((r:ℤ) | m)^4 := by positivity
  have h2 : 0≤J(((r:ℤ)-r^3) | m)^2 := by positivity
  split_ifs at c b <;> omega

private theorem cycle (t k : ℕ) (h : t%4=2) :
    continuant t k ≡ continuant (t%8) (k%8) [MOD 8] ∧
    continuant t (k+1) ≡ continuant (t%8) (k%8+1) [MOD 8] := by
  induction k with
  | zero => exact ⟨.refl _,.refl _⟩
  | succ k ih =>
    have g := ih.1.add ((Nat.mod_modEq t 8).symm.mul ih.2)
    rw [←continuant.eq_3,←continuant.eq_3] at g
    by_cases c : k%8=7
    · have q := ih.2
      rw [c] at g q
      rw [show k.succ%8=0 by omega]
      rcases (show t%8=2 ∨ t%8=6 by omega) with i|i <;> rw [i] at g q ⊢ <;>
        exact ⟨q.trans (by decide),g.trans (by decide)⟩
    rw [show k.succ%8=k%8+1 by omega]
    exact ⟨ih.2,g⟩

theorem second_index {a t k R S : ℕ} (e : a+1=t) (h : t%4=2)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) (b : pair t a k=(R^2,S^2)) :
    ∀ d : ℕ, d ∣ 2*k+1 → d%8=1 ∨ d%8=7 := by
  intro d hd
  have odd : d%2=1 := by
    by_contra q
    have := dvd_trans (by omega : 2∣d) hd
    omega
  have u := (continuant_dvd t hd).trans (continuant_fourth e eq b)
  have q := (cycle t d h).1
  rw [Nat.ModEq] at q
  rcases (show t%8=2 ∨ t%8=6 by omega) with r|r <;>
    rcases (show d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 by omega) with i|i|i|i <;>
    first | exact Or.inl i | exact Or.inr i |
      (rw [r,i] at q
       have c : continuant t d%8=5 := q.trans (by decide)
       have := odd_fourth_factor (by omega) u
       omega)

#print axioms second_index
end ErdosWoods.Three.Benelux.Regular
