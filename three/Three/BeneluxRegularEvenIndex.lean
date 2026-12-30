import Three.BeneluxRegularIndex

/-! # The second seed at even parameter -/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Regular

private theorem odd_square {n : ℕ} (o : n%2=1) : n^2%8=1 := by
  rw [Nat.pow_mod]
  rcases (show n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 by omega) with h|h|h|h <;> rw [h]

private theorem second_aux {a t : ℕ} (e : a+1=t) (te : t%2=0) (k : ℕ) :
    (pair t a k).1%2=1 ∧ (pair t a k).2 ≡ 1+k*t [MOD 4] := by
  induction k with
  | zero => simp [Nat.ModEq,pair,show a%2=1 by omega]
  | succ k h =>
    rw [pair_step];simp only
    constructor
    · have := dvd_mul_of_dvd_left (by omega : 2∣t) ((pair t a k).2+t*(pair t a k).1)
      omega
    rw [Nat.succ_mul,←add_assoc]
    apply h.2.add
    obtain ⟨u,p⟩ : ∃ u, (pair t a k).1=1+u*2 := ⟨(pair t a k).1/2,by omega⟩
    rw [p,mul_add,mul_one]
    refine (Nat.ModEq.add_left t ?_).trans (show t+0 ≡ t [MOD 4] by rfl)
    exact Nat.modEq_zero_iff_dvd.mpr ⟨t/2*u,by
      have w : t=t/2*2 := by omega
      linarith only [congrArg (·*(u*2)) w]⟩

theorem second_even {a t k R S : ℕ} (e : a+1=t) (te : t%2=0)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) (b : pair t a k=(R^2,S^2)) :
    t%8=2 ∧ 4∣k ∧ (∀ d : ℕ, d∣2*k+1 → d%8=1 ∨ d%8=7) ∧
      (k=0 ∨ k=8 ∨ 20≤k) := by
  have c := second_aux e te k
  rw [b] at c
  change R^2%2=1 ∧ S^2 ≡ 1+k*t [MOD 4] at c
  obtain ⟨u,v⟩ := c
  rw [Nat.ModEq] at v
  have g := dvd_mul_of_dvd_right (by omega : 2∣t) k
  have ro := odd_square (n:=R) (by rw [Nat.pow_mod] at u;by_contra z;rw [show R%2=0 by omega] at u;contradiction)
  have so : S^2%8=1 := by
    apply odd_square
    by_contra z
    have sp := dvd_pow (by omega : 2∣S) (by decide : 2≠0)
    omega
  have m := (continuant_index (k:=k) e).1
  rw [b] at m
  change R^2+S^2=t*_ at m
  have w : t%4=2 := by
    by_contra ht
    have := dvd_mul_of_dvd_left (by omega : 4∣t) (continuant t (2*k+1))
    omega
  have f := second_index e w eq b
  have ko : 4∣k := by
    have j := f (2*k+1) (dvd_refl _)
    obtain ⟨a,h⟩ : ∃ a, t=2+4*a := ⟨t/4,by omega⟩
    rw [h,mul_add,mul_left_comm k 4] at v
    omega
  have t8 : t%8=2 := by
    have c := odd_fourth_factor (m:=continuant t (2*k+1)) (by
      by_contra z
      have q := Nat.mul_dvd_mul (by omega : 2∣t)
        (by omega : 2∣continuant t (2*k+1))
      omega) (continuant_fourth e eq b)
    have j : t*continuant t (2*k+1) ≡ t*1 [MOD 8] := Nat.ModEq.mul_left t c
    rw [Nat.ModEq,←m,mul_one,Nat.add_mod,ro,so] at j
    omega
  refine ⟨t8,ko,f,?_⟩
  have c := f 3
  have d := f 5
  have k0 : k=0 ∨ k=4 ∨ k=8 ∨ k=12 ∨ k=16 ∨ 20≤k := by omega
  rcases k0 with h|h|h|h|h|h <;> omega

#print axioms second_even
end ErdosWoods.Three.Benelux.Regular
