import Three.BeneluxCubic

/-!
# The first digit in the cubic order

The exponents are determined modulo 24 up to the four small solutions.
Modulo 11 and 17, fifth and twelfth powers, respectively, discard
the multiples of 24 in both exponents.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cubic

def red (d : ℤ) (x : R) : R := ⟨x.a%d,x.b%d,x.c%d⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private theorem screen :
    ∀ i j : Fin 24, let z := T^i.val*P^j.val
      (red 5 z).b = 1 → (red 5 z).c = 0 →
      (∃ a : Fin 11, red 11 (line a.val ^ 5) = red 11 (z^5)) →
      (∃ a : Fin 17, red 17 (line a.val ^ 12) = red 17 (z^12)) →
      (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
      (i.val = 3 ∧ j.val = 0) ∨ (i.val = 20 ∧ j.val = 0) := by decide +kernel

private theorem red_mul (d : ℤ) (x y : R) :
    red d (red d x * red d y) = red d (x*y) := by
  ext <;> simp only [red,ma,mb,mc] <;>
    simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]

private theorem compat {d : ℤ} {x y a b : R} (h : red d x = red d a) (g : red d y = red d b) :
    red d (x*y) = red d (a*b) := by
  rw [←red_mul d x y, ←red_mul d a b,h,g]

private theorem compat_pow {d : ℤ} {x a : R} (h : red d x = red d a) (n : ℕ) :
    red d (x^n) = red d (a^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ]; exact compat ih h

private theorem test {d : ℤ} {e : ℕ} (ht : red d (T^(24*e)) = red d 1)
    (hp : red d (P^(24*e)) = red d 1) {x : ℤ} {m n k : ℕ} {z : R}
    (h : (T^24)^m * line x = (T^24)^n * (P^24)^k * z) :
    red d (line x ^ e) = red d (z ^ e) := by
  have h' := congrArg (fun q => red d (q^e)) h
  simp only [mul_pow, pow_right_comm (T^24) _ e, pow_right_comm (P^24) _ e,
    ←pow_mul T 24 e,←pow_mul P 24 e] at h'
  have hl := compat (compat_pow ht m) (rfl : red d (line x^e) = _)
  have hr := compat (compat (compat_pow ht n) (compat_pow hp k)) (rfl : red d (z^e) = _)
  rw [hl,hr] at h'
  simpa only [one_pow,one_mul] using h'

private theorem test_fin {d : ℕ} (hd : 0 < d) {e : ℕ}
    (ht : red d (T^(24*e)) = red d 1)
    (hp : red d (P^(24*e)) = red d 1) {x : ℤ} {m n k : ℕ} {z : R}
    (h : (T^24)^m * line x = (T^24)^n * (P^24)^k * z) :
    ∃ a : Fin d, red d (line a.val ^ e) = red d (z ^ e) := by
  have hd' : 0 < (d:ℤ) := by omega
  have hlt := Int.emod_lt_of_pos x hd'
  have hnn := Int.emod_nonneg x hd'.ne'
  let a : Fin d := ⟨(x%d).toNat,by omega⟩
  have he : red d (line a.val) = red d (line x) := by
    simp only [red,line,a,Int.toNat_of_nonneg hnn,Int.emod_emod]
  exact ⟨a,(compat_pow he e).trans (test ht hp h)⟩

set_option maxRecDepth 4000 in
theorem digit {x : ℤ} {m n k i j : ℕ} (hi : i < 24) (hj : j < 24)
    (h : (T^24)^m * line x = (T^24)^n * (P^24)^k * (T^i*P^j)) :
    j ≤ 1 ∧ ∃ y : ℤ, ∃ p : ℕ, (y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2) ∧
      T^i*P^j = (T^24)^p * line y := by
  have H5 := test (d:=5) (e:=1) (by decide +kernel) (by decide +kernel) h
  rw [pow_one,pow_one] at H5
  have H11 := test_fin (d:=11) (e:=5) (by decide) (by decide +kernel) (by decide +kernel) h
  have H17 := test_fin (d:=17) (e:=12) (by decide) (by decide +kernel) (by decide +kernel) h
  have one : (red 5 (T^i*P^j)).b = 1 := by rw [←H5]; rfl
  have zero : (red 5 (T^i*P^j)).c = 0 := by rw [←H5]; rfl
  have choices := screen ⟨i,hi⟩ ⟨j,hj⟩ one zero H11 H17
  change (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 3 ∧ j = 0) ∨ (i = 20 ∧ j = 0) at choices
  rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨le_rfl,2,0,by decide,by decide +kernel⟩
  · exact ⟨by decide,0,0,by decide,by decide +kernel⟩
  · exact ⟨by decide,1,0,by decide,by decide +kernel⟩
  · exact ⟨by decide,-1,1,by decide,by decide +kernel⟩

end ErdosWoods.Three.Benelux.Cubic
