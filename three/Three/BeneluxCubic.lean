import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq

/-!
# An elementary cubic order

Triples stand for a + bθ + cθ², where θ³ = θ + 1.
Division by 2 + θ above seven only requires a congruence modulo seven.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cubic

@[ext] structure R where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

instance : One R := ⟨⟨1,0,0⟩⟩
instance : Mul R := ⟨fun x y =>
  ⟨x.a*y.a+x.b*y.c+x.c*y.b,
   x.a*y.b+x.b*y.a+x.b*y.c+x.c*y.b+x.c*y.c,
   x.a*y.c+x.c*y.a+x.b*y.b+x.c*y.c⟩⟩

@[simp] theorem ma (x y : R) : (x*y).a = x.a*y.a+x.b*y.c+x.c*y.b := rfl
@[simp] theorem mb (x y : R) :
    (x*y).b = x.a*y.b+x.b*y.a+x.b*y.c+x.c*y.b+x.c*y.c := rfl
@[simp] theorem mc (x y : R) : (x*y).c = x.a*y.c+x.c*y.a+x.b*y.b+x.c*y.c := rfl
@[simp] theorem oa : (1:R).a = 1 := rfl
@[simp] theorem ob : (1:R).b = 0 := rfl
@[simp] theorem oc : (1:R).c = 0 := rfl

instance : CommMonoid R where
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring

def line (x : ℤ) : R := ⟨x,1,0⟩
def T := line 0
def P := line 2

def N (x : R) :=
  x.a^3 + x.b^3 + x.c^3 + 2*x.a^2*x.c + x.a*x.c^2 -
    x.a*x.b^2 - 3*x.a*x.b*x.c - x.b*x.c^2

theorem T_mul (x : R) : T*x = ⟨x.c,x.a+x.c,x.b⟩ := by ext <;> simp [T,line]
theorem P_mul (x : R) : P*x = ⟨2*x.a+x.c,x.a+2*x.b+x.c,x.b+2*x.c⟩ := by
  ext <;> simp [P,line] <;> ring
theorem norm_T (x : R) : N (T*x) = N x := by rw [T_mul]; simp [N]; ring
theorem norm_P (x : R) : N (P*x) = 7*N x := by rw [P_mul]; simp [N]; ring
theorem norm_line (x : ℤ) : N (line x) = x^3-x+1 := by simp [N,line]; ring

def good (x : R) := (x.a-3*x.c)%7 ≠ 0 ∨ (x.b+2*x.c)%7 ≠ 0

private theorem factor (x : R) (h : N x % 7 = 0) (g : good x) :
    (x.a-2*x.b+4*x.c)%7 = 0 := by
  have test : ∀ i j k : Fin 7, let z : R := ⟨i.val,j.val,k.val⟩
      N z % 7 = 0 → good z → (z.a-2*z.b+4*z.c)%7 = 0 := by unfold good; decide +kernel
  let r (a : ℤ) : Fin 7 := ⟨(a%7).toNat, by omega⟩
  have e (a : ℤ) : ((r a).val:ℤ) = a%7 := by simp only [r]; omega
  have test' := test (r x.a) (r x.b) (r x.c)
  simp only [good,N,e] at test'
  unfold N at h
  unfold good at g
  simp only [pow_succ,pow_zero] at h test'
  simp only [Int.add_emod,Int.mul_emod,Int.sub_emod,Int.emod_emod] at h g test' ⊢
  simp only [Int.emod_emod] at h g test' ⊢
  exact test' h g

theorem extract (k : ℕ) (x : R) (h : N x = 7^k) (g : good x) :
    ∃ u : R, N u = 1 ∧ x = P^k * u := by
  induction k generalizing x with
  | zero => exact ⟨x, by simpa using h, by simp⟩
  | succ k ih =>
    rw [pow_succ'] at h
    have dv := factor x (by rw [h]; omega) g
    let y : R := ⟨(3*x.a+x.b-2*x.c)/7,(-2*x.a+4*x.b-x.c)/7,(x.a-2*x.b+4*x.c)/7⟩
    have ex : x = P*y := by
      rw [P_mul]; ext <;> simp only [y] <;> omega
    rw [ex,norm_P] at h
    rw [ex,P_mul] at g
    simp only [good] at g
    obtain ⟨u,hu,ey⟩ := ih y (by omega) (by unfold good; omega)
    exact ⟨u,hu,by rw [ex,ey,pow_succ',mul_assoc]⟩

end ErdosWoods.Three.Benelux.Cubic
