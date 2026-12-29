import Three.BeneluxCubic

/-!
# A 5-adic descent in the cubic order

Modulo 25, θ^24 = 1 + 5·3θ and (2+θ)^24 = 1 + 5·(3+3θ²).
At each new digit the two nonconstant coefficients form an invertible
system. We clear the power on the left by multiplying by its fourth
power, which makes its first-order contribution zero.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cubic

instance : Add R := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Zero R := ⟨⟨0,0,0⟩⟩
instance : Neg R := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
@[simp] theorem aa (x y : R) : (x+y).a = x.a+y.a := rfl
@[simp] theorem ab (x y : R) : (x+y).b = x.b+y.b := rfl
@[simp] theorem ac (x y : R) : (x+y).c = x.c+y.c := rfl
@[simp] theorem za : (0:R).a = 0 := rfl
@[simp] theorem zb : (0:R).b = 0 := rfl
@[simp] theorem zc : (0:R).c = 0 := rfl
@[simp] theorem na (x : R) : (-x).a = -x.a := rfl
@[simp] theorem nb (x : R) : (-x).b = -x.b := rfl
@[simp] theorem nc (x : R) : (-x).c = -x.c := rfl

instance : CommRing R where
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  add_assoc x y z := by ext <;> simp [add_assoc]
  neg_add_cancel x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_zero x := by ext <;> simp
  zero_mul x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  natCast n := ⟨n,0,0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast z := ⟨z,0,0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -((n+1:ℕ):ℤ)
      omega
    · rfl
    · rfl

def A : R := ⟨0,3,0⟩
def B : R := ⟨3,0,3⟩

def first (m : ℕ) (x d : R) := ∃ u : R, x = 1+(m:R)*(d+5*u)

private theorem first_mul {m : ℕ} (hm : 5 ∣ m) {x y d e : R}
    (h : first m x d) (g : first m y e) : first m (x*y) (d+e) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  obtain ⟨k,rfl⟩ := hm
  refine ⟨u+v+k*(d+5*u)*(e+5*v),?_⟩
  push_cast
  ring

private theorem first_pow {m : ℕ} (hm : 5 ∣ m) {x d : R}
    (h : first m x d) (i : ℕ) : first m (x^i) (i*d) := by
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ,add_mul,one_mul]
    exact first_mul hm ih h

private theorem first_up {m : ℕ} (hm : 5 ∣ m) {x d : R}
    (h : first m x d) : first (5*m) (x^5) d := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨k,rfl⟩ := hm
  let e := d+5*u
  refine ⟨u+2*k*e^2+10*(k:R)^2*e^3+25*(k:R)^3*e^4+25*(k:R)^4*e^5,?_⟩
  unfold e
  push_cast
  ring

private theorem digits {m : ℕ} (mp : 0 < m) {x y : ℤ}
    (hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2) {L W : R} {i j k : ℕ}
    (hl : first m L ((5:R)*i*A)) (hw : first m W (j*A+k*B))
    (h : L*line x = W*line y) : 5 ∣ j ∧ 5 ∣ k := by
  obtain ⟨u,rfl⟩ := hl
  obtain ⟨v,rfl⟩ := hw
  have p : 0 < (m:ℤ) := by omega
  have h1 := congrArg R.b h
  have h2 := congrArg R.c h
  have ca (q : ℕ) : (q:R).a = (q:ℤ) := rfl
  have cb (q : ℕ) : (q:R).b = 0 := rfl
  have cc (q : ℕ) : (q:R).c = 0 := rfl
  have fa : (5:R).a = 5 := rfl
  have fb : (5:R).b = 0 := rfl
  have fc : (5:R).c = 0 := rfl
  simp only [fa,fb,fc,A,B,line,aa,ab,ac,ma,mb,mc,oa,ob,oc,ca,cb,cc] at h1 h2
  have eb : 5*(u.a+(3*i+u.b)*x+u.c) =
      6*k + 3*j*y + 5*(v.a+v.b*y+v.c) := by
    apply mul_left_cancel₀ p.ne'
    linarith only [h1]
  have ec : 5*(3*i+u.b+u.c*x) =
      3*j + 3*k*y + 5*(v.b+v.c*y) := by
    apply mul_left_cancel₀ p.ne'
    linarith only [h2]
  clear h h1 h2
  rcases hy with rfl|rfl|rfl|rfl <;> omega

private theorem descend {k m : ℕ} (mp : 0 < m) (hm : 5 ∣ m)
    {L W : R} (hl : first m L A) (hw : first m W B)
    {x y : ℤ} (hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2)
    (n j : ℕ) (h : L^n*line x = L^j*W^k*line y) : k = 0 := by
  by_cases hk : k = 0
  · exact hk
  have eq : L^(5*n)*line x = L^(4*n+j)*W^k*line y := by
    rw [show 5*n = 4*n+n by omega,pow_add,pow_add]
    simp only [mul_assoc,h]
  have lhs := first_pow hm hl (5*n)
  rw [Nat.cast_mul,Nat.cast_ofNat] at lhs
  obtain ⟨⟨j',hj⟩,⟨k',hk'⟩⟩ := digits mp hy lhs
    (first_mul hm (first_pow hm hl (4*n+j)) (first_pow hm hw k)) eq
  rw [hj,hk',pow_mul,pow_mul,pow_mul] at eq
  have less : k' < k := by omega
  have he := descend (k:=k') (by omega : 0 < 5*m) (dvd_mul_right _ _)
    (first_up hm hl) (first_up hm hw) hy n j' eq
  omega
termination_by k

theorem exact_digit {x y : ℤ} (hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2)
    {n j k : ℕ} (h : (T^24)^n*line x = (T^24)^j*(P^24)^k*line y) :
    k = 0 := by
  have a : first 5 (T^24) A := ⟨⟨6,10,8⟩,by decide +kernel⟩
  have b : first 5 (P^24) B := ⟨⟨23559730495,41344445409,31209998513⟩,by decide +kernel⟩
  exact descend (by decide) (dvd_refl _) a b hy n j h

end ErdosWoods.Three.Benelux.Cubic
