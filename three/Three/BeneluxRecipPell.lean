import Three.BeneluxEdgePell

/-!
# A support condition for the negative Pell equation

For m positive, all positive solutions of X²+1=(m²+1)Y² come from the
odd powers of m+√(m²+1). If n is the index, the first coordinate is
m(n+m²t), with t positive beyond the initial solution. A prime p common
to n and m gives a divisor at index p whose quotient by mp is greater
than 1 and coprime to m. Thus no later solution has its first coordinate
supported entirely on the primes of m.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared.NegativePell

private def terms (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 => let t := terms m k
           (m*t.1+(m^2+1)*t.2,t.1+m*t.2)

private def A (m n : ℕ) := (terms m n).1
private def B (m n : ℕ) := (terms m n).2

private theorem first (m n : ℕ) :
    A m (n+1) = m*A m n+(m^2+1)*B m n := rfl
private theorem second (m n : ℕ) :
    B m (n+1) = A m n+m*B m n := rfl

private theorem add (m n k : ℕ) :
    A m (n+k) = A m n*A m k + (m^2+1)*B m n*B m k ∧
    B m (n+k) = A m n*B m k + B m n*A m k := by
  induction k with
  | zero => simp [A,B,terms]
  | succ k ih =>
    rw [←Nat.add_assoc,first m (n+k),second m (n+k),ih.1,ih.2,first m k,second m k]
    constructor <;> ring

private theorem divides (m n j : ℕ) : A m n ∣ A m (n*(2*j+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n*(2*(j+1)+1)=n*(2*j+1)+n+n by ring, (add _ _ _).1,(add _ _ _).2]
    apply dvd_add (dvd_mul_left _ _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)) _) _

private theorem linear (m n : ℕ) :
    ∃ a b : ℕ, A m (2*n+1) = m*(2*n+1+m^2*a) ∧ B m (2*n+1) = 1+m^2*b ∧ n ≤ a := by
  induction n with
  | zero => exact ⟨0,0,by simp [A,terms],by simp [B,terms],le_rfl⟩
  | succ n ih =>
    obtain ⟨a,b,u,v,h⟩ := ih
    refine ⟨a+2*(2*n+1+m^2*a)+2*(1+b+m^2*b), b+2*(2*n+1+m^2*a)+2*(1+m^2*b),?_,?_,by omega⟩
    · rw [show 2*(n+1)+1=2*n+1+1+1 by omega,first,first m (2*n+1),second m (2*n+1),u,v]
      ring
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,second,first m (2*n+1),second m (2*n+1),u,v]
    ring

private theorem descend {m X Y : ℕ} (hm : 0 < m) (hx : 0 < X)
    (eq : X^2+1 = (m^2+1)*Y^2) :
    ∃ n : ℕ, X = A m (2*n+1) ∧ Y = B m (2*n+1) := by
  induction X using Nat.strong_induction_on generalizing Y with
  | h X ih =>
    by_cases y : 1 < Y
    · have h : m*Y < X := by
        by_contra! lt
        nlinarith only [eq,Nat.pow_le_pow_left lt 2,Nat.pow_lt_pow_left y (by decide : 2≠0)]
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.le
      have pt : 0<t := by omega
      have diff : Y*(2*m*t)+t^2+1=Y^2 := by rw [ht] at eq; nlinarith only [eq]
      have hy : 2*m*t < Y := by
        apply Nat.lt_of_mul_lt_mul_left (a:=Y)
        rw [←sq]
        omega
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hy.le
      have pu : 0<u := by omega
      have tu : Y*u=t^2+1 := by rw [hu] at diff ⊢; nlinarith only [diff]
      have hu' : m*u < t := by
        apply Nat.lt_of_mul_lt_mul_left (a:=Y)
        calc
          Y*(m*u) = m*(t^2+1) := by rw [←tu]; ring
          _ ≤ m*(2*t^2) := Nat.mul_le_mul_left _ (by have : 0 < t^2 := (by positivity); omega)
          _ = 2*m*t*t := by ring
          _ < Y*t := Nat.mul_lt_mul_of_pos_right hy pt
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu'.le
      have pv : 0<v := by omega
      have lt : v < X := by have : 0<m*Y := (by positivity); omega
      have pell : v^2+1 = (m^2+1)*u^2 := by
        rw [hu,hv] at tu
        nlinarith only [tu]
      obtain ⟨n,vn,un⟩ := ih v lt pv pell
      refine ⟨n+1,?_⟩
      rw [show 2*(n+1)+1=2*n+1+1+1 by omega,first m (2*n+1+1),second m (2*n+1+1),
        first m (2*n+1),second m (2*n+1),←vn,←un,ht,hu,hv]
      constructor <;> ring
    have hy : Y = 1 := by by_contra! h; rw [show Y=0 by omega] at eq; simp at eq
    rw [hy,one_pow,mul_one] at eq
    have h : X=m := by nlinarith
    exact ⟨0,by simp [A,terms,h],by simp [B,terms,hy]⟩

private theorem fresh_factor {m X n : ℕ} (hm : 0 < m)
    (xn : X = A m (2*n+1)) (hn : 0 < n)
    (supp : ∀ p : ℕ, p.Prime → p ∣ X → p ∣ m) : False := by
  obtain ⟨a,_,ha,_,_⟩ := linear m n
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (by omega : 2*n+1+m^2*a ≠ 1)
  have pm := supp p hp (by rw [xn,ha];exact dvd_mul_of_dvd_right dp _)
  have pn : p ∣ 2*n+1 :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow pm (by decide : 2 ≠ 0)) _)).mpr dp
  obtain ⟨j,hj⟩ := pn
  have odd : Odd (p*j) := ⟨n,hj.symm⟩
  obtain ⟨k,hk⟩ := (Nat.odd_mul.mp odd).1
  obtain ⟨i,hi⟩ := (Nat.odd_mul.mp odd).2
  have dvd : A m p ∣ X := by rw [xn,hj,hi];exact divides m p i
  obtain ⟨b,_,hb,_,ge⟩ := linear m k
  rw [←hk] at hb
  have pb : 0 < b := by have := hp.one_lt; omega
  obtain ⟨u,hu⟩ := pm
  have pu : 0 < u := by by_contra! h; rw [show u=0 by omega,mul_zero] at hu; omega
  have div : 1+m*u*b ∣ A m p := by
    rw [hb]
    exact ⟨m*p,by rw [hu]; ring⟩
  have pos : 0 < m*u*b := by positivity
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (by omega : 1+m*u*b ≠ 1)
  have qm := supp q hq (dq.trans (div.trans dvd))
  exact hq.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left qm _) _)).mpr dq)

/-- The only supported positive solution of X²+1=(m²+1)Y² is (m,1). -/
theorem supported {m X Y : ℕ} (hm : 0 < m) (hx : 0 < X)
    (eq : X^2+1 = (m^2+1)*Y^2)
    (supp : ∀ p : ℕ, p.Prime → p ∣ X → p ∣ m) : X = m ∧ Y = 1 := by
  obtain ⟨n,xn,yn⟩ := descend hm hx eq
  have h : n = 0 := Nat.eq_zero_of_not_pos (fun hn => fresh_factor hm xn hn supp)
  subst n
  exact ⟨by simpa [A,terms] using xn,by simpa [B,terms] using yn⟩

#print axioms supported
end ErdosWoods.Three.Benelux.Shared.NegativePell
