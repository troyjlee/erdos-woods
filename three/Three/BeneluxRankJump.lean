import Three.BeneluxRankSquare
import Three.BeneluxCenterSeven

/-!
# A necessary jump in the center valuation

When the center factors agree up to powers and factors of three, a
large jump in the center has to occur either on the entire part prime
to three or at three alone. In the latter case the valuation of N at
three and its first nonzero ternary digit are determined by the square
on the right side of the center identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared.Five

theorem powers_divide {A B i j : ℕ} (big : 1<B) (ip : 0 < i)
    (eq : A^i=B^j) (bound : A≤B) : A ∣ B := by
  obtain ⟨p,ha,hb⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl ip.ne') eq
  have pp : 1<p := by
    by_contra! h
    have t := Nat.pow_le_pow_left h (i / i.gcd j)
    rw [←hb,one_pow] at t
    exact big.not_ge t
  rw [ha,hb] at bound ⊢
  exact Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right pp).mp bound)

/-- The exceptional valuation pattern at 3. -/
def Jump (X V N : ℕ) : Prop :=
  3 ∣ X ∧ 6 * X.factorization 3 < V.factorization 3 ∧
    N.factorization 3 = 2 * X.factorization 3 ∧ away N % 3 = 1

private theorem first_digit {X V N : ℕ} (vx : V+N=(N+1)*X^2)
    (d : 3 ∣ N) (xp : 0<X) (np : 0<N) (vp : 0<V)
    (hi : 6 * X.factorization 3 < V.factorization 3) :
    N.factorization 3 = 2 * X.factorization 3 ∧ away N % 3 = 1 := by
  let k := X.factorization 3
  have dv : 3^(2*k+1) ∣ V :=
    (Nat.prime_three.pow_dvd_iff_le_factorization vp.ne').mpr (by unfold k;omega)
  have dx : X^2 = 3^(2*k)*(away X)^2 := by
    rw [mul_comm 2 k, pow_mul,←mul_pow]
    exact congrArg (·^2) (split X).symm
  have dn : 3^(2*k) ∣ N := by
    apply (Nat.dvd_add_iff_right ((Nat.pow_dvd_pow 3 (Nat.le_succ (2*k))).trans dv)).mpr
    rw [vx,dx]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨a,ha⟩ := dn
  obtain ⟨z,hz⟩ := dv
  have cut : 3*z+a=(N+1)*(away X)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(2*k))
    rw [dx,hz,pow_succ] at vx
    conv_lhs at vx => rw [ha]
    linarith only [vx]
  have ht : ¬3 ∣ away X :=
    Nat.prime_three.coprime_iff_not_dvd.mp (away_coprime xp).symm
  have r : (away X)^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (by omega : away X % 3=1 ∨ away X % 3=2) with h|h <;> rw [h]
  have u : a%3=1 := by
    have t := congrArg (·%3) cut
    rw [Nat.mul_mod (N+1), r] at t
    have h : (N+1)%3=1 := by omega
    rw [h] at t
    omega
  have nd : ¬3 ∣ a := by omega
  have red : away N = a := by
    rw [ha]
    exact Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_three nd
  refine ⟨?_,red.symm ▸ u⟩
  apply Nat.pow_right_injective (by decide : 1 < (3:ℕ))
  apply Nat.eq_of_mul_eq_mul_right (away_pos np)
  rw [split,red,←ha]

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem jump_of_divides (dv : away V ∣ (x+1)^6) : Jump (x+1) V N := by
  obtain ⟨_,vp,_⟩ := F.uvw
  have hi : 6*(x+1).factorization 3 < V.factorization 3 := by
    by_contra! le
    have d : 3^V.factorization 3 ∣ (x+1)^6 := by
      rw [Nat.prime_three.pow_dvd_iff_le_factorization (by positivity),
        Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact le
    have t := ((away_coprime (show 0<V by omega)).symm.pow_left _).mul_dvd_of_dvd_of_dvd d dv
    rw [split] at t
    apply Dividing.center_seven F.hx F.lt F.same ⟨U,F.left⟩ ⟨V,F.mid⟩ ⟨W,F.right⟩
    rw [F.mid,show 7=6+1 from rfl,pow_succ']
    exact Nat.mul_dvd_mul_left _ t
  have dv3 : 3 ∣ V := by
    have h : 3^1 ∣ V :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    rwa [pow_one] at h
  have dx := Nat.dvd_of_mem_primeFactors ((F.same 1 (by decide)).symm.subset
    (Nat.prime_three.mem_primeFactors
      (show 3 ∣ y+1 by rw [F.mid];exact dvd_mul_of_dvd_right dv3 _) (by omega)))
  exact ⟨dx,hi,first_digit F.center (F.center_support Nat.prime_three dv3)
    (by omega) (Nat.zero_lt_of_lt F.hn) (by omega) hi⟩

theorem reduced_shape {m n : ℕ} (mp : 0<m) (np : 0<n)
    (pow : away V ^ m=away N ^ n) :
    3 ∣ N ∧ ((SquarePart (away N) (x+1) ∧ (away N)^3 < away V ∧ (away N)^3 ∣ away V) ∨
      (Jump (x+1) V N ∧ (SquarePart (away N) (x+1) ∨ SquarePart (away V) (x+1) ∨
        away V=away N))) := by
  refine ⟨F.need_three mp pow,?_⟩
  rcases F.square_or_equal mp pow with ⟨lt,dn⟩|⟨lt,dv⟩|eq
  · rcases lt_or_ge ((away N)^3) (away V) with gt|le
    · refine .inl ⟨dn,gt,powers_divide (F.nontrivial.trans lt) np (j:=m*3) ?_ gt.le⟩
      rw [←pow_mul,mul_comm 3 n,pow_mul,←pow,←pow_mul]
    have d := powers_divide (Nat.one_lt_pow (by decide : 3≠0) F.nontrivial)
      (Nat.mul_pos mp (by decide : 0<3))
      (show away V^(m*3)=(away N^3)^n from by rw [pow_mul,pow,←pow_mul,←pow_mul,mul_comm 3 n]) le
    have dn3 : away N ^ 3 ∣ (x+1) ^ 6 := by
      rw [show 6=2*3 from rfl,pow_mul]
      exact pow_dvd_pow_of_dvd dn.divides 3
    exact .inr ⟨F.jump_of_divides (d.trans dn3),.inl dn⟩
  · exact .inr ⟨F.jump_of_divides (dv.divides.trans (Nat.pow_dvd_pow _ (by decide))),
      .inr (.inl dv)⟩
  have dx : away V ∣ (x+1)^2 := by
    have d : away V ∣ N := by rw [eq];exact away_dvd N
    apply (Nat.Coprime.of_dvd_left d (by simp : N.Coprime (N+1))).dvd_of_dvd_mul_left
    rw [←F.center]
    exact dvd_add (away_dvd V) d
  exact .inr ⟨F.jump_of_divides (dx.trans (Nat.pow_dvd_pow _ (by decide))),
    .inr (.inr eq)⟩

/-- An obstruction depending only on the multiplier N, with no bound
on x or y.  The second test is solely on the first nonzero ternary
digit of N and the parity of its position. -/
theorem independent_of_digit (sq : ¬ IsSquare (away N))
    (test : Odd (N.factorization 3) ∨ away N % 3 ≠ 1)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  rcases F.alternative h with ok|⟨m,n,mp,np,eq⟩
  · exact ok
  rcases (F.reduced_shape mp np eq).2 with ⟨⟨t,_,ht,_⟩,_⟩|⟨⟨_,_,hn,digit⟩,_⟩
  · exact (sq ⟨t,by rw [ht,pow_two]⟩).elim
  rcases test with ⟨k,hk⟩|ne
  · omega
  exact (ne digit).elim

/-- In particular the first nonzero ternary digit cannot be two. -/
theorem independent_of_two (digit : away N % 3 = 2)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  apply F.independent_of_digit _ (.inr (by omega)) h
  rintro ⟨u,eq⟩
  rw [eq,Nat.mul_mod] at digit
  rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h|h|h <;>
    rw [h] at digit <;> contradiction

end Frame

#print axioms Frame.independent_of_two
#print axioms Frame.reduced_shape
#print axioms Frame.independent_of_digit
end ErdosWoods.Three.Benelux.Shared.Five
