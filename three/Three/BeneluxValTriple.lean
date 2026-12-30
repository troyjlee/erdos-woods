import Three.BeneluxValIdentity

/-!
# The multiplier bound for every dividing triple

The endpoint and center congruences hold for arbitrary s, with no
restriction on its size relative to the smaller start x.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared.Val

structure Frame (x y s U V W : ℕ) : Prop where
  hx : 1<x
  lt : x<y
  same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors
  left : y=x*U
  mid : y+1=(x+1)*V
  right : y+2=(x+2)*W
  gap : 2*(y-x)=x*(x+1)*(x+2)*s

namespace Frame
variable {x y s U V W : ℕ} (F : Frame x y s U V W)
include F

theorem lower : 1154 ≤ s := by
  obtain ⟨r,lo,e⟩ := dividing_gap_1154 F.hx F.lt F.same ⟨U,F.left⟩ ⟨V,F.mid⟩ ⟨W,F.right⟩
  have xp := Nat.zero_lt_of_lt F.hx
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<x*(x+1)*(x+2)) (F.gap.symm.trans e)
  omega

theorem quotients : 1<U ∧ 1<V ∧ 1<W := by
  have := F.lt
  exact ⟨Nat.lt_of_mul_lt_mul_left (a:=x) (by rw [mul_one,←F.left];omega),
    Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←F.mid];omega),
    Nat.lt_of_mul_lt_mul_left (a:=x+2) (by rw [mul_one,←F.right];omega)⟩

theorem coprime : (U*W).Coprime V := by
  obtain ⟨_,u,w⟩ := quotient_coprime F.hx F.lt F.same F.left F.mid F.right F.gap
  exact u.mul_left w

theorem positions :
    2*U=2+(x+1)*(x+2)*s ∧ 2*V=2+x*(x+2)*s ∧ 2*W=2+x*(x+1)*s := by
  have hx := F.hx
  have q : 2*y=2*x+x*(x+1)*(x+2)*s := by have := F.lt;have := F.gap;omega
  refine ⟨?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0<x by omega)
    linarith only [q,F.left]
  · apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [q,F.mid]
  apply Nat.eq_of_mul_eq_mul_left (show 0<x+2 by omega)
  linarith only [q,F.right]

theorem middle : 2*V+(s-2)=s*(x+1)^2 := by
  have := F.lower
  linarith only [F.positions.2.1,Nat.sub_add_cancel (show 2≤s by omega)]

theorem identity : 2*(U*W)=2*V^2+s*(V+1) := by
  obtain ⟨a,b,c⟩ := F.positions
  have u : 2*U=2*V+(x+2)*s := by linarith only [a,b]
  have w : 2*V=2*W+x*s := by linarith only [b,c]
  have p := congrArg (· * (2*W)) u
  have q := congrArg (· * (2*V+(x+2)*s)) w
  linarith only [p,q,congrArg (· * s) b]

theorem divides : endpoint s U V W * center s V ∣ Q s V :=
  simultaneous (by have := F.lower;omega) (Nat.zero_lt_of_lt F.quotients.2.1)
    F.coprime F.identity

theorem bound : s^4 < 232*(x+1)^2 * loss s U V W :=
  loss_bound F.lower (by have := F.hx;omega) (Nat.zero_lt_of_lt F.quotients.2.1)
    F.coprime F.identity F.middle

end Frame

theorem valuation_bound {x y s U V W : ℕ} (hx : 1<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y=x*U) (m : y+1=(x+1)*V) (r : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    endpoint s U V W * center s V ∣ Q s V ∧ s^4 < 232*(x+1)^2 * loss s U V W :=
  let F : Frame x y s U V W := ⟨hx,lt,same,l,m,r,gap⟩
  ⟨F.divides,F.bound⟩

#print axioms valuation_bound
end ErdosWoods.Three.Benelux.Shared.Val
