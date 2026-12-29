import Three.Benelux
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed Vieta recurrence for crossed fourth powers

Put N = u+v−uv, with (u,v) = (a+1,1−b/a) or
(−a,1−(b+1)/(a+1)). The two orientations yield N = b+1 and
N = −b, respectively. The integral parameter z satisfies
(u+v)² = zN. The Vieta operation replaces u by the other root
of this quadratic for fixed v.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

def N (u v : ℤ) : ℤ := u+v-u*v

def Law (z u v : ℤ) : Prop := (u+v)^2 = z*N u v

def other (z u v : ℤ) : ℤ := z-(z+2)*v-u

theorem N_comm (u v : ℤ) : N u v = N v u := by unfold N; ring

theorem Law.symm {z u v : ℤ} (h : Law z u v) : Law z v u := by
  unfold Law
  rw [N_comm, add_comm v u]
  exact h

theorem Law.rotate {z u v : ℤ} (h : Law z u v) : Law z v (other z u v) := by
  unfold Law N at *
  unfold other
  linear_combination h

theorem Law.product {z u v : ℤ} (h : Law z u v) :
    N u v * N v (other z u v) = v^4 := by
  unfold Law N at *
  unfold other
  linear_combination -(1-v)^2 * h

theorem other_twice (z u v : ℤ) : other z (other z u v) v = u := by
  unfold other
  ring

/-- Prime support inclusion and disjointness for signed integers. -/
def Covers (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y

def Apart (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y → False

theorem Apart.symm {x y : ℤ} (h : Apart x y) : Apart y x :=
  fun p hp a b => h p hp b a

theorem apart_one (x : ℤ) : Apart x 1 := by
  intro p hp _ hd
  exact hp.not_dvd_one (by exact_mod_cast hd)

theorem Covers.unit {x y : ℤ} (h : Covers x y) (apart : Apart x y) :
    x = 1 ∨ x = -1 := by
  suffices x.natAbs = 1 by omega
  by_contra hx
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd hx
  have d := Int.natCast_dvd.mpr dp
  exact apart p hp d (h p hp d)

/-- On the branch through a coordinate equal to one, the large
entry is a fourth power and adjacent factors are relatively prime. -/
def Regular (u v : ℤ) : Prop :=
  ∃ t s r : ℤ, u = t*s ∧ v = t*r ∧ N u v = t^4 ∧ Apart s t ∧ Apart r t

theorem Regular.symm {u v : ℤ} (h : Regular u v) : Regular v u := by
  obtain ⟨t,s,r,a,b,c,d,e⟩ := h
  exact ⟨t,r,s,b,a,(N_comm _ _).trans c,e,d⟩

theorem regular_one (v : ℤ) : Regular 1 v :=
  ⟨1,1,v,by ring,by ring,by unfold N; ring,apart_one _,apart_one _⟩

theorem Regular.rotate {z u v : ℤ} (h : Law z u v) (reg : Regular u v) (hv : v ≠ 0) :
    Regular v (other z u v) := by
  obtain ⟨t,s,r,_,vr,nt,_,ar⟩ := reg
  rw [vr] at hv
  have tn := left_ne_zero_of_mul hv
  have rn := right_ne_zero_of_mul hv
  have prod := h.product
  rw [nt,congrArg (·^4) vr,mul_pow] at prod
  have eq := mul_left_cancel₀ (pow_ne_zero 4 tn) prod
  have div : r ∣ other z u v := by
    have dv : r ∣ v := vr.symm ▸ dvd_mul_left _ _
    have dn : r ∣ N v (other z u v) := eq.symm ▸ dvd_pow_self _ (by decide : 4 ≠ 0)
    have da := dvd_add dn (dvd_mul_of_dvd_left dv (other z u v))
    unfold N at da
    rw [sub_add_cancel] at da
    exact (dvd_add_right dv).mp da
  obtain ⟨w,hw⟩ := div
  refine ⟨r,t,w,by rw [vr,mul_comm],hw,eq,ar.symm,?_⟩
  have ee : t+w-r*t*w = r^3 := by
    apply mul_left_cancel₀ rn
    rw [hw,vr] at eq
    unfold N at eq
    linear_combination eq
  intro p hp dw dr
  have hit := dvd_add (dvd_pow dr (by decide : 3 ≠ 0)) (dvd_mul_of_dvd_right dw (r*t))
  rw [←ee,sub_add_cancel] at hit
  exact ar p hp dr ((dvd_add_left dw).mp hit)

theorem Regular.divides {u v : ℤ} (reg : Regular u v) (cover : Covers u (N u v)) :
    u ∣ N u v := by
  obtain ⟨t,s,r,us,_,nt,apart,_⟩ := reg
  have cv : Covers s t := by
    intro p hp dp
    have got := cover p hp (us.symm ▸ dvd_mul_of_dvd_right dp t)
    rw [nt] at got
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow got
  rw [nt,us]
  rcases cv.unit apart with rfl|rfl <;> simp

/-- The possibly singular sequence from the pair (0,0). -/
def orbit (z : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | n+2 => other z (orbit z n) (orbit z (n+1))

def Reach (z u v : ℤ) : Prop :=
  ∃ n : ℕ, u = orbit z n ∧ v = orbit z (n+1)

def Shape (z u v : ℤ) : Prop := Regular u v ∨ Reach z u v ∨ Reach z v u

theorem Shape.symm {z u v : ℤ} (h : Shape z u v) : Shape z v u := by
  rcases h with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem Shape.rotate {z u v : ℤ} (h : Law z u v) (sh : Shape z u v) (hv : v ≠ 0) :
    Shape z v (other z u v) := by
  rcases sh with h'|⟨n,rfl,rfl⟩|⟨n,rfl,rfl⟩
  · exact .inl (h'.rotate h hv)
  · exact .inr (.inl ⟨n+1,rfl,(orbit.eq_3 _ _).symm⟩)
  · cases n with
    | zero => exact (hv (orbit.eq_1 _)).elim
    | succ n =>
      refine .inr (.inr ⟨n,?_,rfl⟩)
      rw [orbit.eq_3,other_twice]

theorem Shape.back {z u v : ℤ} (h : Law z u v) (sh : Shape z v (other z u v)) (hv : v ≠ 0) :
    Shape z u v := by
  have hit := (sh.symm.rotate h.rotate.symm hv).symm
  rwa [other_twice] at hit

end ErdosWoods.Three.Benelux.Vieta
