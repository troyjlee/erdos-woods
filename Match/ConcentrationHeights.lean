import Match.ConcentrationCount
import Three.BeneluxConcentrationResidue

/-!
# Two moduli for a given smaller center and prime

B is the ninth power of the full p-part of X. Put D = p^v_p(E).
One modulus uses a lower bound for D. A second suffices for the
alternative where B D already exceeds the general multiplier bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000
noncomputable section
namespace ErdosWoods.Three.SinglePrime
open Benelux Real Comparison.Orders

def admissible (X C : ℕ) : Prop :=
  X^8 < 2^1080*C^13 ∧ (X<2^47*C^2 ∨ X^5<2^70*C^16)

variable {X C E B s f i p : ℕ}

theorem cost (xp : 0<X) (cp : 0<C) (a : admissible X C) :
    8*log X < 1080*log 2 + 13*log C ∧
    (log X < 47*log 2+2*log C ∨ 5*log X<70*log 2+16*log C) := by
  constructor
  · have j := log_lt_log (by positivity : (0:ℝ)<(X:ℝ)^8)
      (show (X:ℝ)^8<2^1080*(C:ℝ)^13 by exact_mod_cast a.1)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at j
    norm_num only [Nat.cast_ofNat] at j
    exact j
  rcases a.2 with h|h
  · have j := log_lt_log (by positivity : (0:ℝ)<X)
      (show (X:ℝ)<2^47*(C:ℝ)^2 by exact_mod_cast h)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at j
    norm_num only [Nat.cast_ofNat] at j
    exact .inl j
  have j := log_lt_log (by positivity : (0:ℝ)<(X:ℝ)^5)
    (show (X:ℝ)^5<2^70*(C:ℝ)^16 by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at j
  norm_num only [Nat.cast_ofNat] at j
  exact .inr j

theorem wide {x b : ℕ} (z : 2^(x+b*f)≤X) :
    x*log 2 + (b:ℝ)*level f ≤ log X := by
  have j := log_le_log (by positivity : (0:ℝ)<2^(x+b*f))
    (show (2:ℝ)^(x+b*f) ≤ X by exact_mod_cast z)
  rw [log_pow,←level_def,level_add,level_mul] at j
  exact j

theorem high {x : ℕ} (z : 2^(x+f)≤B) : x*log 2 + level f ≤ log B := by
  have j := log_le_log (by positivity : (0:ℝ)<2^(x+f))
    (show (2:ℝ)^(x+f) ≤ B by exact_mod_cast z)
  rw [log_pow,←level_def,level_add] at j
  exact j

theorem full_size (xp : 0<X) (bp : 2^9≤B) (sp : 0<s)
    (pr : p.Prime) (a : admissible X (2^f*p^i))
    (upper : log s ≤ 0.596992*log X + 31*log 2)
    (big : 2^(5720+55*f)≤X ∨ 2^(110+f)≤B) : s<B*p^i := by
  have pp := pr.pos
  have pos : 0<B := by omega
  obtain ⟨cost,h⟩ := cost xp (by positivity) a
  push_cast at cost h
  rw [log_mul (by positivity) (by positivity),log_pow,←level_def] at cost h
  have target : (s:ℝ)<B*(p:ℝ)^i := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity)]
    rcases big with height|factor
    · have l := wide height
      have b := high (x:=9) (f:=0) (B:=B) (by simpa using bp)
      have f0 : level 0=0 := by simp [level]
      have fp := level_le (Nat.zero_le f)
      norm_num only [Nat.cast_ofNat] at l b
      linarith only [l,b,f0,fp,cost,upper,log_two_gt_d9]
    have l := high factor
    norm_num only [Nat.cast_ofNat] at l
    rcases h with h|h <;> linarith only [l,cost,h,upper,log_two_gt_d9]
  exact_mod_cast target

theorem split_size {D : ℕ} (xp : 0<X) (bp : 2^9≤B) (sp : 0<s)
    (pr : p.Prime) (a : admissible X (2^f*p^i)) (ep : 0<E) (dp : 0<D)
    (limit : E≤2^f*D) (short : (B*D)^5≤2^155*X^3)
    (upper : log s ≤ 0.332993*log X + 32*log 2 + 0.10166*log E)
    (big : 2^(490+5*f)≤X ∨ 2^(56+f)≤B) : s<B*p^i := by
  have pp := pr.pos
  have pos : 0<B := by omega
  obtain ⟨cost,h⟩ := cost xp (by positivity) a
  push_cast at cost h
  rw [log_mul (by positivity) (by positivity),log_pow,←level_def] at cost h
  have cap := log_le_log (by positivity : (0:ℝ)<E)
    (show (E:ℝ)≤2^f*D by exact_mod_cast limit)
  rw [log_mul (by positivity) (by positivity),log_pow,←level_def] at cap
  have low := log_le_log (by positivity : (0:ℝ)<((B:ℝ)*D)^5)
    (show ((B:ℝ)*D)^5≤2^155*(X:ℝ)^3 by exact_mod_cast short)
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at low
  norm_num only [Nat.cast_ofNat] at low
  have target : (s:ℝ)<B*(p:ℝ)^i := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity)]
    rcases big with height|factor
    · have l := wide height
      have b := high (x:=9) (f:=0) (B:=B) (by simpa using bp)
      have f0 : level 0=0 := by simp [level]
      have fp := level_le (Nat.zero_le f)
      norm_num only [Nat.cast_ofNat] at l b
      linarith only [l,b,f0,fp,cost,upper,low,cap,log_two_gt_d9]
    have l := high factor
    norm_num only [Nat.cast_ofNat] at l
    have x0 := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
    rcases h with h|h <;> linarith only [l,cost,h,upper,low,cap,x0,log_two_gt_d9]
  exact_mod_cast target

theorem second_size {T : ℕ} (xp : 0<X) (sp : 0<s) (tp : 0<T)
    (large : 2^155*X^3<T^5) (upper : log s ≤ 0.596992*log X + 31*log 2) :
    s<T := by
  have z := log_lt_log (by positivity : (0:ℝ)<2^155*(X:ℝ)^3)
    (show 2^155*(X:ℝ)^3<(T:ℝ)^5 by exact_mod_cast large)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  have x0 := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  have a : (s:ℝ)<T := (log_lt_log_iff (by positivity) (by positivity)).mp (by
    linarith only [z,x0,upper])
  exact_mod_cast a

#print axioms full_size
#print axioms split_size
end ErdosWoods.Three.SinglePrime
