import Three.BeneluxDivisorBound

/-!
# Comparing smooth numbers up to a power of two

The two positive integers U and W are so close that their binary lengths
are equal or differ by one. After writing U = 2ᵃu and W = 2ᵇw, the
binary lengths of u,w therefore leave just two possible alignments.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Screen

def apart (u w : ℕ) : Bool :=
  decide (u ≤ w) || decide (w ≤ 262144*(u-w))

def aligned (u w : ℕ) : Bool :=
  let a := 2^w.log2*u
  let b := 2^u.log2*w
  apart a b && apart (2*a) b

def assignments (a b : ℕ) : Bool :=
  decide (2^105 ≤ a) || decide (2^105 ≤ b) ||
  ((decide (2^105 ≤ a*b) || (aligned (a*b) 1 && aligned 1 (a*b))) &&
    aligned a b && aligned b a)

def columns (a q : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => assignments a (q^k) && columns a q k

def scan (p q : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => columns (p^j) q 46 && scan p q j

theorem assignments_at {p q j k : ℕ} (good : scan p q 67 = true)
    (jl : j < 67) (kl : k < 46) : assignments (p^j) (q^k) = true := by
  have row {n : ℕ} (h : scan p q n = true) (l : j < n) :
      columns (p^j) q 46 = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [scan,Bool.and_eq_true] at h
      rcases (show j=n ∨ j<n by omega) with rfl|u
      · exact h.1
      exact ih h.2 u
  have col {n : ℕ} (h : columns (p^j) q n = true) (l : k < n) :
      assignments (p^j) (q^k) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [columns,Bool.and_eq_true] at h
      rcases (show k=n ∨ k<n by omega) with rfl|u
      · exact h.1
      exact ih h.2 u
  exact col (row good jl) kl

private theorem log_product {u : ℕ} (hu : 0<u) (a : ℕ) :
    (2^a*u).log2=a+u.log2 := by
  rw [Nat.log2_eq_iff (by positivity),pow_add,add_assoc,pow_add]
  exact ⟨Nat.mul_le_mul_left _ (Nat.log2_self_le hu.ne'),
    Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity)⟩

private theorem apart_scaled {U W t : ℕ} (big : W<U) (close : 262144*(U-W)<W)
    (a : apart (t*U) (t*W) = true) (tp : 0<t) : False := by
  rw [apart,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,←Nat.mul_sub] at a
  rcases a with h|h
  · exact (Nat.mul_lt_mul_of_pos_left big tp).not_ge h
  rw [mul_left_comm] at h
  exact (Nat.mul_lt_mul_of_pos_left close tp).not_ge h

theorem aligned_sound {u w : ℕ} (good : aligned u w = true)
    (hu : 0<u) (hw : 0<w) (a b : ℕ)
    (big : 2^b*w < 2^a*u) (close : 262144*(2^a*u-2^b*w)<2^b*w) : False := by
  let U := 2^a*u
  let W := 2^b*w
  have up : 0<U := by unfold U;positivity
  have wp : 0<W := by unfold W;positivity
  have s : W.log2≤U.log2 := Nat.le_of_not_gt (fun h =>
    ((Nat.log2_lt up.ne').mp h).not_ge ((Nat.log2_self_le wp.ne').trans big.le))
  have v : U.log2<W.log2+2 := by
    apply (Nat.log2_lt up.ne').mpr
    have w : W<2^(W.log2+1) := Nat.lt_log2_self
    rw [pow_succ]
    change W<U at big
    change 262144*(U-W)<W at close
    omega
  change (2^b*w).log2≤(2^a*u).log2 at s
  change (2^a*u).log2<(2^b*w).log2+2 at v
  rw [log_product hu,log_product hw] at s v
  unfold aligned at good
  dsimp only at good
  rw [Bool.and_eq_true] at good
  have g {a b n : ℕ} (h : apart a b=true) : apart (n*a) (n*b)=true := by
    rw [apart,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h ⊢
    rw [←Nat.mul_sub,mul_left_comm 262144]
    exact h.imp (Nat.mul_le_mul_left n) (Nat.mul_le_mul_left n)
  apply apart_scaled (t:=2^u.log2) big close _ (by positivity)
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,add_comm u.log2 a,add_comm u.log2 b]
  rcases (show a+u.log2=b+w.log2 ∨ a+u.log2=b+w.log2+1 by omega) with eq|eq
  · rw [eq,pow_add,pow_add,mul_assoc,mul_assoc]
    exact g good.1
  rw [eq,pow_succ,pow_add,pow_add]
  convert g (n:=2^b) good.2 using 2 <;> ring

#print axioms aligned_sound
end ErdosWoods.Three.Benelux.Dividing.Nine.Screen
