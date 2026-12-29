import Mathlib.Data.Nat.Prime.Basic


/-!
# Divisors supported on a small base

The table contains factorizations of the bases from 2 through 146.
Its entries are checked below. The enumeration stops a branch when
the running product exceeds the supplied bound.
-/

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Tight

def factors : ℕ → List (ℕ × ℕ)
  | 2 => [(2,1)]
  | 3 => [(3,1)]
  | 4 => [(2,2)]
  | 5 => [(5,1)]
  | 6 => [(3,1),(2,1)]
  | 7 => [(7,1)]
  | 8 => [(2,3)]
  | 9 => [(3,2)]
  | 10 => [(5,1),(2,1)]
  | 11 => [(11,1)]
  | 12 => [(3,1),(2,2)]
  | 13 => [(13,1)]
  | 14 => [(7,1),(2,1)]
  | 15 => [(5,1),(3,1)]
  | 16 => [(2,4)]
  | 17 => [(17,1)]
  | 18 => [(3,2),(2,1)]
  | 19 => [(19,1)]
  | 20 => [(5,1),(2,2)]
  | 21 => [(7,1),(3,1)]
  | 22 => [(11,1),(2,1)]
  | 23 => [(23,1)]
  | 24 => [(3,1),(2,3)]
  | 25 => [(5,2)]
  | 26 => [(13,1),(2,1)]
  | 27 => [(3,3)]
  | 28 => [(7,1),(2,2)]
  | 29 => [(29,1)]
  | 30 => [(5,1),(3,1),(2,1)]
  | 31 => [(31,1)]
  | 32 => [(2,5)]
  | 33 => [(11,1),(3,1)]
  | 34 => [(17,1),(2,1)]
  | 35 => [(7,1),(5,1)]
  | 36 => [(3,2),(2,2)]
  | 37 => [(37,1)]
  | 38 => [(19,1),(2,1)]
  | 39 => [(13,1),(3,1)]
  | 40 => [(5,1),(2,3)]
  | 41 => [(41,1)]
  | 42 => [(7,1),(3,1),(2,1)]
  | 43 => [(43,1)]
  | 44 => [(11,1),(2,2)]
  | 45 => [(5,1),(3,2)]
  | 46 => [(23,1),(2,1)]
  | 47 => [(47,1)]
  | 48 => [(3,1),(2,4)]
  | 49 => [(7,2)]
  | 50 => [(5,2),(2,1)]
  | 51 => [(17,1),(3,1)]
  | 52 => [(13,1),(2,2)]
  | 53 => [(53,1)]
  | 54 => [(3,3),(2,1)]
  | 55 => [(11,1),(5,1)]
  | 56 => [(7,1),(2,3)]
  | 57 => [(19,1),(3,1)]
  | 58 => [(29,1),(2,1)]
  | 59 => [(59,1)]
  | 60 => [(5,1),(3,1),(2,2)]
  | 61 => [(61,1)]
  | 62 => [(31,1),(2,1)]
  | 63 => [(7,1),(3,2)]
  | 64 => [(2,6)]
  | 65 => [(13,1),(5,1)]
  | 66 => [(11,1),(3,1),(2,1)]
  | 67 => [(67,1)]
  | 68 => [(17,1),(2,2)]
  | 69 => [(23,1),(3,1)]
  | 70 => [(7,1),(5,1),(2,1)]
  | 71 => [(71,1)]
  | 72 => [(3,2),(2,3)]
  | 73 => [(73,1)]
  | 74 => [(37,1),(2,1)]
  | 75 => [(5,2),(3,1)]
  | 76 => [(19,1),(2,2)]
  | 77 => [(11,1),(7,1)]
  | 78 => [(13,1),(3,1),(2,1)]
  | 79 => [(79,1)]
  | 80 => [(5,1),(2,4)]
  | 81 => [(3,4)]
  | 82 => [(41,1),(2,1)]
  | 83 => [(83,1)]
  | 84 => [(7,1),(3,1),(2,2)]
  | 85 => [(17,1),(5,1)]
  | 86 => [(43,1),(2,1)]
  | 87 => [(29,1),(3,1)]
  | 88 => [(11,1),(2,3)]
  | 89 => [(89,1)]
  | 90 => [(5,1),(3,2),(2,1)]
  | 91 => [(13,1),(7,1)]
  | 92 => [(23,1),(2,2)]
  | 93 => [(31,1),(3,1)]
  | 94 => [(47,1),(2,1)]
  | 95 => [(19,1),(5,1)]
  | 96 => [(3,1),(2,5)]
  | 97 => [(97,1)]
  | 98 => [(7,2),(2,1)]
  | 99 => [(11,1),(3,2)]
  | 100 => [(5,2),(2,2)]
  | 101 => [(101,1)]
  | 102 => [(17,1),(3,1),(2,1)]
  | 103 => [(103,1)]
  | 104 => [(13,1),(2,3)]
  | 105 => [(7,1),(5,1),(3,1)]
  | 106 => [(53,1),(2,1)]
  | 107 => [(107,1)]
  | 108 => [(3,3),(2,2)]
  | 109 => [(109,1)]
  | 110 => [(11,1),(5,1),(2,1)]
  | 111 => [(37,1),(3,1)]
  | 112 => [(7,1),(2,4)]
  | 113 => [(113,1)]
  | 114 => [(19,1),(3,1),(2,1)]
  | 115 => [(23,1),(5,1)]
  | 116 => [(29,1),(2,2)]
  | 117 => [(13,1),(3,2)]
  | 118 => [(59,1),(2,1)]
  | 119 => [(17,1),(7,1)]
  | 120 => [(5,1),(3,1),(2,3)]
  | 121 => [(11,2)]
  | 122 => [(61,1),(2,1)]
  | 123 => [(41,1),(3,1)]
  | 124 => [(31,1),(2,2)]
  | 125 => [(5,3)]
  | 126 => [(7,1),(3,2),(2,1)]
  | 127 => [(127,1)]
  | 128 => [(2,7)]
  | 129 => [(43,1),(3,1)]
  | 130 => [(13,1),(5,1),(2,1)]
  | 131 => [(131,1)]
  | 132 => [(11,1),(3,1),(2,2)]
  | 133 => [(19,1),(7,1)]
  | 134 => [(67,1),(2,1)]
  | 135 => [(5,1),(3,3)]
  | 136 => [(17,1),(2,3)]
  | 137 => [(137,1)]
  | 138 => [(23,1),(3,1),(2,1)]
  | 139 => [(139,1)]
  | 140 => [(7,1),(5,1),(2,2)]
  | 141 => [(47,1),(3,1)]
  | 142 => [(71,1),(2,1)]
  | 143 => [(13,1),(11,1)]
  | 144 => [(3,2),(2,4)]
  | 145 => [(29,1),(5,1)]
  | 146 => [(73,1),(2,1)]
  | _ => []

def branch (f : ℕ → List ℕ) (p cap : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, a => if Nat.ble a cap then f a ++ branch f p cap n (a*p) else []

def enumerate (cap : ℕ) : List (ℕ × ℕ) → ℕ → List ℕ
  | [], a => [a]
  | (p,k)::ps, a => branch (enumerate cap ps) p cap (39*k+1) a

def divisors (A cap : ℕ) := enumerate cap (factors A) 1

private def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,k)::ps => p^k * value ps

private def primes (ps : List (ℕ × ℕ)) := ps.all fun t => decide t.1.Prime

private theorem table : ∀ a : Fin 147, 2 ≤ a.val →
    value (factors a.val) = a.val ∧ primes (factors a.val) = true := by
  decide +kernel

private theorem in_branch {f : ℕ → List ℕ} {p cap n a i t : ℕ}
    (pos : 0 < p) (range : i < n) (bound : a*p^i ≤ cap) (h : t ∈ f (a*p^i)) :
    t ∈ branch f p cap n a := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have ha : a ≤ cap := (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)).trans bound
    rw [branch, ite_eq_left (Nat.ble_eq.mpr ha), List.mem_append]
    cases i with
    | zero => exact .inl (by simpa using h)
    | succ j =>
      rw [pow_succ', ←mul_assoc] at bound h
      exact .inr (ih (by omega) bound h)

private theorem in_list {ps : List (ℕ × ℕ)} (ok : primes ps = true)
    {a d cap : ℕ} (pos : 0 < d) (div : d ∣ value ps ^ 39) (bound : a*d ≤ cap) :
    a*d ∈ enumerate cap ps a := by
  induction ps generalizing a d with
  | nil =>
    have h := Nat.eq_one_of_dvd_one (by simpa [value] using div : d ∣ 1)
    simp [h,enumerate]
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    change ((decide p.Prime) && primes ps) = true at ok
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
    have pr : p.Prime := of_decide_eq_true h₁
    rw [value, mul_pow,←pow_mul,mul_comm k 39] at div
    obtain ⟨u,v,hg,hv,rfl⟩ := Nat.dvd_mul.mp div
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow pr).mp hg
    have pv := Nat.pos_of_mul_pos_left pos
    rw [←mul_assoc] at bound ⊢
    rw [enumerate]
    exact in_branch (i:=i) pr.pos (by omega)
      ((Nat.le_mul_of_pos_right _ pv).trans bound) (ih h₂ pv hv bound)

theorem mem_divisors {A D cap : ℕ} (low : 2 ≤ A) (high : A ≤ 146)
    (div : D ∣ A^39) (cost : D ≤ cap) : D ∈ divisors A cap := by
  have p := Nat.pos_of_dvd_of_pos div (Nat.pow_pos (by omega : 0 < A))
  obtain ⟨h,ok⟩ := table ⟨A,by omega⟩ low
  change value (factors A) = A at h
  change primes (factors A) = true at ok
  rw [←h] at div
  simpa [divisors] using in_list ok (a:=1) (cap:=cap) p div (by simpa using cost)

#print axioms mem_divisors
end ErdosWoods.Three.Benelux.Tight
