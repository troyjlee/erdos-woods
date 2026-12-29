import Mathlib.Data.Nat.Prime.Basic

/-!
# Divisors supported on a small base

The table contains factorizations of the bases from 2 through 211.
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
  | 147 => [(7,2),(3,1)]
  | 148 => [(37,1),(2,2)]
  | 149 => [(149,1)]
  | 150 => [(5,2),(3,1),(2,1)]
  | 151 => [(151,1)]
  | 152 => [(19,1),(2,3)]
  | 153 => [(17,1),(3,2)]
  | 154 => [(11,1),(7,1),(2,1)]
  | 155 => [(31,1),(5,1)]
  | 156 => [(13,1),(3,1),(2,2)]
  | 157 => [(157,1)]
  | 158 => [(79,1),(2,1)]
  | 159 => [(53,1),(3,1)]
  | 160 => [(5,1),(2,5)]
  | 161 => [(23,1),(7,1)]
  | 162 => [(3,4),(2,1)]
  | 163 => [(163,1)]
  | 164 => [(41,1),(2,2)]
  | 165 => [(11,1),(5,1),(3,1)]
  | 166 => [(83,1),(2,1)]
  | 167 => [(167,1)]
  | 168 => [(7,1),(3,1),(2,3)]
  | 169 => [(13,2)]
  | 170 => [(17,1),(5,1),(2,1)]
  | 171 => [(19,1),(3,2)]
  | 172 => [(43,1),(2,2)]
  | 173 => [(173,1)]
  | 174 => [(29,1),(3,1),(2,1)]
  | 175 => [(7,1),(5,2)]
  | 176 => [(11,1),(2,4)]
  | 177 => [(59,1),(3,1)]
  | 178 => [(89,1),(2,1)]
  | 179 => [(179,1)]
  | 180 => [(5,1),(3,2),(2,2)]
  | 181 => [(181,1)]
  | 182 => [(13,1),(7,1),(2,1)]
  | 183 => [(61,1),(3,1)]
  | 184 => [(23,1),(2,3)]
  | 185 => [(37,1),(5,1)]
  | 186 => [(31,1),(3,1),(2,1)]
  | 187 => [(17,1),(11,1)]
  | 188 => [(47,1),(2,2)]
  | 189 => [(7,1),(3,3)]
  | 190 => [(19,1),(5,1),(2,1)]
  | 191 => [(191,1)]
  | 192 => [(3,1),(2,6)]
  | 193 => [(193,1)]
  | 194 => [(97,1),(2,1)]
  | 195 => [(13,1),(5,1),(3,1)]
  | 196 => [(7,2),(2,2)]
  | 197 => [(197,1)]
  | 198 => [(11,1),(3,2),(2,1)]
  | 199 => [(199,1)]
  | 200 => [(5,2),(2,3)]
  | 201 => [(67,1),(3,1)]
  | 202 => [(101,1),(2,1)]
  | 203 => [(29,1),(7,1)]
  | 204 => [(17,1),(3,1),(2,2)]
  | 205 => [(41,1),(5,1)]
  | 206 => [(103,1),(2,1)]
  | 207 => [(23,1),(3,2)]
  | 208 => [(13,1),(2,4)]
  | 209 => [(19,1),(11,1)]
  | 210 => [(7,1),(5,1),(3,1),(2,1)]
  | 211 => [(211,1)]
  | _ => []

def branch (f : ℕ → List ℕ) (p cap : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, a => if Nat.ble a cap then f a ++ branch f p cap n (a*p) else []

def enumerateAt (e cap : ℕ) : List (ℕ × ℕ) → ℕ → List ℕ
  | [], a => [a]
  | (p,k)::ps, a => branch (enumerateAt e cap ps) p cap (e*k+1) a

def enumerate (cap : ℕ) := enumerateAt 39 cap

def divisors (A cap : ℕ) := enumerate cap (factors A) 1

def divisors40 (A cap : ℕ) := enumerateAt 40 cap (factors A) 1

private def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,k)::ps => p^k * value ps

private def primes (ps : List (ℕ × ℕ)) := ps.all fun t => decide t.1.Prime

private theorem table : ∀ a : Fin 212, 2 ≤ a.val →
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
    {a d cap e : ℕ} (pos : 0 < d) (div : d ∣ value ps ^ e) (bound : a*d ≤ cap) :
    a*d ∈ enumerateAt e cap ps a := by
  induction ps generalizing a d with
  | nil =>
    have h := Nat.eq_one_of_dvd_one (by simpa [value] using div : d ∣ 1)
    simp [h,enumerateAt]
  | cons t ps ih =>
    obtain ⟨p,k⟩ := t
    change ((decide p.Prime) && primes ps) = true at ok
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
    have pr : p.Prime := of_decide_eq_true h₁
    rw [value, mul_pow,←pow_mul,mul_comm k e] at div
    obtain ⟨u,v,hg,hv,rfl⟩ := Nat.dvd_mul.mp div
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow pr).mp hg
    have pv := Nat.pos_of_mul_pos_left pos
    rw [←mul_assoc] at bound ⊢
    rw [enumerateAt]
    exact in_branch (i:=i) pr.pos (by omega)
      ((Nat.le_mul_of_pos_right _ pv).trans bound) (ih h₂ pv hv bound)

private theorem mem_power {A D cap e : ℕ} (low : 2 ≤ A) (high : A ≤ 211)
    (div : D ∣ A^e) (cost : D ≤ cap) : D ∈ enumerateAt e cap (factors A) 1 := by
  have p := Nat.pos_of_dvd_of_pos div (Nat.pow_pos (by omega : 0 < A))
  obtain ⟨h,ok⟩ := table ⟨A,by omega⟩ low
  change value (factors A) = A at h
  change primes (factors A) = true at ok
  rw [←h] at div
  simpa only [one_mul] using in_list ok (a:=1) (cap:=cap) p div (by simpa using cost)

theorem mem_divisors {A D cap : ℕ} (low : 2 ≤ A) (high : A ≤ 146)
    (div : D ∣ A^39) (cost : D ≤ cap) : D ∈ divisors A cap :=
  mem_power low (by omega) div cost

theorem mem_divisors40 {A D cap : ℕ} (low : 2 ≤ A) (high : A ≤ 211)
    (div : D ∣ A^40) (cost : D ≤ cap) : D ∈ divisors40 A cap :=
  mem_power low high div cost

#print axioms mem_divisors
#print axioms mem_divisors40
end ErdosWoods.Three.Benelux.Tight
