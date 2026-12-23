module

public import Grid.Comparison.CRTData

/-!
# Arithmetic checker for the four-term truncation intervals

An interval starts at `L` and has `y + 3 ≤ Y`. A row concerns a fixed
prefix `a`. Primes in an initial segment are too small to cross the
block. For the middle segment we enumerate all CRT assignments. When
`a` is itself prime we can rule out most of the remaining pairs by a
single modular separation test, without computing any CRT inverses.

The checker uses only natural-number arithmetic and structural recursion.
The certificate generator is outside the trusted base.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT

/-- Prime number at zero-based index `i`, or the sentinel at `count`. -/
def atIndex (i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight packed (Nat.mul i 17)) 131072

def prime (q : Nat) : Bool :=
  bif Nat.ble q 283 then Nat.beq (Nat.mod (Nat.shiftRight mask q) 2) 1
  else Nat.ble q bound && Nat.beq (Nat.gcd q wheel) 1

def through : Nat → Nat
  | 0 => 1
  | i+1 => Nat.lcm (atIndex i) (through i)

/-- If successful, no positive multiple `t*A` with `t ≤ K` lies within
three of a multiple of `m`. The witness is a small multiplier `b`. -/
def separate (A K b m : Nat) : Bool :=
  let r := Nat.mod (Nat.mul A b) m
  let s := bif Nat.ble (Nat.add r r) m then r else Nat.sub m r
  let c := Nat.add (Nat.mul 3 b) 1
  Nat.ble c s && Nat.ble (Nat.add (Nat.mul K s) c) m

/-- A packed row of separation witnesses, little-endian and stored minus one. -/
def wide (g A K first width bits : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let p := atIndex (Nat.add first n)
    let b := Nat.add (Nat.mod (Nat.shiftRight bits (Nat.mul n width)) (Nat.pow 2 width)) 1
    separate A K b (Nat.pow p g) && wide g A K first width bits n

/-- For each prime in the squarefree support `w`, count the copies
in `n` beyond the first `t`. The exponent `N` bounds all valuations. -/
def excess (t N w n : Nat) : Nat :=
  let s := Nat.gcd n w
  Nat.div (Nat.gcd n (Nat.pow s N)) (Nat.gcd n (Nat.pow s t))

/-- Truncating on the whole block saves three gcd tests in the common
case. If that upper bound is inconclusive, truncate separately. -/
def passes (g w y : Nat) : Bool :=
  let n₁ := Nat.add y 1
  let n₂ := Nat.add y 2
  let n₃ := Nat.add y 3
  let f := excess (Nat.sub g 1) (Nat.mul 68 g) w
  Nat.ble (f (Nat.mul (Nat.mul y n₁) (Nat.mul n₂ n₃))) y ||
    Nat.ble (Nat.mul (Nat.mul (f y) (f n₁)) (Nat.mul (f n₂) (f n₃))) y

/-- Decode prime factors and one negative inverse per prime power.
The active modulus is `M`, the unprocessed part of its root is `m`.
A return value with zero first coordinate denotes failure. -/
def unpack (g M w : Nat) : Nat → Nat → Nat → Nat × List Nat
  | 0, _, _ => (0, [])
  | fuel+1, m, z =>
    bif Nat.beq m 1 then (w, []) else
    let q := Nat.mod z 131072
    let f := Nat.gcd m (Nat.pow q 32)
    let t := Nat.pow f g
    let h := Nat.shiftRight z 17
    let c := Nat.mul (Nat.div M t) (Nat.mod h t)
    bif prime q && Nat.ble 2 f && Nat.beq (Nat.mod (Nat.add c 1) t) 0 then
      let r := unpack g M w fuel (Nat.div m f) (Nat.div h t)
      (Nat.lcm q r.1, c :: r.2)
    else (0, [])

/-- Sweep the four choices of each offset. The inner loop uses only
additions, reducing the sum modulo the product at each leaf. -/
def visit (g lo hi M w : Nat) : List Nat → Nat → Bool
  | [], r =>
    let y := Nat.mod r M
    Nat.ble (Nat.add y 1) lo || Nat.ble (Nat.add hi 1) y || passes g w y
  | c :: cs, r =>
    let r₁ := Nat.add r c
    let r₂ := Nat.add r₁ c
    let r₃ := Nat.add r₂ c
    visit g lo hi M w cs r && visit g lo hi M w cs r₁ &&
    visit g lo hi M w cs r₂ && visit g lo hi M w cs r₃

def one (g L Y a i z : Nat) : Bool :=
  let p := atIndex i
  let m := Nat.mul a p
  let M := Nat.pow m g
  let r := unpack g M (through (Nat.add i 1)) 12 m z
  let t := Nat.sub (Nat.pow a g) 3
  let u := Nat.sub Y 3
  let v := Nat.sub M 4
  Nat.ble 1 r.1 &&
    visit g (bif Nat.ble L t then t else L) (bif Nat.ble u v then u else v) M r.1 r.2 0

def middle (g L Y a : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, z :: zs => one g L Y a i z && middle g L Y a (Nat.add i 1) zs

structure Row where
  divisor : Nat
  start : Nat
  stop : Nat
  width : Nat
  bits : Nat
  codes : List Nat

def row (g L Y a : Nat) (r : Row) : Bool :=
  let cut := Nat.add r.start r.codes.length
  let d := r.divisor
  let stopVal := atIndex r.stop
  let A := Nat.pow a g
  Nat.ble r.stop count && Nat.ble cut r.stop &&
  Nat.ble 2 d && Nat.beq (Nat.mod a d) 0 &&
  (Nat.ble (Nat.add d 1) stopVal || Nat.ble a stopVal) &&
  (Nat.beq r.start 0 ||
   Nat.ble (Nat.pow (Nat.mul a (atIndex (Nat.sub r.start 1))) g) (Nat.add L 3)) &&
  middle g L Y a r.start r.codes &&
  (Nat.beq cut r.stop ||
    (prime a && wide g A (Nat.div Y A) cut r.width r.bits (Nat.sub r.stop cut)))

def batch (g L Y : Nat) : Nat → List Row → Bool
  | _, [] => true
  | a, r :: rs => row g L Y a r && batch g L Y (Nat.add a 1) rs

def Checked (g L Y a b : Nat) : Prop :=
  ∀ x, a ≤ x → x < b → ∃ r, row g L Y x r = true

theorem ofBatch (g L Y a b : Nat) (rs : List Row)
    (h : (Nat.beq (a + rs.length) b && batch g L Y a rs) = true) :
    Checked g L Y a b := by
  rw [Bool.and_eq_true] at h
  obtain ⟨len, h⟩ := h
  rw [Nat.beq_eq] at len
  subst b
  induction rs generalizing a with
  | nil =>
    intro x hx hx'
    simp at hx'
    omega
  | cons r rs ih =>
    intro x hx hx'
    simp only [batch, Bool.and_eq_true] at h
    simp only [List.length_cons] at hx'
    by_cases eq : a = x
    · exact eq ▸ ⟨r,h.1⟩
    · exact ih (a+1) h.2 _ (by omega) (by omega)

theorem join {g L Y a b c : Nat} (left : Checked g L Y a b) (right : Checked g L Y b c) :
    Checked g L Y a c := by
  intro x hx hx'
  by_cases h : x < b
  · exact left x hx h
  · exact right x (Nat.le_of_not_lt h) hx'

end ErdosWoods.Comparison.Four.CRT
