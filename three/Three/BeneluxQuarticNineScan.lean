import Init

/-!
# The odd-cofactor quartic check

For m = n⁴ and a = m mod (2¹⁸n + 1), the hypotheses a = 2C and
m = RC with R odd imply 2(m mod a) = a. We test this single equality
on the four progressions that cover square residues mod 64. Each starts
at the first eligible n ≥ 512 and ends below 2²⁵ + 512, so the four progressions
include the requested range.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private def clear (n : Nat) : Bool :=
  let m := Nat.pow n 4
  let a := Nat.mod m (Nat.succ (Nat.mul 262144 n))
  !Nat.beq (Nat.mul 2 (Nat.mod m a)) a

-- Unroll five levels at a leaf to reduce recursive kernel evaluation.
private def scan (stride base : Nat) : Nat → Bool
  | 0 =>
    clear base &&
    clear (Nat.add base (Nat.mul stride 1)) &&
    clear (Nat.add base (Nat.mul stride 2)) &&
    clear (Nat.add base (Nat.mul stride 3)) &&
    clear (Nat.add base (Nat.mul stride 4)) &&
    clear (Nat.add base (Nat.mul stride 5)) &&
    clear (Nat.add base (Nat.mul stride 6)) &&
    clear (Nat.add base (Nat.mul stride 7)) &&
    clear (Nat.add base (Nat.mul stride 8)) &&
    clear (Nat.add base (Nat.mul stride 9)) &&
    clear (Nat.add base (Nat.mul stride 10)) &&
    clear (Nat.add base (Nat.mul stride 11)) &&
    clear (Nat.add base (Nat.mul stride 12)) &&
    clear (Nat.add base (Nat.mul stride 13)) &&
    clear (Nat.add base (Nat.mul stride 14)) &&
    clear (Nat.add base (Nat.mul stride 15)) &&
    clear (Nat.add base (Nat.mul stride 16)) &&
    clear (Nat.add base (Nat.mul stride 17)) &&
    clear (Nat.add base (Nat.mul stride 18)) &&
    clear (Nat.add base (Nat.mul stride 19)) &&
    clear (Nat.add base (Nat.mul stride 20)) &&
    clear (Nat.add base (Nat.mul stride 21)) &&
    clear (Nat.add base (Nat.mul stride 22)) &&
    clear (Nat.add base (Nat.mul stride 23)) &&
    clear (Nat.add base (Nat.mul stride 24)) &&
    clear (Nat.add base (Nat.mul stride 25)) &&
    clear (Nat.add base (Nat.mul stride 26)) &&
    clear (Nat.add base (Nat.mul stride 27)) &&
    clear (Nat.add base (Nat.mul stride 28)) &&
    clear (Nat.add base (Nat.mul stride 29)) &&
    clear (Nat.add base (Nat.mul stride 30)) &&
    clear (Nat.add base (Nat.mul stride 31))
  | k+1 => scan stride base k &&
    scan stride (Nat.add base (Nat.mul stride (Nat.pow 2 (Nat.add k 5)))) k

private theorem hit {n C R : Nat} (cp : 0 < C) (co : Nat.Coprime 2 R)
    (prod : n^4 = R*C) (rem : n^4 % (2^18*n+1) = 2*C) : clear n = false := by
  have odd : R % 2 = 1 := by
    have nd : ¬ 2 ∣ R := fun d => (by decide : (2:Nat) ≠ 1) (co.eq_one_of_dvd d)
    omega
  have h : n^4 % (2*C) = C := by
    have e := Nat.mod_add_div R 2
    rw [odd] at e
    rw [prod, ← e, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  change (!Nat.beq (2 * (n^4 % (n^4 % (2^18*n+1)))) (n^4 % (2^18*n+1))) = false
  rw [rem, h, Nat.beq_refl]
  rfl

private theorem classes {n Z : Nat} (sq : n % 64 = Z^2 % 64) :
    n % 8 = 1 ∨ n % 32 = 4 ∨ n % 64 = 16 ∨ n % 64 = 0 := by
  have tab : ∀ j : Fin 64, (j.val^2 % 64) % 8 = 1 ∨ (j.val^2 % 64) % 32 = 4 ∨
      j.val^2 % 64 = 16 ∨ j.val^2 % 64 = 0 := by decide +kernel
  rw [Nat.pow_mod Z] at sq
  have h := tab ⟨Z % 64,Nat.mod_lt _ (by decide)⟩
  rw [← Nat.mod_mod_of_dvd n (by decide : 8 ∣ 64),
      ← Nat.mod_mod_of_dvd n (by decide : 32 ∣ 64), sq]
  exact h

private theorem cover {n stride base k i : Nat} (s : scan stride base k = true)
    (ix : n = base + stride*i) (hi : i < 2^(k+5)) : clear n = true := by
  induction k generalizing base i with
  | zero =>
    rw [scan] at s
    simp only [Bool.and_eq_true, and_assoc] at s
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
      h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31⟩ := s
    have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
        i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨
        i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨
        i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 := by omega
    rcases split with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [ix]
    all_goals assumption
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at s
    rw [show k+1+5 = (k+5)+1 by omega, Nat.pow_succ] at hi
    by_cases h : i < 2^(k+5)
    · exact ih s.1 ix h
    · apply ih (base := base + stride*2^(k+5)) (i := i-2^(k+5)) s.2 _ (by omega)
      rw [ix, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]

private theorem join {stride base k : Nat} (a : scan stride base k = true)
    (b : scan stride (base + stride*2^(k+5)) k = true) : scan stride base (k+1) = true := by
  rw [scan, Bool.and_eq_true]
  exact ⟨a,b⟩

private theorem odd0 : scan 8 513 11 = true := by decide +kernel
private theorem odd1 : scan 8 524801 11 = true := by decide +kernel
private theorem odd2 : scan 8 1049089 11 = true := by decide +kernel
private theorem odd3 : scan 8 1573377 11 = true := by decide +kernel
private theorem odd4 : scan 8 2097665 11 = true := by decide +kernel
private theorem odd5 : scan 8 2621953 11 = true := by decide +kernel
private theorem odd6 : scan 8 3146241 11 = true := by decide +kernel
private theorem odd7 : scan 8 3670529 11 = true := by decide +kernel
private theorem odd8 : scan 8 4194817 11 = true := by decide +kernel
private theorem odd9 : scan 8 4719105 11 = true := by decide +kernel
private theorem odd10 : scan 8 5243393 11 = true := by decide +kernel
private theorem odd11 : scan 8 5767681 11 = true := by decide +kernel
private theorem odd12 : scan 8 6291969 11 = true := by decide +kernel
private theorem odd13 : scan 8 6816257 11 = true := by decide +kernel
private theorem odd14 : scan 8 7340545 11 = true := by decide +kernel
private theorem odd15 : scan 8 7864833 11 = true := by decide +kernel
private theorem odd16 : scan 8 8389121 11 = true := by decide +kernel
private theorem odd17 : scan 8 8913409 11 = true := by decide +kernel
private theorem odd18 : scan 8 9437697 11 = true := by decide +kernel
private theorem odd19 : scan 8 9961985 11 = true := by decide +kernel
private theorem odd20 : scan 8 10486273 11 = true := by decide +kernel
private theorem odd21 : scan 8 11010561 11 = true := by decide +kernel
private theorem odd22 : scan 8 11534849 11 = true := by decide +kernel
private theorem odd23 : scan 8 12059137 11 = true := by decide +kernel
private theorem odd24 : scan 8 12583425 11 = true := by decide +kernel
private theorem odd25 : scan 8 13107713 11 = true := by decide +kernel
private theorem odd26 : scan 8 13632001 11 = true := by decide +kernel
private theorem odd27 : scan 8 14156289 11 = true := by decide +kernel
private theorem odd28 : scan 8 14680577 11 = true := by decide +kernel
private theorem odd29 : scan 8 15204865 11 = true := by decide +kernel
private theorem odd30 : scan 8 15729153 11 = true := by decide +kernel
private theorem odd31 : scan 8 16253441 11 = true := by decide +kernel
private theorem odd32 : scan 8 16777729 11 = true := by decide +kernel
private theorem odd33 : scan 8 17302017 11 = true := by decide +kernel
private theorem odd34 : scan 8 17826305 11 = true := by decide +kernel
private theorem odd35 : scan 8 18350593 11 = true := by decide +kernel
private theorem odd36 : scan 8 18874881 11 = true := by decide +kernel
private theorem odd37 : scan 8 19399169 11 = true := by decide +kernel
private theorem odd38 : scan 8 19923457 11 = true := by decide +kernel
private theorem odd39 : scan 8 20447745 11 = true := by decide +kernel
private theorem odd40 : scan 8 20972033 11 = true := by decide +kernel
private theorem odd41 : scan 8 21496321 11 = true := by decide +kernel
private theorem odd42 : scan 8 22020609 11 = true := by decide +kernel
private theorem odd43 : scan 8 22544897 11 = true := by decide +kernel
private theorem odd44 : scan 8 23069185 11 = true := by decide +kernel
private theorem odd45 : scan 8 23593473 11 = true := by decide +kernel
private theorem odd46 : scan 8 24117761 11 = true := by decide +kernel
private theorem odd47 : scan 8 24642049 11 = true := by decide +kernel
private theorem odd48 : scan 8 25166337 11 = true := by decide +kernel
private theorem odd49 : scan 8 25690625 11 = true := by decide +kernel
private theorem odd50 : scan 8 26214913 11 = true := by decide +kernel
private theorem odd51 : scan 8 26739201 11 = true := by decide +kernel
private theorem odd52 : scan 8 27263489 11 = true := by decide +kernel
private theorem odd53 : scan 8 27787777 11 = true := by decide +kernel
private theorem odd54 : scan 8 28312065 11 = true := by decide +kernel
private theorem odd55 : scan 8 28836353 11 = true := by decide +kernel
private theorem odd56 : scan 8 29360641 11 = true := by decide +kernel
private theorem odd57 : scan 8 29884929 11 = true := by decide +kernel
private theorem odd58 : scan 8 30409217 11 = true := by decide +kernel
private theorem odd59 : scan 8 30933505 11 = true := by decide +kernel
private theorem odd60 : scan 8 31457793 11 = true := by decide +kernel
private theorem odd61 : scan 8 31982081 11 = true := by decide +kernel
private theorem odd62 : scan 8 32506369 11 = true := by decide +kernel
private theorem odd63 : scan 8 33030657 11 = true := by decide +kernel

private theorem oddRows : scan 8 513 17 = true :=
  join
    (join
      (join
        (join
          (join (join odd0 odd1) (join odd2 odd3))
          (join (join odd4 odd5) (join odd6 odd7)))
        (join
          (join (join odd8 odd9) (join odd10 odd11))
          (join (join odd12 odd13) (join odd14 odd15))))
      (join
        (join
          (join (join odd16 odd17) (join odd18 odd19))
          (join (join odd20 odd21) (join odd22 odd23)))
        (join
          (join (join odd24 odd25) (join odd26 odd27))
          (join (join odd28 odd29) (join odd30 odd31)))))
    (join
      (join
        (join
          (join (join odd32 odd33) (join odd34 odd35))
          (join (join odd36 odd37) (join odd38 odd39)))
        (join
          (join (join odd40 odd41) (join odd42 odd43))
          (join (join odd44 odd45) (join odd46 odd47))))
      (join
        (join
          (join (join odd48 odd49) (join odd50 odd51))
          (join (join odd52 odd53) (join odd54 odd55)))
        (join
          (join (join odd56 odd57) (join odd58 odd59))
          (join (join odd60 odd61) (join odd62 odd63)))))

private theorem four0 : scan 32 516 11 = true := by decide +kernel
private theorem four1 : scan 32 2097668 11 = true := by decide +kernel
private theorem four2 : scan 32 4194820 11 = true := by decide +kernel
private theorem four3 : scan 32 6291972 11 = true := by decide +kernel
private theorem four4 : scan 32 8389124 11 = true := by decide +kernel
private theorem four5 : scan 32 10486276 11 = true := by decide +kernel
private theorem four6 : scan 32 12583428 11 = true := by decide +kernel
private theorem four7 : scan 32 14680580 11 = true := by decide +kernel
private theorem four8 : scan 32 16777732 11 = true := by decide +kernel
private theorem four9 : scan 32 18874884 11 = true := by decide +kernel
private theorem four10 : scan 32 20972036 11 = true := by decide +kernel
private theorem four11 : scan 32 23069188 11 = true := by decide +kernel
private theorem four12 : scan 32 25166340 11 = true := by decide +kernel
private theorem four13 : scan 32 27263492 11 = true := by decide +kernel
private theorem four14 : scan 32 29360644 11 = true := by decide +kernel
private theorem four15 : scan 32 31457796 11 = true := by decide +kernel

private theorem fourRows : scan 32 516 15 = true :=
  join
    (join
      (join (join four0 four1) (join four2 four3))
      (join (join four4 four5) (join four6 four7)))
    (join
      (join (join four8 four9) (join four10 four11))
      (join (join four12 four13) (join four14 four15)))

private theorem sixteen0 : scan 64 528 11 = true := by decide +kernel
private theorem sixteen1 : scan 64 4194832 11 = true := by decide +kernel
private theorem sixteen2 : scan 64 8389136 11 = true := by decide +kernel
private theorem sixteen3 : scan 64 12583440 11 = true := by decide +kernel
private theorem sixteen4 : scan 64 16777744 11 = true := by decide +kernel
private theorem sixteen5 : scan 64 20972048 11 = true := by decide +kernel
private theorem sixteen6 : scan 64 25166352 11 = true := by decide +kernel
private theorem sixteen7 : scan 64 29360656 11 = true := by decide +kernel

private theorem sixteenRows : scan 64 528 14 = true :=
  join
    (join (join sixteen0 sixteen1) (join sixteen2 sixteen3))
    (join (join sixteen4 sixteen5) (join sixteen6 sixteen7))

private theorem zero0 : scan 64 512 11 = true := by decide +kernel
private theorem zero1 : scan 64 4194816 11 = true := by decide +kernel
private theorem zero2 : scan 64 8389120 11 = true := by decide +kernel
private theorem zero3 : scan 64 12583424 11 = true := by decide +kernel
private theorem zero4 : scan 64 16777728 11 = true := by decide +kernel
private theorem zero5 : scan 64 20972032 11 = true := by decide +kernel
private theorem zero6 : scan 64 25166336 11 = true := by decide +kernel
private theorem zero7 : scan 64 29360640 11 = true := by decide +kernel

private theorem zeroRows : scan 64 512 14 = true :=
  join
    (join (join zero0 zero1) (join zero2 zero3))
    (join (join zero4 zero5) (join zero6 zero7))

theorem quartic_nine_scan {n C R Z : Nat} (lo : 512 ≤ n) (hi : n < 2^25)
    (cp : 0 < C) (co : Nat.Coprime 2 R) (prod : n^4 = R*C)
    (rem : n^4 % (2^18*n+1) = 2*C) (sq : n % 64 = Z^2 % 64) : False := by
  have ok : clear n = true := by
    rcases classes sq with h|h|h|h
    · exact cover (i := n/8-64) oddRows (by omega) (by omega)
    · exact cover (i := n/32-16) fourRows (by omega) (by omega)
    · exact cover (i := n/64-8) sixteenRows (by omega) (by omega)
    · exact cover (i := n/64-8) zeroRows (by omega) (by omega)
  rw [hit cp co prod rem] at ok
  contradiction

#print axioms quartic_nine_scan
end ErdosWoods.Three.Benelux.Dividing.Tenth
