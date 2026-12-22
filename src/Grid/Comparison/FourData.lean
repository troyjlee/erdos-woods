module

public import Grid.Comparison.Four

/-!
# The 255 four-term starts with explicit prime witnesses

Generated from `GridBound/Four/witnesses.tsv` by `GridBound/Four/generate_lean.py`.
The proofs certify the listed starts, at exponent 27/26, including their number and distinctness.
They do not assert that the enumeration producing the list was exhaustive.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

set_option exponentiation.threshold 1001
set_option maxRecDepth 8192

private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p3 : Nat.Prime 3 :=
  prime_of_certificate 3 2 2 [2] ⟨p2, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5 : Nat.Prime 5 :=
  prime_of_certificate 5 2 3 [2, 2] ⟨p2, p2, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p7 : Nat.Prime 7 :=
  prime_of_certificate 7 3 3 [2, 3] ⟨p2, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p11 : Nat.Prime 11 :=
  prime_of_certificate 11 2 4 [2, 5] ⟨p2, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p13 : Nat.Prime 13 :=
  prime_of_certificate 13 2 4 [2, 2, 3] ⟨p2, p2, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p17 : Nat.Prime 17 :=
  prime_of_certificate 17 3 5 [2, 2, 2, 2] ⟨p2, p2, p2, p2, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p19 : Nat.Prime 19 :=
  prime_of_certificate 19 2 5 [2, 3, 3] ⟨p2, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p23 : Nat.Prime 23 :=
  prime_of_certificate 23 5 5 [2, 11] ⟨p2, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p29 : Nat.Prime 29 :=
  prime_of_certificate 29 2 5 [2, 2, 7] ⟨p2, p2, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p31 : Nat.Prime 31 :=
  prime_of_certificate 31 3 5 [2, 3, 5] ⟨p2, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p37 : Nat.Prime 37 :=
  prime_of_certificate 37 2 6 [2, 2, 3, 3] ⟨p2, p2, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p41 : Nat.Prime 41 :=
  prime_of_certificate 41 6 6 [2, 2, 2, 5] ⟨p2, p2, p2, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p43 : Nat.Prime 43 :=
  prime_of_certificate 43 3 6 [2, 3, 7] ⟨p2, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p47 : Nat.Prime 47 :=
  prime_of_certificate 47 5 6 [2, 23] ⟨p2, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p53 : Nat.Prime 53 :=
  prime_of_certificate 53 2 6 [2, 2, 13] ⟨p2, p2, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p59 : Nat.Prime 59 :=
  prime_of_certificate 59 2 6 [2, 29] ⟨p2, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p61 : Nat.Prime 61 :=
  prime_of_certificate 61 2 6 [2, 2, 3, 5] ⟨p2, p2, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p67 : Nat.Prime 67 :=
  prime_of_certificate 67 2 7 [2, 3, 11] ⟨p2, p3, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p71 : Nat.Prime 71 :=
  prime_of_certificate 71 7 7 [2, 5, 7] ⟨p2, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p73 : Nat.Prime 73 :=
  prime_of_certificate 73 5 7 [2, 2, 2, 3, 3] ⟨p2, p2, p2, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p79 : Nat.Prime 79 :=
  prime_of_certificate 79 3 7 [2, 3, 13] ⟨p2, p3, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p83 : Nat.Prime 83 :=
  prime_of_certificate 83 2 7 [2, 41] ⟨p2, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p89 : Nat.Prime 89 :=
  prime_of_certificate 89 3 7 [2, 2, 2, 11] ⟨p2, p2, p2, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p97 : Nat.Prime 97 :=
  prime_of_certificate 97 5 7 [2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  prime_of_certificate 101 2 7 [2, 2, 5, 5] ⟨p2, p2, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  prime_of_certificate 103 5 7 [2, 3, 17] ⟨p2, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  prime_of_certificate 107 2 7 [2, 53] ⟨p2, p53, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  prime_of_certificate 109 6 7 [2, 2, 3, 3, 3] ⟨p2, p2, p3, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  prime_of_certificate 113 3 7 [2, 2, 2, 2, 7] ⟨p2, p2, p2, p2, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  prime_of_certificate 127 3 7 [2, 3, 3, 7] ⟨p2, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  prime_of_certificate 137 3 8 [2, 2, 2, 17] ⟨p2, p2, p2, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  prime_of_certificate 139 2 8 [2, 3, 23] ⟨p2, p3, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  prime_of_certificate 149 2 8 [2, 2, 37] ⟨p2, p2, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  prime_of_certificate 151 6 8 [2, 3, 5, 5] ⟨p2, p3, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  prime_of_certificate 157 5 8 [2, 2, 3, 13] ⟨p2, p2, p3, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  prime_of_certificate 167 5 8 [2, 83] ⟨p2, p83, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  prime_of_certificate 173 2 8 [2, 2, 43] ⟨p2, p2, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  prime_of_certificate 179 2 8 [2, 89] ⟨p2, p89, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  prime_of_certificate 181 2 8 [2, 2, 3, 3, 5] ⟨p2, p2, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  prime_of_certificate 191 19 8 [2, 5, 19] ⟨p2, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  prime_of_certificate 193 5 8 [2, 2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p2, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  prime_of_certificate 197 2 8 [2, 2, 7, 7] ⟨p2, p2, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  prime_of_certificate 199 3 8 [2, 3, 3, 11] ⟨p2, p3, p3, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  prime_of_certificate 211 2 8 [2, 3, 5, 7] ⟨p2, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  prime_of_certificate 223 3 8 [2, 3, 37] ⟨p2, p3, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  prime_of_certificate 227 2 8 [2, 113] ⟨p2, p113, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  prime_of_certificate 229 6 8 [2, 2, 3, 19] ⟨p2, p2, p3, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  prime_of_certificate 241 7 8 [2, 2, 2, 2, 3, 5] ⟨p2, p2, p2, p2, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  prime_of_certificate 251 6 8 [2, 5, 5, 5] ⟨p2, p5, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  prime_of_certificate 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] ⟨p2, p2, p2, p2, p2, p2, p2, p2, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  prime_of_certificate 131 2 8 [2, 5, 13] ⟨p2, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  prime_of_certificate 263 5 9 [2, 131] ⟨p2, p131, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  prime_of_certificate 269 2 9 [2, 2, 67] ⟨p2, p2, p67, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  prime_of_certificate 271 6 9 [2, 3, 3, 3, 5] ⟨p2, p3, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  prime_of_certificate 283 3 9 [2, 3, 47] ⟨p2, p3, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  prime_of_certificate 293 2 9 [2, 2, 73] ⟨p2, p2, p73, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  prime_of_certificate 311 17 9 [2, 5, 31] ⟨p2, p5, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  prime_of_certificate 313 10 9 [2, 2, 2, 3, 13] ⟨p2, p2, p2, p3, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  prime_of_certificate 317 2 9 [2, 2, 79] ⟨p2, p2, p79, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  prime_of_certificate 349 2 9 [2, 2, 3, 29] ⟨p2, p2, p3, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  prime_of_certificate 373 2 9 [2, 2, 3, 31] ⟨p2, p2, p3, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  prime_of_certificate 383 5 9 [2, 191] ⟨p2, p191, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  prime_of_certificate 389 2 9 [2, 2, 97] ⟨p2, p2, p97, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  prime_of_certificate 401 3 9 [2, 2, 2, 2, 5, 5] ⟨p2, p2, p2, p2, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  prime_of_certificate 409 21 9 [2, 2, 2, 3, 17] ⟨p2, p2, p2, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  prime_of_certificate 419 2 9 [2, 11, 19] ⟨p2, p11, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  prime_of_certificate 421 2 9 [2, 2, 3, 5, 7] ⟨p2, p2, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  prime_of_certificate 433 5 9 [2, 2, 2, 2, 3, 3, 3] ⟨p2, p2, p2, p2, p3, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  prime_of_certificate 449 3 9 [2, 2, 2, 2, 2, 2, 7] ⟨p2, p2, p2, p2, p2, p2, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  prime_of_certificate 457 13 9 [2, 2, 2, 3, 19] ⟨p2, p2, p2, p3, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  prime_of_certificate 461 2 9 [2, 2, 5, 23] ⟨p2, p2, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  prime_of_certificate 487 3 9 [2, 3, 3, 3, 3, 3] ⟨p2, p3, p3, p3, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  prime_of_certificate 491 2 9 [2, 5, 7, 7] ⟨p2, p5, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  prime_of_certificate 503 5 9 [2, 251] ⟨p2, p251, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  prime_of_certificate 509 2 9 [2, 2, 127] ⟨p2, p2, p127, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  prime_of_certificate 521 3 10 [2, 2, 2, 5, 13] ⟨p2, p2, p2, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  prime_of_certificate 547 2 10 [2, 3, 7, 13] ⟨p2, p3, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  prime_of_certificate 557 2 10 [2, 2, 139] ⟨p2, p2, p139, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  prime_of_certificate 281 3 9 [2, 2, 2, 5, 7] ⟨p2, p2, p2, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  prime_of_certificate 563 2 10 [2, 281] ⟨p2, p281, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  prime_of_certificate 571 3 10 [2, 3, 5, 19] ⟨p2, p3, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  prime_of_certificate 577 5 10 [2, 2, 2, 2, 2, 2, 3, 3] ⟨p2, p2, p2, p2, p2, p2, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  prime_of_certificate 617 3 10 [2, 2, 2, 7, 11] ⟨p2, p2, p2, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  prime_of_certificate 641 3 10 [2, 2, 2, 2, 2, 2, 2, 5] ⟨p2, p2, p2, p2, p2, p2, p2, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  prime_of_certificate 643 11 10 [2, 3, 107] ⟨p2, p3, p107, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  prime_of_certificate 659 2 10 [2, 7, 47] ⟨p2, p7, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  prime_of_certificate 673 5 10 [2, 2, 2, 2, 2, 3, 7] ⟨p2, p2, p2, p2, p2, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  prime_of_certificate 683 5 10 [2, 11, 31] ⟨p2, p11, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  prime_of_certificate 739 3 10 [2, 3, 3, 41] ⟨p2, p3, p3, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  prime_of_certificate 751 3 10 [2, 3, 5, 5, 5] ⟨p2, p3, p5, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  prime_of_certificate 761 6 10 [2, 2, 2, 5, 19] ⟨p2, p2, p2, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  prime_of_certificate 787 2 10 [2, 3, 131] ⟨p2, p3, p131, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  prime_of_certificate 823 3 10 [2, 3, 137] ⟨p2, p3, p137, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  prime_of_certificate 829 2 10 [2, 2, 3, 3, 23] ⟨p2, p2, p3, p3, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  prime_of_certificate 859 2 10 [2, 3, 11, 13] ⟨p2, p3, p11, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  prime_of_certificate 877 2 10 [2, 2, 3, 73] ⟨p2, p2, p3, p73, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  prime_of_certificate 907 2 10 [2, 3, 151] ⟨p2, p3, p151, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  prime_of_certificate 911 17 10 [2, 5, 7, 13] ⟨p2, p5, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  prime_of_certificate 941 2 10 [2, 2, 5, 47] ⟨p2, p2, p5, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  prime_of_certificate 947 2 10 [2, 11, 43] ⟨p2, p11, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  prime_of_certificate 983 5 10 [2, 491] ⟨p2, p491, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  prime_of_certificate 997 7 10 [2, 2, 3, 83] ⟨p2, p2, p3, p83, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  prime_of_certificate 1009 11 10 [2, 2, 2, 2, 3, 3, 7] ⟨p2, p2, p2, p2, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  prime_of_certificate 1021 10 10 [2, 2, 3, 5, 17] ⟨p2, p2, p3, p5, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  prime_of_certificate 1049 3 11 [2, 2, 2, 131] ⟨p2, p2, p2, p131, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  prime_of_certificate 1051 7 11 [2, 3, 5, 5, 7] ⟨p2, p3, p5, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  prime_of_certificate 1061 2 11 [2, 2, 5, 53] ⟨p2, p2, p5, p53, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  prime_of_certificate 1087 3 11 [2, 3, 181] ⟨p2, p3, p181, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  prime_of_certificate 1093 5 11 [2, 2, 3, 7, 13] ⟨p2, p2, p3, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  prime_of_certificate 1097 3 11 [2, 2, 2, 137] ⟨p2, p2, p2, p137, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  prime_of_certificate 1129 11 11 [2, 2, 2, 3, 47] ⟨p2, p2, p2, p3, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  prime_of_certificate 1151 17 11 [2, 5, 5, 23] ⟨p2, p5, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  prime_of_certificate 1171 2 11 [2, 3, 3, 5, 13] ⟨p2, p3, p3, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  prime_of_certificate 1181 7 11 [2, 2, 5, 59] ⟨p2, p2, p5, p59, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  prime_of_certificate 1213 2 11 [2, 2, 3, 101] ⟨p2, p2, p3, p101, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  prime_of_certificate 1223 5 11 [2, 13, 47] ⟨p2, p13, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  prime_of_certificate 307 5 9 [2, 3, 3, 17] ⟨p2, p3, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  prime_of_certificate 1229 2 11 [2, 2, 307] ⟨p2, p2, p307, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  prime_of_certificate 1231 3 11 [2, 3, 5, 41] ⟨p2, p3, p5, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  prime_of_certificate 1237 2 11 [2, 2, 3, 103] ⟨p2, p2, p3, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  prime_of_certificate 1279 3 11 [2, 3, 3, 71] ⟨p2, p3, p3, p71, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  prime_of_certificate 1297 10 11 [2, 2, 2, 2, 3, 3, 3, 3] ⟨p2, p2, p2, p2, p3, p3, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  prime_of_certificate 1321 13 11 [2, 2, 2, 3, 5, 11] ⟨p2, p2, p2, p3, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  prime_of_certificate 1367 5 11 [2, 683] ⟨p2, p683, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  prime_of_certificate 1373 2 11 [2, 2, 7, 7, 7] ⟨p2, p2, p7, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  prime_of_certificate 1381 2 11 [2, 2, 3, 5, 23] ⟨p2, p2, p3, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  prime_of_certificate 233 3 8 [2, 2, 2, 29] ⟨p2, p2, p2, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  prime_of_certificate 1399 13 11 [2, 3, 233] ⟨p2, p3, p233, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  prime_of_certificate 1429 6 11 [2, 2, 3, 7, 17] ⟨p2, p2, p3, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  prime_of_certificate 1459 3 11 [2, 3, 3, 3, 3, 3, 3] ⟨p2, p3, p3, p3, p3, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  prime_of_certificate 1511 11 11 [2, 5, 151] ⟨p2, p5, p151, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  prime_of_certificate 1543 5 11 [2, 3, 257] ⟨p2, p3, p257, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  prime_of_certificate 1549 2 11 [2, 2, 3, 3, 43] ⟨p2, p2, p3, p3, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  prime_of_certificate 1567 3 11 [2, 3, 3, 3, 29] ⟨p2, p3, p3, p3, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  prime_of_certificate 1583 5 11 [2, 7, 113] ⟨p2, p7, p113, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  prime_of_certificate 1597 11 11 [2, 2, 3, 7, 19] ⟨p2, p2, p3, p7, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  prime_of_certificate 1613 3 11 [2, 2, 13, 31] ⟨p2, p2, p13, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  prime_of_certificate 1667 2 11 [2, 7, 7, 17] ⟨p2, p7, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  prime_of_certificate 1669 2 11 [2, 2, 3, 139] ⟨p2, p2, p3, p139, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  prime_of_certificate 1733 2 11 [2, 2, 433] ⟨p2, p2, p433, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  prime_of_certificate 1741 2 11 [2, 2, 3, 5, 29] ⟨p2, p2, p3, p5, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  prime_of_certificate 1783 10 11 [2, 3, 3, 3, 3, 11] ⟨p2, p3, p3, p3, p3, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  prime_of_certificate 1877 2 11 [2, 2, 7, 67] ⟨p2, p2, p7, p67, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  prime_of_certificate 953 3 10 [2, 2, 2, 7, 17] ⟨p2, p2, p2, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  prime_of_certificate 1907 2 11 [2, 953] ⟨p2, p953, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  prime_of_certificate 2011 3 11 [2, 3, 5, 67] ⟨p2, p3, p5, p67, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  prime_of_certificate 2131 2 12 [2, 3, 5, 71] ⟨p2, p3, p5, p71, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  prime_of_certificate 2267 2 12 [2, 11, 103] ⟨p2, p11, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  prime_of_certificate 2293 2 12 [2, 2, 3, 191] ⟨p2, p2, p3, p191, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  prime_of_certificate 2309 2 12 [2, 2, 577] ⟨p2, p2, p577, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  prime_of_certificate 2389 2 12 [2, 2, 3, 199] ⟨p2, p2, p3, p199, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  prime_of_certificate 2423 5 12 [2, 7, 173] ⟨p2, p7, p173, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  prime_of_certificate 2521 17 12 [2, 2, 2, 3, 3, 5, 7] ⟨p2, p2, p2, p3, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  prime_of_certificate 2593 7 12 [2, 2, 2, 2, 2, 3, 3, 3, 3] ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  prime_of_certificate 163 2 8 [2, 3, 3, 3, 3] ⟨p2, p3, p3, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  prime_of_certificate 2609 3 12 [2, 2, 2, 2, 163] ⟨p2, p2, p2, p2, p163, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  prime_of_certificate 2657 3 12 [2, 2, 2, 2, 2, 83] ⟨p2, p2, p2, p2, p2, p83, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  prime_of_certificate 443 2 9 [2, 13, 17] ⟨p2, p13, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  prime_of_certificate 2659 2 12 [2, 3, 443] ⟨p2, p3, p443, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  prime_of_certificate 2687 5 12 [2, 17, 79] ⟨p2, p17, p79, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  prime_of_certificate 2731 3 12 [2, 3, 5, 7, 13] ⟨p2, p3, p5, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  prime_of_certificate 2789 2 12 [2, 2, 17, 41] ⟨p2, p2, p17, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  prime_of_certificate 2791 6 12 [2, 3, 3, 5, 31] ⟨p2, p3, p3, p5, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  prime_of_certificate 727 5 10 [2, 3, 11, 11] ⟨p2, p3, p11, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  prime_of_certificate 2909 2 12 [2, 2, 727] ⟨p2, p2, p727, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  prime_of_certificate 2957 2 12 [2, 2, 739] ⟨p2, p2, p739, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  prime_of_certificate 1499 2 11 [2, 7, 107] ⟨p2, p7, p107, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  prime_of_certificate 2999 17 12 [2, 1499] ⟨p2, p1499, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  prime_of_certificate 3217 5 12 [2, 2, 2, 2, 3, 67] ⟨p2, p2, p2, p2, p3, p67, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  prime_of_certificate 3469 2 12 [2, 2, 3, 17, 17] ⟨p2, p2, p3, p17, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  prime_of_certificate 3499 2 12 [2, 3, 11, 53] ⟨p2, p3, p11, p53, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  prime_of_certificate 3529 17 12 [2, 2, 2, 3, 3, 7, 7] ⟨p2, p2, p2, p3, p3, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  prime_of_certificate 601 7 10 [2, 2, 2, 3, 5, 5] ⟨p2, p2, p2, p3, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  prime_of_certificate 3607 5 12 [2, 3, 601] ⟨p2, p3, p601, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  prime_of_certificate 4327 3 13 [2, 3, 7, 103] ⟨p2, p3, p7, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  prime_of_certificate 4409 3 13 [2, 2, 2, 19, 29] ⟨p2, p2, p2, p19, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  prime_of_certificate 4481 3 13 [2, 2, 2, 2, 2, 2, 2, 5, 7] ⟨p2, p2, p2, p2, p2, p2, p2, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  prime_of_certificate 2273 3 12 [2, 2, 2, 2, 2, 71] ⟨p2, p2, p2, p2, p2, p71, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  prime_of_certificate 4547 2 13 [2, 2273] ⟨p2, p2273, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 :=
  prime_of_certificate 4657 15 13 [2, 2, 2, 2, 3, 97] ⟨p2, p2, p2, p2, p3, p97, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  prime_of_certificate 4729 17 13 [2, 2, 2, 3, 197] ⟨p2, p2, p2, p3, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  prime_of_certificate 2399 11 12 [2, 11, 109] ⟨p2, p11, p109, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  prime_of_certificate 4799 7 13 [2, 2399] ⟨p2, p2399, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4903 : Nat.Prime 4903 :=
  prime_of_certificate 4903 3 13 [2, 3, 19, 43] ⟨p2, p3, p19, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5009 : Nat.Prime 5009 :=
  prime_of_certificate 5009 3 13 [2, 2, 2, 2, 313] ⟨p2, p2, p2, p2, p313, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  prime_of_certificate 5023 3 13 [2, 3, 3, 3, 3, 31] ⟨p2, p3, p3, p3, p3, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 :=
  prime_of_certificate 5171 2 13 [2, 5, 11, 47] ⟨p2, p5, p11, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  prime_of_certificate 5279 7 13 [2, 7, 13, 29] ⟨p2, p7, p13, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  prime_of_certificate 5437 5 13 [2, 2, 3, 3, 151] ⟨p2, p2, p3, p3, p151, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  prime_of_certificate 5531 10 13 [2, 5, 7, 79] ⟨p2, p5, p7, p79, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  prime_of_certificate 463 3 9 [2, 3, 7, 11] ⟨p2, p3, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  prime_of_certificate 5557 2 13 [2, 2, 3, 463] ⟨p2, p2, p3, p463, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  prime_of_certificate 5581 6 13 [2, 2, 3, 3, 5, 31] ⟨p2, p2, p3, p3, p5, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  prime_of_certificate 5647 3 13 [2, 3, 941] ⟨p2, p3, p941, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  prime_of_certificate 5669 3 13 [2, 2, 13, 109] ⟨p2, p2, p13, p109, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5683 : Nat.Prime 5683 :=
  prime_of_certificate 5683 2 13 [2, 3, 947] ⟨p2, p3, p947, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  prime_of_certificate 2969 3 12 [2, 2, 2, 7, 53] ⟨p2, p2, p2, p7, p53, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  prime_of_certificate 5939 2 13 [2, 2969] ⟨p2, p2969, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  prime_of_certificate 5953 7 13 [2, 2, 2, 2, 2, 2, 3, 31] ⟨p2, p2, p2, p2, p2, p2, p3, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  prime_of_certificate 6367 3 13 [2, 3, 1061] ⟨p2, p3, p1061, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  prime_of_certificate 367 6 9 [2, 3, 61] ⟨p2, p3, p61, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  prime_of_certificate 6607 3 13 [2, 3, 3, 367] ⟨p2, p3, p3, p367, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p6841 : Nat.Prime 6841 :=
  prime_of_certificate 6841 22 13 [2, 2, 2, 3, 3, 5, 19] ⟨p2, p2, p2, p3, p3, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p7867 : Nat.Prime 7867 :=
  prime_of_certificate 7867 3 13 [2, 3, 3, 19, 23] ⟨p2, p3, p3, p19, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  prime_of_certificate 8093 2 13 [2, 2, 7, 17, 17] ⟨p2, p2, p7, p17, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  prime_of_certificate 811 3 10 [2, 3, 3, 3, 3, 5] ⟨p2, p3, p3, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 :=
  prime_of_certificate 8111 11 13 [2, 5, 811] ⟨p2, p5, p811, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p8123 : Nat.Prime 8123 :=
  prime_of_certificate 8123 2 13 [2, 31, 131] ⟨p2, p31, p131, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  prime_of_certificate 8191 17 13 [2, 3, 3, 5, 7, 13] ⟨p2, p3, p3, p5, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  prime_of_certificate 8243 2 14 [2, 13, 317] ⟨p2, p13, p317, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p9241 : Nat.Prime 9241 :=
  prime_of_certificate 9241 13 14 [2, 2, 2, 3, 5, 7, 11] ⟨p2, p2, p2, p3, p5, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p9473 : Nat.Prime 9473 :=
  prime_of_certificate 9473 3 14 [2, 2, 2, 2, 2, 2, 2, 2, 37] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p10487 : Nat.Prime 10487 :=
  prime_of_certificate 10487 5 14 [2, 7, 7, 107] ⟨p2, p7, p7, p107, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p10847 : Nat.Prime 10847 :=
  prime_of_certificate 10847 5 14 [2, 11, 17, 29] ⟨p2, p11, p17, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  prime_of_certificate 11369 3 14 [2, 2, 2, 7, 7, 29] ⟨p2, p2, p2, p7, p7, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  prime_of_certificate 359 7 9 [2, 179] ⟨p2, p179, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 :=
  prime_of_certificate 11489 3 14 [2, 2, 2, 2, 2, 359] ⟨p2, p2, p2, p2, p2, p359, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12097 : Nat.Prime 12097 :=
  prime_of_certificate 12097 5 14 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7] ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  prime_of_certificate 12101 3 14 [2, 2, 5, 5, 11, 11] ⟨p2, p2, p5, p5, p11, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  prime_of_certificate 12289 11 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12511 : Nat.Prime 12511 :=
  prime_of_certificate 12511 3 14 [2, 3, 3, 5, 139] ⟨p2, p3, p3, p5, p139, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12611 : Nat.Prime 12611 :=
  prime_of_certificate 12611 2 14 [2, 5, 13, 97] ⟨p2, p5, p13, p97, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p13613 : Nat.Prime 13613 :=
  prime_of_certificate 13613 2 14 [2, 2, 41, 83] ⟨p2, p2, p41, p83, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p13841 : Nat.Prime 13841 :=
  prime_of_certificate 13841 6 14 [2, 2, 2, 2, 5, 173] ⟨p2, p2, p2, p2, p5, p173, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p14741 : Nat.Prime 14741 :=
  prime_of_certificate 14741 2 14 [2, 2, 5, 11, 67] ⟨p2, p2, p5, p11, p67, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p15319 : Nat.Prime 15319 :=
  prime_of_certificate 15319 3 14 [2, 3, 3, 23, 37] ⟨p2, p3, p3, p23, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p15401 : Nat.Prime 15401 :=
  prime_of_certificate 15401 6 14 [2, 2, 2, 5, 5, 7, 11] ⟨p2, p2, p2, p5, p5, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p16103 : Nat.Prime 16103 :=
  prime_of_certificate 16103 5 14 [2, 83, 97] ⟨p2, p83, p97, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  prime_of_certificate 1103 5 11 [2, 19, 29] ⟨p2, p19, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  prime_of_certificate 2207 5 12 [2, 1103] ⟨p2, p1103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p17657 : Nat.Prime 17657 :=
  prime_of_certificate 17657 3 15 [2, 2, 2, 2207] ⟨p2, p2, p2, p2207, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p19333 : Nat.Prime 19333 :=
  prime_of_certificate 19333 2 15 [2, 2, 3, 3, 3, 179] ⟨p2, p2, p3, p3, p3, p179, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  prime_of_certificate 709 2 10 [2, 2, 3, 59] ⟨p2, p2, p3, p59, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p19853 : Nat.Prime 19853 :=
  prime_of_certificate 19853 2 15 [2, 2, 7, 709] ⟨p2, p2, p7, p709, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p21713 : Nat.Prime 21713 :=
  prime_of_certificate 21713 3 15 [2, 2, 2, 2, 23, 59] ⟨p2, p2, p2, p2, p23, p59, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p22073 : Nat.Prime 22073 :=
  prime_of_certificate 22073 3 15 [2, 2, 2, 31, 89] ⟨p2, p2, p2, p31, p89, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p25261 : Nat.Prime 25261 :=
  prime_of_certificate 25261 7 15 [2, 2, 3, 5, 421] ⟨p2, p2, p3, p5, p421, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  prime_of_certificate 3163 3 12 [2, 3, 17, 31] ⟨p2, p3, p17, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 :=
  prime_of_certificate 12653 2 14 [2, 2, 3163] ⟨p2, p2, p3163, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p25307 : Nat.Prime 25307 :=
  prime_of_certificate 25307 2 15 [2, 12653] ⟨p2, p12653, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p25537 : Nat.Prime 25537 :=
  prime_of_certificate 25537 10 15 [2, 2, 2, 2, 2, 2, 3, 7, 19] ⟨p2, p2, p2, p2, p2, p2, p3, p7, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p26863 : Nat.Prime 26863 :=
  prime_of_certificate 26863 5 15 [2, 3, 11, 11, 37] ⟨p2, p3, p11, p11, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p30139 : Nat.Prime 30139 :=
  prime_of_certificate 30139 2 15 [2, 3, 5023] ⟨p2, p3, p5023, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  prime_of_certificate 5051 2 13 [2, 5, 5, 101] ⟨p2, p5, p5, p101, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p30307 : Nat.Prime 30307 :=
  prime_of_certificate 30307 2 15 [2, 3, 5051] ⟨p2, p3, p5051, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p31039 : Nat.Prime 31039 :=
  prime_of_certificate 31039 7 15 [2, 3, 7, 739] ⟨p2, p3, p7, p739, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  prime_of_certificate 593 3 10 [2, 2, 2, 2, 37] ⟨p2, p2, p2, p2, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  prime_of_certificate 3559 3 12 [2, 3, 593] ⟨p2, p3, p593, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p35591 : Nat.Prime 35591 :=
  prime_of_certificate 35591 17 16 [2, 5, 3559] ⟨p2, p5, p3559, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p37747 : Nat.Prime 37747 :=
  prime_of_certificate 37747 3 16 [2, 3, 3, 3, 3, 233] ⟨p2, p3, p3, p3, p3, p233, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p41233 : Nat.Prime 41233 :=
  prime_of_certificate 41233 5 16 [2, 2, 2, 2, 3, 859] ⟨p2, p2, p2, p2, p3, p859, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  prime_of_certificate 631 3 10 [2, 3, 3, 5, 7] ⟨p2, p3, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p45433 : Nat.Prime 45433 :=
  prime_of_certificate 45433 7 16 [2, 2, 2, 3, 3, 631] ⟨p2, p2, p2, p3, p3, p631, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  prime_of_certificate 5839 6 13 [2, 3, 7, 139] ⟨p2, p3, p7, p139, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p58391 : Nat.Prime 58391 :=
  prime_of_certificate 58391 11 16 [2, 5, 5839] ⟨p2, p5, p5839, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p59921 : Nat.Prime 59921 :=
  prime_of_certificate 59921 3 16 [2, 2, 2, 2, 5, 7, 107] ⟨p2, p2, p2, p2, p5, p7, p107, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p16339 : Nat.Prime 16339 :=
  prime_of_certificate 16339 2 14 [2, 3, 7, 389] ⟨p2, p3, p7, p389, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p65357 : Nat.Prime 65357 :=
  prime_of_certificate 65357 2 16 [2, 2, 16339] ⟨p2, p2, p16339, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  prime_of_certificate 1571 2 11 [2, 5, 157] ⟨p2, p5, p157, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p65983 : Nat.Prime 65983 :=
  prime_of_certificate 65983 3 17 [2, 3, 7, 1571] ⟨p2, p3, p7, p1571, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p67651 : Nat.Prime 67651 :=
  prime_of_certificate 67651 11 17 [2, 3, 5, 5, 11, 41] ⟨p2, p3, p5, p5, p11, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p11743 : Nat.Prime 11743 :=
  prime_of_certificate 11743 3 14 [2, 3, 19, 103] ⟨p2, p3, p19, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p70459 : Nat.Prime 70459 :=
  prime_of_certificate 70459 3 17 [2, 3, 11743] ⟨p2, p3, p11743, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  prime_of_certificate 599 7 10 [2, 13, 23] ⟨p2, p13, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p73079 : Nat.Prime 73079 :=
  prime_of_certificate 73079 13 17 [2, 61, 599] ⟨p2, p61, p599, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  prime_of_certificate 2861 2 12 [2, 2, 5, 11, 13] ⟨p2, p2, p5, p11, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p85831 : Nat.Prime 85831 :=
  prime_of_certificate 85831 3 17 [2, 3, 5, 2861] ⟨p2, p3, p5, p2861, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p87211 : Nat.Prime 87211 :=
  prime_of_certificate 87211 13 17 [2, 3, 3, 3, 5, 17, 19] ⟨p2, p3, p3, p3, p5, p17, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  prime_of_certificate 379 2 9 [2, 3, 3, 3, 7] ⟨p2, p3, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p90203 : Nat.Prime 90203 :=
  prime_of_certificate 90203 2 17 [2, 7, 17, 379] ⟨p2, p7, p17, p379, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  prime_of_certificate 3823 3 12 [2, 3, 7, 7, 13] ⟨p2, p3, p7, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p91753 : Nat.Prime 91753 :=
  prime_of_certificate 91753 10 17 [2, 2, 2, 3, 3823] ⟨p2, p2, p2, p3, p3823, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  prime_of_certificate 2281 7 12 [2, 2, 2, 3, 5, 19] ⟨p2, p2, p2, p3, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p95803 : Nat.Prime 95803 :=
  prime_of_certificate 95803 3 17 [2, 3, 7, 2281] ⟨p2, p3, p7, p2281, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p96137 : Nat.Prime 96137 :=
  prime_of_certificate 96137 3 17 [2, 2, 2, 61, 197] ⟨p2, p2, p2, p61, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p16481 : Nat.Prime 16481 :=
  prime_of_certificate 16481 6 15 [2, 2, 2, 2, 2, 5, 103] ⟨p2, p2, p2, p2, p2, p5, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p98887 : Nat.Prime 98887 :=
  prime_of_certificate 98887 3 17 [2, 3, 16481] ⟨p2, p3, p16481, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  prime_of_certificate 523 2 10 [2, 3, 3, 29] ⟨p2, p3, p3, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p106693 : Nat.Prime 106693 :=
  prime_of_certificate 106693 2 17 [2, 2, 3, 17, 523] ⟨p2, p2, p3, p17, p523, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  prime_of_certificate 3761 3 12 [2, 2, 2, 2, 5, 47] ⟨p2, p2, p2, p2, p5, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p112831 : Nat.Prime 112831 :=
  prime_of_certificate 112831 12 17 [2, 3, 5, 3761] ⟨p2, p3, p5, p3761, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p114311 : Nat.Prime 114311 :=
  prime_of_certificate 114311 7 17 [2, 5, 7, 23, 71] ⟨p2, p5, p7, p23, p71, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p28867 : Nat.Prime 28867 :=
  prime_of_certificate 28867 3 15 [2, 3, 17, 283] ⟨p2, p3, p17, p283, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p115469 : Nat.Prime 115469 :=
  prime_of_certificate 115469 2 17 [2, 2, 28867] ⟨p2, p2, p28867, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p116107 : Nat.Prime 116107 :=
  prime_of_certificate 116107 2 17 [2, 3, 37, 523] ⟨p2, p3, p37, p523, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  prime_of_certificate 701 2 10 [2, 2, 5, 5, 7] ⟨p2, p2, p5, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p29443 : Nat.Prime 29443 :=
  prime_of_certificate 29443 2 15 [2, 3, 7, 701] ⟨p2, p3, p7, p701, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p117773 : Nat.Prime 117773 :=
  prime_of_certificate 117773 2 17 [2, 2, 29443] ⟨p2, p2, p29443, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p59621 : Nat.Prime 59621 :=
  prime_of_certificate 59621 3 16 [2, 2, 5, 11, 271] ⟨p2, p2, p5, p11, p271, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p119243 : Nat.Prime 119243 :=
  prime_of_certificate 119243 2 17 [2, 59621] ⟨p2, p59621, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p146681 : Nat.Prime 146681 :=
  prime_of_certificate 146681 3 18 [2, 2, 2, 5, 19, 193] ⟨p2, p2, p2, p5, p19, p193, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  prime_of_certificate 647 5 10 [2, 17, 19] ⟨p2, p17, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  prime_of_certificate 9059 2 14 [2, 7, 647] ⟨p2, p7, p647, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p163063 : Nat.Prime 163063 :=
  prime_of_certificate 163063 3 18 [2, 3, 3, 9059] ⟨p2, p3, p3, p9059, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p182921 : Nat.Prime 182921 :=
  prime_of_certificate 182921 11 18 [2, 2, 2, 5, 17, 269] ⟨p2, p2, p2, p5, p17, p269, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p206911 : Nat.Prime 206911 :=
  prime_of_certificate 206911 3 18 [2, 3, 3, 5, 11, 11, 19] ⟨p2, p3, p3, p5, p11, p11, p19, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p209621 : Nat.Prime 209621 :=
  prime_of_certificate 209621 2 18 [2, 2, 5, 47, 223] ⟨p2, p2, p5, p47, p223, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p275251 : Nat.Prime 275251 :=
  prime_of_certificate 275251 3 19 [2, 3, 5, 5, 5, 367] ⟨p2, p3, p5, p5, p5, p367, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p292561 : Nat.Prime 292561 :=
  prime_of_certificate 292561 7 19 [2, 2, 2, 2, 3, 5, 23, 53] ⟨p2, p2, p2, p2, p3, p5, p23, p53, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p358289 : Nat.Prime 358289 :=
  prime_of_certificate 358289 6 19 [2, 2, 2, 2, 7, 7, 457] ⟨p2, p2, p2, p2, p7, p7, p457, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  prime_of_certificate 757 2 10 [2, 2, 3, 3, 3, 7] ⟨p2, p2, p3, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p193793 : Nat.Prime 193793 :=
  prime_of_certificate 193793 3 18 [2, 2, 2, 2, 2, 2, 2, 2, 757] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p757, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p387587 : Nat.Prime 387587 :=
  prime_of_certificate 387587 2 19 [2, 193793] ⟨p2, p193793, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p412609 : Nat.Prime 412609 :=
  prime_of_certificate 412609 11 19 [2, 2, 2, 2, 2, 2, 3, 7, 307] ⟨p2, p2, p2, p2, p2, p2, p3, p7, p307, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  prime_of_certificate 6529 7 13 [2, 2, 2, 2, 2, 2, 2, 3, 17] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p470089 : Nat.Prime 470089 :=
  prime_of_certificate 470089 17 19 [2, 2, 2, 3, 3, 6529] ⟨p2, p2, p2, p3, p3, p6529, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p697303 : Nat.Prime 697303 :=
  prime_of_certificate 697303 3 20 [2, 3, 3, 3, 37, 349] ⟨p2, p3, p3, p3, p37, p349, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p716563 : Nat.Prime 716563 :=
  prime_of_certificate 716563 7 20 [2, 3, 3, 7, 11, 11, 47] ⟨p2, p3, p3, p7, p11, p11, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  prime_of_certificate 431 7 9 [2, 5, 43] ⟨p2, p5, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  prime_of_certificate 863 5 10 [2, 431] ⟨p2, p431, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p10357 : Nat.Prime 10357 :=
  prime_of_certificate 10357 2 14 [2, 2, 3, 863] ⟨p2, p2, p3, p863, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p724991 : Nat.Prime 724991 :=
  prime_of_certificate 724991 7 20 [2, 5, 7, 10357] ⟨p2, p5, p7, p10357, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p78643 : Nat.Prime 78643 :=
  prime_of_certificate 78643 11 17 [2, 3, 3, 17, 257] ⟨p2, p3, p3, p17, p257, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p786431 : Nat.Prime 786431 :=
  prime_of_certificate 786431 14 20 [2, 5, 78643] ⟨p2, p5, p78643, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p786433 : Nat.Prime 786433 :=
  prime_of_certificate 786433 10 20 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p819487 : Nat.Prime 819487 :=
  prime_of_certificate 819487 7 20 [2, 3, 3, 53, 859] ⟨p2, p3, p3, p53, p859, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 :=
  prime_of_certificate 9829 10 14 [2, 2, 3, 3, 3, 7, 13] ⟨p2, p2, p3, p3, p3, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1120507 : Nat.Prime 1120507 :=
  prime_of_certificate 1120507 2 21 [2, 3, 19, 9829] ⟨p2, p3, p19, p9829, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1317031 : Nat.Prime 1317031 :=
  prime_of_certificate 1317031 6 21 [2, 3, 5, 11, 13, 307] ⟨p2, p3, p5, p11, p13, p307, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p16111 : Nat.Prime 16111 :=
  prime_of_certificate 16111 7 14 [2, 3, 3, 5, 179] ⟨p2, p3, p3, p5, p179, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1707767 : Nat.Prime 1707767 :=
  prime_of_certificate 1707767 5 21 [2, 53, 16111] ⟨p2, p53, p16111, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  prime_of_certificate 1949 2 11 [2, 2, 487] ⟨p2, p2, p487, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1734611 : Nat.Prime 1734611 :=
  prime_of_certificate 1734611 2 21 [2, 5, 89, 1949] ⟨p2, p5, p89, p1949, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2786423 : Nat.Prime 2786423 :=
  prime_of_certificate 2786423 5 22 [2, 53, 97, 271] ⟨p2, p53, p97, p271, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3041231 : Nat.Prime 3041231 :=
  prime_of_certificate 3041231 7 22 [2, 5, 29, 10487] ⟨p2, p5, p29, p10487, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3129611 : Nat.Prime 3129611 :=
  prime_of_certificate 3129611 10 22 [2, 5, 11, 23, 1237] ⟨p2, p5, p11, p23, p1237, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4820287 : Nat.Prime 4820287 :=
  prime_of_certificate 4820287 3 23 [2, 3, 37, 21713] ⟨p2, p3, p37, p21713, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 :=
  prime_of_certificate 7213 5 13 [2, 2, 3, 601] ⟨p2, p2, p3, p601, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4919267 : Nat.Prime 4919267 :=
  prime_of_certificate 4919267 2 23 [2, 11, 31, 7213] ⟨p2, p11, p31, p7213, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  prime_of_certificate 3221 10 12 [2, 2, 5, 7, 23] ⟨p2, p2, p5, p7, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5978177 : Nat.Prime 5978177 :=
  prime_of_certificate 5978177 3 23 [2, 2, 2, 2, 2, 2, 29, 3221] ⟨p2, p2, p2, p2, p2, p2, p29, p3221, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p8053 : Nat.Prime 8053 :=
  prime_of_certificate 8053 2 13 [2, 2, 3, 11, 61] ⟨p2, p2, p3, p11, p61, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p7183277 : Nat.Prime 7183277 :=
  prime_of_certificate 7183277 2 23 [2, 2, 223, 8053] ⟨p2, p2, p223, p8053, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  prime_of_certificate 2347 3 12 [2, 3, 17, 23] ⟨p2, p3, p17, p23, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p10068631 : Nat.Prime 10068631 :=
  prime_of_certificate 10068631 3 24 [2, 3, 5, 11, 13, 2347] ⟨p2, p3, p5, p11, p13, p2347, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  prime_of_certificate 1433 3 11 [2, 2, 2, 179] ⟨p2, p2, p2, p179, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p20063 : Nat.Prime 20063 :=
  prime_of_certificate 20063 5 15 [2, 7, 1433] ⟨p2, p7, p1433, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p40127 : Nat.Prime 40127 :=
  prime_of_certificate 40127 5 16 [2, 20063] ⟨p2, p20063, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p10593529 : Nat.Prime 10593529 :=
  prime_of_certificate 10593529 13 24 [2, 2, 2, 3, 11, 40127] ⟨p2, p2, p2, p3, p11, p40127, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  prime_of_certificate 821 2 10 [2, 2, 5, 41] ⟨p2, p2, p5, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12034219 : Nat.Prime 12034219 :=
  prime_of_certificate 12034219 3 24 [2, 3, 7, 349, 821] ⟨p2, p3, p7, p349, p821, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p69031 : Nat.Prime 69031 :=
  prime_of_certificate 69031 3 17 [2, 3, 3, 5, 13, 59] ⟨p2, p3, p3, p5, p13, p59, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p15739069 : Nat.Prime 15739069 :=
  prime_of_certificate 15739069 2 24 [2, 2, 3, 19, 69031] ⟨p2, p2, p3, p19, p69031, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p15790321 : Nat.Prime 15790321 :=
  prime_of_certificate 15790321 19 24 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] ⟨p2, p2, p2, p2, p3, p3, p5, p7, p13, p241, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1739539 : Nat.Prime 1739539 :=
  prime_of_certificate 1739539 3 21 [2, 3, 3, 241, 401] ⟨p2, p3, p3, p241, p401, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p6958157 : Nat.Prime 6958157 :=
  prime_of_certificate 6958157 2 23 [2, 2, 1739539] ⟨p2, p2, p1739539, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p41748943 : Nat.Prime 41748943 :=
  prime_of_certificate 41748943 6 26 [2, 3, 6958157] ⟨p2, p3, p6958157, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p48012229 : Nat.Prime 48012229 :=
  prime_of_certificate 48012229 2 26 [2, 2, 3, 3, 11, 263, 461] ⟨p2, p2, p3, p3, p11, p263, p461, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p60265409 : Nat.Prime 60265409 :=
  prime_of_certificate 60265409 3 26 [2, 2, 2, 2, 2, 2, 7, 17, 41, 193] ⟨p2, p2, p2, p2, p2, p2, p7, p17, p41, p193, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p126666667 : Nat.Prime 126666667 :=
  prime_of_certificate 126666667 2 27 [2, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 197] ⟨p2, p3, p3, p3, p3, p3, p3, p3, p3, p7, p7, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p20051 : Nat.Prime 20051 :=
  prime_of_certificate 20051 2 15 [2, 5, 5, 401] ⟨p2, p5, p5, p401, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p141760571 : Nat.Prime 141760571 :=
  prime_of_certificate 141760571 10 28 [2, 5, 7, 101, 20051] ⟨p2, p5, p7, p101, p20051, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  prime_of_certificate 4691 2 13 [2, 5, 7, 67] ⟨p2, p5, p7, p67, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p121967 : Nat.Prime 121967 :=
  prime_of_certificate 121967 5 17 [2, 13, 4691] ⟨p2, p13, p4691, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p159044969 : Nat.Prime 159044969 :=
  prime_of_certificate 159044969 3 28 [2, 2, 2, 163, 121967] ⟨p2, p2, p2, p163, p121967, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p318089939 : Nat.Prime 318089939 :=
  prime_of_certificate 318089939 2 29 [2, 159044969] ⟨p2, p159044969, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  prime_of_certificate 929 3 10 [2, 2, 2, 2, 2, 29] ⟨p2, p2, p2, p2, p2, p29, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  prime_of_certificate 2221 2 12 [2, 2, 3, 5, 37] ⟨p2, p2, p3, p5, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1027527883 : Nat.Prime 1027527883 :=
  prime_of_certificate 1027527883 13 30 [2, 3, 83, 929, 2221] ⟨p2, p3, p83, p929, p2221, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  prime_of_certificate 239 7 8 [2, 7, 17] ⟨p2, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p25318242253 : Nat.Prime 25318242253 :=
  prime_of_certificate 25318242253 2 35 [2, 2, 3, 3, 3, 3, 31, 53, 199, 239] ⟨p2, p2, p3, p3, p3, p3, p31, p53, p199, p239, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  prime_of_certificate 5711 19 13 [2, 5, 571] ⟨p2, p5, p571, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  prime_of_certificate 11423 5 14 [2, 5711] ⟨p2, p5711, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  prime_of_certificate 1861 2 11 [2, 2, 3, 5, 31] ⟨p2, p2, p3, p5, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p442919 : Nat.Prime 442919 :=
  prime_of_certificate 442919 7 19 [2, 7, 17, 1861] ⟨p2, p7, p17, p1861, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p885839 : Nat.Prime 885839 :=
  prime_of_certificate 885839 11 20 [2, 442919] ⟨p2, p442919, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p161903022353 : Nat.Prime 161903022353 :=
  prime_of_certificate 161903022353 3 38 [2, 2, 2, 2, 11423, 885839] ⟨p2, p2, p2, p2, p11423, p885839, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p971418134119 : Nat.Prime 971418134119 :=
  prime_of_certificate 971418134119 6 40 [2, 3, 161903022353] ⟨p2, p3, p161903022353, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1110275260417 : Nat.Prime 1110275260417 :=
  prime_of_certificate 1110275260417 10 41 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 7, 7, 7, 7] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p7, p7, p7, p7, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p1665412890623 : Nat.Prime 1665412890623 :=
  prime_of_certificate 1665412890623 5 41 [2, 13, 23, 37, 73, 409, 2521] ⟨p2, p13, p23, p37, p73, p409, p2521, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p3330825781247 : Nat.Prime 3330825781247 :=
  prime_of_certificate 3330825781247 5 42 [2, 1665412890623] ⟨p2, p1665412890623, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem y125 : PassesAt 26 125 :=
  passes_at_of_certificate 26 125 [2, 3, 5, 7] ⟨p2, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4372 : PassesAt 26 4372 :=
  passes_at_of_certificate 26 4372 [2, 3, 5, 7, 1093] ⟨p2, p3, p5, p7, p1093, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4373 : PassesAt 26 4373 :=
  passes_at_of_certificate 26 4373 [2, 3, 5, 7, 547] ⟨p2, p3, p5, p7, p547, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4374 : PassesAt 26 4374 :=
  passes_at_of_certificate 26 4374 [2, 3, 5, 7, 547] ⟨p2, p3, p5, p7, p547, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y13122 : PassesAt 26 13122 :=
  passes_at_of_certificate 26 13122 [2, 3, 5, 7, 11, 17] ⟨p2, p3, p5, p7, p11, p17, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y156247 : PassesAt 26 156247 :=
  passes_at_of_certificate 26 156247 [2, 3, 5, 7, 13, 17, 101] ⟨p2, p3, p5, p7, p13, p17, p101, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y156248 : PassesAt 26 156248 :=
  passes_at_of_certificate 26 156248 [2, 3, 5, 37, 41, 103] ⟨p2, p3, p5, p37, p41, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y483325 : PassesAt 26 483325 :=
  passes_at_of_certificate 26 483325 [2, 3, 5, 13, 17, 59, 19333] ⟨p2, p3, p5, p13, p17, p59, p19333, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y483326 : PassesAt 26 483326 :=
  passes_at_of_certificate 26 483326 [2, 3, 7, 11, 13, 17, 59] ⟨p2, p3, p7, p11, p13, p17, p59, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y483327 : PassesAt 26 483327 :=
  passes_at_of_certificate 26 483327 [2, 3, 5, 7, 11, 13, 17, 59] ⟨p2, p3, p5, p7, p11, p13, p17, p59, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y688125 : PassesAt 26 688125 :=
  passes_at_of_certificate 26 688125 [2, 3, 5, 7, 11, 17, 37] ⟨p2, p3, p5, p7, p11, p17, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y688126 : PassesAt 26 688126 :=
  passes_at_of_certificate 26 688126 [2, 3, 7, 11, 13, 17, 37] ⟨p2, p3, p7, p11, p13, p17, p37, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y688127 : PassesAt 26 688127 :=
  passes_at_of_certificate 26 688127 [2, 3, 5, 7, 11, 13, 43] ⟨p2, p3, p5, p7, p11, p13, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y966653 : PassesAt 26 966653 :=
  passes_at_of_certificate 26 966653 [2, 3, 5, 13, 17, 59, 103] ⟨p2, p3, p5, p13, p17, p59, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y966654 : PassesAt 26 966654 :=
  passes_at_of_certificate 26 966654 [2, 3, 5, 13, 17, 29, 41] ⟨p2, p3, p5, p13, p17, p29, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1071872 : PassesAt 26 1071872 :=
  passes_at_of_certificate 26 1071872 [2, 3, 5, 7, 11, 53, 79] ⟨p2, p3, p5, p7, p11, p53, p79, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1376253 : PassesAt 26 1376253 :=
  passes_at_of_certificate 26 1376253 [2, 3, 5, 7, 11, 29, 47] ⟨p2, p3, p5, p7, p11, p29, p47, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1376254 : PassesAt 26 1376254 :=
  passes_at_of_certificate 26 1376254 [2, 3, 5, 7, 11, 47, 275251] ⟨p2, p3, p5, p7, p11, p47, p275251, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1449981 : PassesAt 26 1449981 :=
  passes_at_of_certificate 26 1449981 [2, 3, 13, 17, 59, 724991] ⟨p2, p3, p13, p17, p59, p724991, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5471872 : PassesAt 26 5471872 :=
  passes_at_of_certificate 26 5471872 [2, 3, 5, 7, 11, 17, 31, 103] ⟨p2, p3, p5, p7, p11, p17, p31, p103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6436340 : PassesAt 26 6436340 :=
  passes_at_of_certificate 26 6436340 [2, 3, 5, 11, 23, 109, 292561] ⟨p2, p3, p5, p11, p23, p109, p292561, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6436341 : PassesAt 26 6436341 :=
  passes_at_of_certificate 26 6436341 [2, 3, 11, 23, 31, 41, 109] ⟨p2, p3, p11, p23, p31, p41, p109, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y8168445 : PassesAt 26 8168445 :=
  passes_at_of_certificate 26 8168445 [2, 3, 5, 7, 11, 13, 83, 2659] ⟨p2, p3, p5, p7, p11, p13, p83, p2659, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9764864 : PassesAt 26 9764864 :=
  passes_at_of_certificate 26 9764864 [2, 3, 5, 7, 11, 83, 149] ⟨p2, p3, p5, p7, p11, p83, p149, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12890623 : PassesAt 26 12890623 :=
  passes_at_of_certificate 26 12890623 [2, 3, 5, 7, 11, 17, 19, 23, 43] ⟨p2, p3, p5, p7, p11, p17, p19, p23, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12890624 : PassesAt 26 12890624 :=
  passes_at_of_certificate 26 12890624 [2, 3, 5, 7, 11, 17, 19, 23, 43] ⟨p2, p3, p5, p7, p11, p17, p19, p23, p43, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y17432574 : PassesAt 26 17432574 :=
  passes_at_of_certificate 26 17432574 [2, 3, 5, 7, 19, 23, 2657] ⟨p2, p3, p5, p7, p19, p23, p2657, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y17432575 : PassesAt 26 17432575 :=
  passes_at_of_certificate 26 17432575 [2, 3, 5, 7, 19, 2657, 697303] ⟨p2, p3, p5, p7, p19, p2657, p697303, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y17432576 : PassesAt 26 17432576 :=
  passes_at_of_certificate 26 17432576 [2, 3, 7, 19, 223, 2657] ⟨p2, p3, p7, p19, p223, p2657, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y17764998 : PassesAt 26 17764998 :=
  passes_at_of_certificate 26 17764998 [2, 3, 5, 7, 11, 17, 19, 151] ⟨p2, p3, p5, p7, p11, p17, p19, p151, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y17764999 : PassesAt 26 17764999 :=
  passes_at_of_certificate 26 17764999 [2, 3, 5, 7, 11, 17, 19, 151] ⟨p2, p3, p5, p7, p11, p17, p19, p151, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y20709375 : PassesAt 26 20709375 :=
  passes_at_of_certificate 26 20709375 [2, 3, 5, 13, 47, 61, 79] ⟨p2, p3, p5, p13, p47, p61, p79, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y24505335 : PassesAt 26 24505335 :=
  passes_at_of_certificate 26 24505335 [2, 3, 5, 11, 13, 83, 151] ⟨p2, p3, p5, p11, p13, p83, p151, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y25781247 : PassesAt 26 25781247 :=
  passes_at_of_certificate 26 25781247 [2, 3, 5, 11, 13, 17, 1151] ⟨p2, p3, p5, p11, p13, p17, p1151, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y34865151 : PassesAt 26 34865151 :=
  passes_at_of_certificate 26 34865151 [2, 3, 7, 19, 1321, 2657] ⟨p2, p3, p7, p19, p1321, p2657, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y34865152 : PassesAt 26 34865152 :=
  passes_at_of_certificate 26 34865152 [2, 3, 5, 7, 13, 19, 251, 1321] ⟨p2, p3, p5, p7, p13, p19, p251, p1321, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y36315133 : PassesAt 26 36315133 :=
  passes_at_of_certificate 26 36315133 [2, 3, 5, 11, 13, 29, 31, 41] ⟨p2, p3, p5, p11, p13, p29, p31, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y36315134 : PassesAt 26 36315134 :=
  passes_at_of_certificate 26 36315134 [2, 3, 5, 11, 13, 19, 23, 29, 31] ⟨p2, p3, p5, p11, p13, p19, p23, p29, p31, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y36315135 : PassesAt 26 36315135 :=
  passes_at_of_certificate 26 36315135 [2, 3, 5, 11, 13, 19, 23, 31, 41] ⟨p2, p3, p5, p11, p13, p19, p23, p31, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y43046718 : PassesAt 26 43046718 :=
  passes_at_of_certificate 26 43046718 [2, 3, 5, 11, 13, 17, 41, 89] ⟨p2, p3, p5, p11, p13, p17, p41, p89, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y43046719 : PassesAt 26 43046719 :=
  passes_at_of_certificate 26 43046719 [2, 3, 5, 17, 41, 89, 193] ⟨p2, p3, p5, p17, p41, p89, p193, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y43046720 : PassesAt 26 43046720 :=
  passes_at_of_certificate 26 43046720 [2, 3, 5, 17, 19, 41, 193, 119243] ⟨p2, p3, p5, p17, p19, p41, p193, p119243, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y52297728 : PassesAt 26 52297728 :=
  passes_at_of_certificate 26 52297728 [2, 3, 5, 7, 11, 17, 19, 29, 2657] ⟨p2, p3, p5, p7, p11, p17, p19, p29, p2657, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y72630269 : PassesAt 26 72630269 :=
  passes_at_of_certificate 26 72630269 [2, 3, 5, 7, 11, 13, 31, 41, 269] ⟨p2, p3, p5, p7, p11, p13, p31, p41, p269, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y72630270 : PassesAt 26 72630270 :=
  passes_at_of_certificate 26 72630270 [2, 3, 5, 7, 11, 13, 17, 31, 41] ⟨p2, p3, p5, p7, p11, p13, p17, p31, p41, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y86093439 : PassesAt 26 86093439 :=
  passes_at_of_certificate 26 86093439 [2, 3, 5, 7, 17, 23, 41, 43, 191] ⟨p2, p3, p5, p7, p17, p23, p41, p43, p191, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y86093440 : PassesAt 26 86093440 :=
  passes_at_of_certificate 26 86093440 [2, 3, 5, 7, 17, 41, 191, 193] ⟨p2, p3, p5, p7, p17, p41, p191, p193, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y108945405 : PassesAt 26 108945405 :=
  passes_at_of_certificate 26 108945405 [2, 3, 5, 11, 13, 31, 41, 1297] ⟨p2, p3, p5, p11, p13, p31, p41, p1297, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y129140160 : PassesAt 26 129140160 :=
  passes_at_of_certificate 26 129140160 [2, 3, 5, 17, 29, 41, 47, 193] ⟨p2, p3, p5, p17, p29, p41, p47, p193, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y132890622 : PassesAt 26 132890622 :=
  passes_at_of_certificate 26 132890622 [2, 3, 5, 7, 491, 4547] ⟨p2, p3, p5, p7, p491, p4547, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y132890623 : PassesAt 26 132890623 :=
  passes_at_of_certificate 26 132890623 [2, 3, 5, 7, 11, 461, 491] ⟨p2, p3, p5, p7, p11, p461, p491, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y132890624 : PassesAt 26 132890624 :=
  passes_at_of_certificate 26 132890624 [2, 3, 5, 7, 11, 461, 683] ⟨p2, p3, p5, p7, p11, p461, p683, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y134217726 : PassesAt 26 134217726 :=
  passes_at_of_certificate 26 134217726 [2, 3, 7, 19, 73, 2731, 8191] ⟨p2, p3, p7, p19, p73, p2731, p8191, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y134217727 : PassesAt 26 134217727 :=
  passes_at_of_certificate 26 134217727 [2, 3, 5, 7, 19, 53, 73, 157] ⟨p2, p3, p5, p7, p19, p53, p73, p157, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y134217728 : PassesAt 26 134217728 :=
  passes_at_of_certificate 26 134217728 [2, 3, 5, 19, 53, 157, 1613] ⟨p2, p3, p5, p19, p53, p157, p1613, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y184549373 : PassesAt 26 184549373 :=
  passes_at_of_certificate 26 184549373 [2, 3, 5, 11, 19, 271, 12611] ⟨p2, p3, p5, p11, p19, p271, p12611, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y184549374 : PassesAt 26 184549374 :=
  passes_at_of_certificate 26 184549374 [2, 3, 5, 11, 19, 37, 71, 271] ⟨p2, p3, p5, p11, p19, p37, p71, p271, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y189999997 : PassesAt 26 189999997 :=
  passes_at_of_certificate 26 189999997 [2, 3, 5, 7, 11, 19, 197, 271] ⟨p2, p3, p5, p7, p11, p19, p197, p271, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y189999998 : PassesAt 26 189999998 :=
  passes_at_of_certificate 26 189999998 [2, 3, 5, 7, 19, 59, 127, 197] ⟨p2, p3, p5, p7, p19, p59, p127, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y189999999 : PassesAt 26 189999999 :=
  passes_at_of_certificate 26 189999999 [2, 3, 5, 7, 19, 59, 127, 197] ⟨p2, p3, p5, p7, p19, p59, p127, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y214358878 : PassesAt 26 214358878 :=
  passes_at_of_certificate 26 214358878 [2, 3, 5, 7, 11, 61, 73, 107] ⟨p2, p3, p5, p7, p11, p61, p73, p107, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y214358879 : PassesAt 26 214358879 :=
  passes_at_of_certificate 26 214358879 [2, 3, 5, 7, 11, 17, 61, 73, 1223] ⟨p2, p3, p5, p7, p11, p17, p61, p73, p1223, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y265781247 : PassesAt 26 265781247 :=
  passes_at_of_certificate 26 265781247 [2, 3, 5, 7, 17, 37, 73, 8111] ⟨p2, p3, p5, p7, p17, p37, p73, p8111, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y265781248 : PassesAt 26 265781248 :=
  passes_at_of_certificate 26 265781248 [2, 3, 5, 7, 37, 8111, 7183277] ⟨p2, p3, p5, p7, p37, p8111, p7183277, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y268435455 : PassesAt 26 268435455 :=
  passes_at_of_certificate 26 268435455 [2, 3, 5, 17, 19, 29, 43, 113] ⟨p2, p3, p5, p17, p19, p29, p43, p113, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y268435456 : PassesAt 26 268435456 :=
  passes_at_of_certificate 26 268435456 [2, 3, 17, 19, 87211, 15790321] ⟨p2, p3, p17, p19, p87211, p15790321, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y301327045 : PassesAt 26 301327045 :=
  passes_at_of_certificate 26 301327045 [2, 3, 5, 7, 11, 23, 53, 60265409] ⟨p2, p3, p5, p7, p11, p23, p53, p60265409, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y301327046 : PassesAt 26 301327046 :=
  passes_at_of_certificate 26 301327046 [2, 3, 7, 11, 23, 53, 641, 470089] ⟨p2, p3, p7, p11, p23, p53, p641, p470089, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y301327047 : PassesAt 26 301327047 :=
  passes_at_of_certificate 26 301327047 [2, 3, 5, 7, 11, 23, 53, 641] ⟨p2, p3, p5, p7, p11, p23, p53, p641, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y379999997 : PassesAt 26 379999997 :=
  passes_at_of_certificate 26 379999997 [2, 3, 5, 7, 13, 17, 19, 23, 197] ⟨p2, p3, p5, p7, p13, p17, p19, p23, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y379999998 : PassesAt 26 379999998 :=
  passes_at_of_certificate 26 379999998 [2, 3, 5, 7, 19, 197, 126666667] ⟨p2, p3, p5, p7, p19, p197, p126666667, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y398671872 : PassesAt 26 398671872 :=
  passes_at_of_certificate 26 398671872 [2, 3, 5, 7, 29, 31, 641, 8111] ⟨p2, p3, p5, p7, p29, p31, p641, p8111, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y402653184 : PassesAt 26 402653184 :=
  passes_at_of_certificate 26 402653184 [2, 3, 5, 11, 13, 19, 1399, 1567] ⟨p2, p3, p5, p11, p13, p19, p1399, p1567, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y537109375 : PassesAt 26 537109375 :=
  passes_at_of_certificate 26 537109375 [2, 3, 5, 7, 11, 13, 29, 251, 487] ⟨p2, p3, p5, p7, p11, p13, p29, p251, p487, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y569999997 : PassesAt 26 569999997 :=
  passes_at_of_certificate 26 569999997 [2, 3, 5, 7, 19, 41, 71, 197] ⟨p2, p3, p5, p7, p19, p41, p71, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y602654093 : PassesAt 26 602654093 :=
  passes_at_of_certificate 26 602654093 [2, 3, 5, 7, 11, 23, 53, 137, 823] ⟨p2, p3, p5, p7, p11, p23, p53, p137, p823, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y602654094 : PassesAt 26 602654094 :=
  passes_at_of_certificate 26 602654094 [2, 3, 5, 7, 11, 17, 23, 53, 137] ⟨p2, p3, p5, p7, p11, p17, p23, p53, p137, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y903981141 : PassesAt 26 903981141 :=
  passes_at_of_certificate 26 903981141 [2, 3, 7, 11, 13, 23, 31, 53, 61] ⟨p2, p3, p7, p11, p13, p23, p31, p53, p61, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1487503357 : PassesAt 26 1487503357 :=
  passes_at_of_certificate 26 1487503357 [2, 3, 5, 7, 11, 23, 139, 311, 1297] ⟨p2, p3, p5, p7, p11, p23, p139, p311, p1297, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1487503358 : PassesAt 26 1487503358 :=
  passes_at_of_certificate 26 1487503358 [2, 3, 5, 7, 11, 61, 311, 1297] ⟨p2, p3, p5, p7, p11, p61, p311, p1297, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1487503359 : PassesAt 26 1487503359 :=
  passes_at_of_certificate 26 1487503359 [2, 3, 5, 7, 61, 311, 1297] ⟨p2, p3, p5, p7, p61, p311, p1297, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2050781247 : PassesAt 26 2050781247 :=
  passes_at_of_certificate 26 2050781247 [2, 3, 5, 7, 11, 17, 1583, 117773] ⟨p2, p3, p5, p7, p11, p17, p1583, p117773, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2711943421 : PassesAt 26 2711943421 :=
  passes_at_of_certificate 26 2711943421 [2, 3, 7, 11, 2687, 91753] ⟨p2, p3, p7, p11, p2687, p91753, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2711943422 : PassesAt 26 2711943422 :=
  passes_at_of_certificate 26 2711943422 [2, 3, 5, 7, 101, 157, 6841] ⟨p2, p3, p5, p7, p101, p157, p6841, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2711943423 : PassesAt 26 2711943423 :=
  passes_at_of_certificate 26 2711943423 [2, 3, 5, 7, 31, 101, 157, 6841] ⟨p2, p3, p5, p7, p31, p101, p157, p6841, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2975006717 : PassesAt 26 2975006717 :=
  passes_at_of_certificate 26 2975006717 [2, 3, 5, 7, 19, 37, 311, 1297] ⟨p2, p3, p5, p7, p19, p37, p311, p1297, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2975006718 : PassesAt 26 2975006718 :=
  passes_at_of_certificate 26 2975006718 [2, 3, 5, 7, 19, 37, 311, 1297] ⟨p2, p3, p5, p7, p19, p37, p311, p1297, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4462510077 : PassesAt 26 4462510077 :=
  passes_at_of_certificate 26 4462510077 [2, 3, 5, 7, 13, 31, 311, 1297] ⟨p2, p3, p5, p7, p13, p31, p311, p1297, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4638671872 : PassesAt 26 4638671872 :=
  passes_at_of_certificate 26 4638671872 [2, 3, 5, 11, 19, 149, 179, 25307] ⟨p2, p3, p5, p11, p19, p149, p179, p25307, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5403265622 : PassesAt 26 5403265622 :=
  passes_at_of_certificate 26 5403265622 [2, 3, 5, 7, 37, 53, 61, 4657] ⟨p2, p3, p5, p7, p37, p53, p61, p4657, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5403265623 : PassesAt 26 5403265623 :=
  passes_at_of_certificate 26 5403265623 [2, 3, 5, 7, 11, 53, 61, 5669] ⟨p2, p3, p5, p7, p11, p53, p61, p5669, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5423886845 : PassesAt 26 5423886845 :=
  passes_at_of_certificate 26 5423886845 [2, 3, 5, 7, 13, 67, 95803] ⟨p2, p3, p5, p7, p13, p67, p95803, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5423886846 : PassesAt 26 5423886846 :=
  passes_at_of_certificate 26 5423886846 [2, 3, 7, 29, 10593529] ⟨p2, p3, p7, p29, p10593529, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y7340031997 : PassesAt 26 7340031997 :=
  passes_at_of_certificate 26 7340031997 [2, 3, 5, 7, 13, 23, 59, 1231, 10068631] ⟨p2, p3, p5, p7, p13, p23, p59, p1231, p10068631, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y7340031998 : PassesAt 26 7340031998 :=
  passes_at_of_certificate 26 7340031998 [2, 3, 5, 7, 13, 23, 59, 97, 1231] ⟨p2, p3, p5, p7, p13, p23, p59, p97, p1231, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y8135830269 : PassesAt 26 8135830269 :=
  passes_at_of_certificate 26 8135830269 [2, 3, 5, 7, 191, 70459, 115469] ⟨p2, p3, p5, p7, p191, p70459, p115469, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y8589934592 : PassesAt 26 8589934592 :=
  passes_at_of_certificate 26 8589934592 [2, 3, 5, 11, 67, 577, 641, 683] ⟨p2, p3, p5, p11, p67, p577, p641, p683, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y11811160064 : PassesAt 26 11811160064 :=
  passes_at_of_certificate 26 11811160064 [2, 3, 5, 7, 11, 47, 4919267] ⟨p2, p3, p5, p7, p11, p47, p4919267, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12847153149 : PassesAt 26 12847153149 :=
  passes_at_of_certificate 26 12847153149 [2, 3, 5, 7, 13, 29, 71, 317, 1021] ⟨p2, p3, p5, p7, p13, p29, p71, p317, p1021, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12884901885 : PassesAt 26 12884901885 :=
  passes_at_of_certificate 26 12884901885 [2, 3, 5, 11, 13, 17, 101, 257, 563] ⟨p2, p3, p5, p11, p13, p17, p101, p257, p563, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12884901886 : PassesAt 26 12884901886 :=
  passes_at_of_certificate 26 12884901886 [2, 3, 11, 13, 19, 101, 563, 947] ⟨p2, p3, p11, p13, p19, p101, p563, p947, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12884901887 : PassesAt 26 12884901887 :=
  passes_at_of_certificate 26 12884901887 [2, 3, 5, 7, 11, 13, 19, 563, 947] ⟨p2, p3, p5, p7, p11, p13, p19, p563, p947, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y13225781247 : PassesAt 26 13225781247 :=
  passes_at_of_certificate 26 13225781247 [2, 3, 5, 7, 11, 19, 47, 191, 5581] ⟨p2, p3, p5, p7, p11, p19, p47, p191, p5581, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y17024127232 : PassesAt 26 17024127232 :=
  passes_at_of_certificate 26 17024127232 [2, 3, 5, 7, 17, 23, 61, 1733, 9473] ⟨p2, p3, p5, p7, p17, p23, p61, p1733, p9473, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y21340618749 : PassesAt 26 21340618749 :=
  passes_at_of_certificate 26 21340618749 [2, 3, 5, 11, 53, 61, 151, 181, 5171] ⟨p2, p3, p5, p11, p53, p61, p151, p181, p5171, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y21750594171 : PassesAt 26 21750594171 :=
  passes_at_of_certificate 26 21750594171 [2, 3, 7, 11, 17, 1097, 1511, 6607] ⟨p2, p3, p7, p11, p17, p1097, p1511, p6607, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y21750594172 : PassesAt 26 21750594172 :=
  passes_at_of_certificate 26 21750594172 [2, 3, 5, 7, 11, 17, 1097, 1511] ⟨p2, p3, p5, p7, p11, p17, p1097, p1511, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y21750594173 : PassesAt 26 21750594173 :=
  passes_at_of_certificate 26 21750594173 [2, 3, 5, 7, 11, 751, 1097, 1511] ⟨p2, p3, p5, p7, p11, p751, p1097, p1511, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y23715887104 : PassesAt 26 23715887104 :=
  passes_at_of_certificate 26 23715887104 [2, 3, 5, 7, 11, 13, 53, 137, 151, 251] ⟨p2, p3, p5, p7, p11, p13, p53, p137, p151, p251, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y25769803773 : PassesAt 26 25769803773 :=
  passes_at_of_certificate 26 25769803773 [2, 3, 5, 7, 11, 13, 23, 89, 563, 947] ⟨p2, p3, p5, p7, p11, p13, p23, p89, p563, p947, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y25769803774 : PassesAt 26 25769803774 :=
  passes_at_of_certificate 26 25769803774 [2, 3, 5, 11, 13, 563, 947, 13613] ⟨p2, p3, p5, p11, p13, p563, p947, p13613, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y26910654461 : PassesAt 26 26910654461 :=
  passes_at_of_certificate 26 26910654461 [2, 3, 7, 11, 401, 1373, 4481] ⟨p2, p3, p7, p11, p401, p1373, p4481, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y26910654462 : PassesAt 26 26910654462 :=
  passes_at_of_certificate 26 26910654462 [2, 3, 5, 7, 11, 19, 23, 401, 1373] ⟨p2, p3, p5, p7, p11, p19, p23, p401, p1373, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y30574218750 : PassesAt 26 30574218750 :=
  passes_at_of_certificate 26 30574218750 [2, 3, 5, 7, 11, 13, 17, 19, 31, 149, 2609] ⟨p2, p3, p5, p7, p11, p13, p17, p19, p31, p149, p2609, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y34447818750 : PassesAt 26 34447818750 :=
  passes_at_of_certificate 26 34447818750 [2, 3, 5, 23, 29, 43, 151, 191, 141760571] ⟨p2, p3, p5, p23, p29, p43, p151, p191, p141760571, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y50365234374 : PassesAt 26 50365234374 :=
  passes_at_of_certificate 26 50365234374 [2, 3, 5, 7, 13, 23, 103, 107, 137, 241] ⟨p2, p3, p5, p7, p13, p23, p103, p107, p137, p241, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y50755272702 : PassesAt 26 50755272702 :=
  passes_at_of_certificate 26 50755272702 [2, 3, 5, 6367, 12101, 25537] ⟨p2, p3, p5, p6367, p12101, p25537, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y50755272703 : PassesAt 26 50755272703 :=
  passes_at_of_certificate 26 50755272703 [2, 3, 5, 6367, 12101, 25537] ⟨p2, p3, p5, p6367, p12101, p25537, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y50755272704 : PassesAt 26 50755272704 :=
  passes_at_of_certificate 26 50755272704 [2, 3, 5, 89, 6367, 12101] ⟨p2, p3, p5, p89, p6367, p12101, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y64426592430 : PassesAt 26 64426592430 :=
  passes_at_of_certificate 26 64426592430 [2, 3, 5, 7, 89, 293, 449, 5531] ⟨p2, p3, p5, p7, p89, p293, p449, p5531, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y65251782519 : PassesAt 26 65251782519 :=
  passes_at_of_certificate 26 65251782519 [2, 3, 5, 7, 11, 1097, 1429, 1511] ⟨p2, p3, p5, p7, p11, p1097, p1429, p1511, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y74147954685 : PassesAt 26 74147954685 :=
  passes_at_of_certificate 26 74147954685 [2, 3, 5, 7, 13, 31, 97, 109, 1213] ⟨p2, p3, p5, p7, p13, p31, p97, p109, p1213, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y81787109373 : PassesAt 26 81787109373 :=
  passes_at_of_certificate 26 81787109373 [2, 3, 5, 7, 19, 67, 223, 997, 12511] ⟨p2, p3, p5, p7, p19, p67, p223, p997, p12511, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y81787109374 : PassesAt 26 81787109374 :=
  passes_at_of_certificate 26 81787109374 [2, 3, 5, 7, 19, 67, 109, 113, 223] ⟨p2, p3, p5, p7, p19, p67, p109, p113, p223, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y81787109375 : PassesAt 26 81787109375 :=
  passes_at_of_certificate 26 81787109375 [2, 3, 5, 7, 13, 17, 19, 67, 71, 109] ⟨p2, p3, p5, p7, p13, p17, p19, p67, p71, p109, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y83740234373 : PassesAt 26 83740234373 :=
  passes_at_of_certificate 26 83740234373 [2, 3, 5, 7, 31, 43, 113, 157, 547] ⟨p2, p3, p5, p7, p31, p43, p113, p157, p547, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y83740234374 : PassesAt 26 83740234374 :=
  passes_at_of_certificate 26 83740234374 [2, 3, 5, 7, 547, 67651, 412609] ⟨p2, p3, p5, p7, p547, p67651, p412609, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y96467701758 : PassesAt 26 96467701758 :=
  passes_at_of_certificate 26 96467701758 [2, 3, 5, 11, 13, 19, 83, 101, 149, 313] ⟨p2, p3, p5, p11, p13, p19, p83, p101, p149, p313, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y96467701759 : PassesAt 26 96467701759 :=
  passes_at_of_certificate 26 96467701759 [2, 3, 5, 11, 13, 19, 83, 101, 149, 313] ⟨p2, p3, p5, p11, p13, p19, p83, p101, p149, p313, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y96467701760 : PassesAt 26 96467701760 :=
  passes_at_of_certificate 26 96467701760 [2, 3, 5, 83, 101, 149, 313, 983] ⟨p2, p3, p5, p83, p101, p149, p313, p983, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y101510545407 : PassesAt 26 101510545407 :=
  passes_at_of_certificate 26 101510545407 [2, 3, 5, 7, 13, 6367, 12101, 25261] ⟨p2, p3, p5, p7, p13, p6367, p12101, p25261, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y101510545408 : PassesAt 26 101510545408 :=
  passes_at_of_certificate 26 101510545408 [2, 3, 5, 7, 11, 13, 5647, 6367] ⟨p2, p3, p5, p7, p11, p13, p5647, p6367, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y150907109373 : PassesAt 26 150907109373 :=
  passes_at_of_certificate 26 150907109373 [2, 3, 5, 7, 11, 3469, 5279, 5953] ⟨p2, p3, p5, p7, p11, p3469, p5279, p5953, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y152265818112 : PassesAt 26 152265818112 :=
  passes_at_of_certificate 26 152265818112 [2, 3, 5, 19, 5683, 6367, 12101] ⟨p2, p3, p5, p19, p5683, p6367, p12101, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y163574218749 : PassesAt 26 163574218749 :=
  passes_at_of_certificate 26 163574218749 [2, 3, 5, 7, 19, 67, 79, 1669, 12511] ⟨p2, p3, p5, p7, p19, p67, p79, p1669, p12511, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y163574218750 : PassesAt 26 163574218750 :=
  passes_at_of_certificate 26 163574218750 [2, 3, 5, 7, 11, 19, 67, 389, 12511] ⟨p2, p3, p5, p7, p11, p19, p67, p389, p12511, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y173042031615 : PassesAt 26 173042031615 :=
  passes_at_of_certificate 26 173042031615 [2, 3, 5, 7, 13, 23, 1061, 1381, 2309] ⟨p2, p3, p5, p7, p13, p23, p1061, p1381, p2309, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y173042031616 : PassesAt 26 173042031616 :=
  passes_at_of_certificate 26 173042031616 [2, 3, 7, 13, 23, 1061, 1381, 2309] ⟨p2, p3, p7, p13, p23, p1061, p1381, p2309, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y190033027072 : PassesAt 26 190033027072 :=
  passes_at_of_certificate 26 190033027072 [2, 3, 5, 7, 11, 19, 23, 227, 829, 1181] ⟨p2, p3, p5, p7, p11, p19, p23, p227, p829, p1181, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y191894218749 : PassesAt 26 191894218749 :=
  passes_at_of_certificate 26 191894218749 [2, 3, 5, 13, 43, 113, 269, 419, 116107] ⟨p2, p3, p5, p13, p43, p113, p269, p419, p116107, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y192935403519 : PassesAt 26 192935403519 :=
  passes_at_of_certificate 26 192935403519 [2, 3, 5, 7, 29, 83, 101, 149, 313] ⟨p2, p3, p5, p7, p29, p83, p101, p149, p313, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y192935403520 : PassesAt 26 192935403520 :=
  passes_at_of_certificate 26 192935403520 [2, 3, 5, 7, 29, 83, 101, 149, 313] ⟨p2, p3, p5, p7, p29, p83, p101, p149, p313, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y257016298319 : PassesAt 26 257016298319 :=
  passes_at_of_certificate 26 257016298319 [2, 3, 5, 7, 11, 97, 109, 487, 45433] ⟨p2, p3, p5, p7, p11, p97, p109, p487, p45433, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y289403105280 : PassesAt 26 289403105280 :=
  passes_at_of_certificate 26 289403105280 [2, 3, 5, 43, 83, 101, 149, 313, 617] ⟨p2, p3, p5, p43, p83, p101, p149, p313, p617, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y305175781248 : PassesAt 26 305175781248 :=
  passes_at_of_certificate 26 305175781248 [2, 3, 5, 11, 13, 17, 313, 11489, 1027527883] ⟨p2, p3, p5, p11, p13, p17, p313, p11489, p1027527883, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y422276890623 : PassesAt 26 422276890623 :=
  passes_at_of_certificate 26 422276890623 [2, 3, 5, 7, 83, 109, 571, 1237] ⟨p2, p3, p5, p7, p83, p109, p571, p1237, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y462212890622 : PassesAt 26 462212890622 :=
  passes_at_of_certificate 26 462212890622 [2, 3, 5, 7, 11, 17, 61, 71, 90203] ⟨p2, p3, p5, p7, p11, p17, p61, p71, p90203, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y462212890623 : PassesAt 26 462212890623 :=
  passes_at_of_certificate 26 462212890623 [2, 3, 5, 11, 31, 71, 26863, 90203] ⟨p2, p3, p5, p11, p31, p71, p26863, p90203, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y481272890623 : PassesAt 26 481272890623 :=
  passes_at_of_certificate 26 481272890623 [2, 3, 5, 7, 11, 23, 41, 67, 97, 101] ⟨p2, p3, p5, p7, p11, p23, p41, p67, p97, p101, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y498610169342 : PassesAt 26 498610169342 :=
  passes_at_of_certificate 26 498610169342 [2, 3, 5, 7, 11, 13, 23, 67, 877, 1009] ⟨p2, p3, p5, p7, p11, p13, p23, p67, p877, p1009, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y498610169343 : PassesAt 26 498610169343 :=
  passes_at_of_certificate 26 498610169343 [2, 3, 5, 7, 11, 13, 23, 877, 1009, 8123] ⟨p2, p3, p5, p7, p11, p13, p23, p877, p1009, p8123, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y527872688125 : PassesAt 26 527872688125 :=
  passes_at_of_certificate 26 527872688125 [2, 3, 5, 7, 59, 61, 1151, 3499] ⟨p2, p3, p5, p7, p59, p61, p1151, p3499, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y613852618749 : PassesAt 26 613852618749 :=
  passes_at_of_certificate 26 613852618749 [2, 3, 5, 7, 29, 31, 47, 127, 2131] ⟨p2, p3, p5, p7, p29, p31, p47, p127, p2131, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y618475290622 : PassesAt 26 618475290622 :=
  passes_at_of_certificate 26 618475290622 [2, 3, 5, 7, 786431, 786433] ⟨p2, p3, p5, p7, p786431, p786433, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y618475290623 : PassesAt 26 618475290623 :=
  passes_at_of_certificate 26 618475290623 [2, 3, 5, 41, 41233, 182921] ⟨p2, p3, p5, p41, p41233, p182921, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y618475290624 : PassesAt 26 618475290624 :=
  passes_at_of_certificate 26 618475290624 [2, 3, 5, 41, 41233, 182921] ⟨p2, p3, p5, p41, p41233, p182921, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y793763643390 : PassesAt 26 793763643390 :=
  passes_at_of_certificate 26 793763643390 [2, 3, 5, 7, 17, 29, 37, 73, 1429, 2957] ⟨p2, p3, p5, p7, p17, p29, p37, p73, p1429, p2957, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y793763643391 : PassesAt 26 793763643391 :=
  passes_at_of_certificate 26 793763643391 [2, 3, 7, 17, 29, 37, 73, 1229, 2957] ⟨p2, p3, p7, p17, p29, p37, p73, p1229, p2957, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y793763643392 : PassesAt 26 793763643392 :=
  passes_at_of_certificate 26 793763643392 [2, 3, 5, 7, 29, 1229, 2957, 22073] ⟨p2, p3, p5, p7, p29, p1229, p2957, p22073, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y898105868287 : PassesAt 26 898105868287 :=
  passes_at_of_certificate 26 898105868287 [2, 3, 5, 7, 19, 23, 29, 83, 149, 197] ⟨p2, p3, p5, p7, p19, p23, p29, p83, p149, p197, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y898105868288 : PassesAt 26 898105868288 :=
  passes_at_of_certificate 26 898105868288 [2, 3, 5, 7, 19, 23, 29, 83, 197, 257] ⟨p2, p3, p5, p7, p19, p23, p29, p83, p197, p257, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1007451109375 : PassesAt 26 1007451109375 :=
  passes_at_of_certificate 26 1007451109375 [2, 3, 5, 7, 61, 227, 373, 509, 673] ⟨p2, p3, p5, p7, p61, p227, p373, p509, p673, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1236950581247 : PassesAt 26 1236950581247 :=
  passes_at_of_certificate 26 1236950581247 [2, 3, 5, 17, 19, 206911, 5978177] ⟨p2, p3, p5, p17, p19, p206911, p5978177, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1236950581248 : PassesAt 26 1236950581248 :=
  passes_at_of_certificate 26 1236950581248 [2, 3, 5, 7, 11, 17, 19, 29, 59, 3129611] ⟨p2, p3, p5, p7, p11, p17, p19, p29, p59, p3129611, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1434326171874 : PassesAt 26 1434326171874 :=
  passes_at_of_certificate 26 1434326171874 [2, 3, 5, 13, 47, 683, 106693, 358289] ⟨p2, p3, p5, p13, p47, p683, p106693, p358289, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1434326171875 : PassesAt 26 1434326171875 :=
  passes_at_of_certificate 26 1434326171875 [2, 3, 5, 13, 47, 683, 751, 106693] ⟨p2, p3, p5, p13, p47, p683, p751, p106693, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1500017328125 : PassesAt 26 1500017328125 :=
  passes_at_of_certificate 26 1500017328125 [2, 3, 5, 11, 31, 127, 197, 5437, 17657] ⟨p2, p3, p5, p11, p31, p127, p197, p5437, p17657, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1587527286783 : PassesAt 26 1587527286783 :=
  passes_at_of_certificate 26 1587527286783 [2, 3, 5, 7, 11, 29, 1907, 2593, 2957] ⟨p2, p3, p5, p7, p11, p29, p1907, p2593, p2957, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1587527286784 : PassesAt 26 1587527286784 :=
  passes_at_of_certificate 26 1587527286784 [2, 3, 5, 7, 11, 13, 29, 2593, 2957] ⟨p2, p3, p5, p7, p11, p13, p29, p2593, p2957, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1665412890622 : PassesAt 26 1665412890622 :=
  passes_at_of_certificate 26 1665412890622 [2, 3, 5, 7, 11, 13, 23, 37, 73, 409, 2521] ⟨p2, p3, p5, p7, p11, p13, p23, p37, p73, p409, p2521, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1665412890623 : PassesAt 26 1665412890623 :=
  passes_at_of_certificate 26 1665412890623 [2, 3, 5, 7, 11, 61, 97, 157, 9241] ⟨p2, p3, p5, p7, p11, p61, p97, p157, p9241, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1665412890624 : PassesAt 26 1665412890624 :=
  passes_at_of_certificate 26 1665412890624 [2, 3, 5, 7, 11, 19, 61, 97, 157, 9241] ⟨p2, p3, p5, p7, p11, p19, p61, p97, p157, p9241, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1770361328125 : PassesAt 26 1770361328125 :=
  passes_at_of_certificate 26 1770361328125 [2, 3, 5, 7, 13, 211, 229, 2789, 716563] ⟨p2, p3, p5, p7, p13, p211, p229, p2789, p716563, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1855425871872 : PassesAt 26 1855425871872 :=
  passes_at_of_certificate 26 1855425871872 [2, 3, 5, 7, 1783, 12097, 12289] ⟨p2, p3, p5, p7, p1783, p12097, p12289, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2025459380240 : PassesAt 26 2025459380240 :=
  passes_at_of_certificate 26 2025459380240 [2, 3, 5, 11, 13, 17, 109, 191, 1741, 25318242253] ⟨p2, p3, p5, p11, p13, p17, p109, p191, p1741, p25318242253, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2025459380241 : PassesAt 26 2025459380241 :=
  passes_at_of_certificate 26 2025459380241 [2, 3, 11, 13, 17, 19, 37, 109, 191, 1741] ⟨p2, p3, p11, p13, p17, p19, p37, p109, p191, p1741, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2310658445312 : PassesAt 26 2310658445312 :=
  passes_at_of_certificate 26 2310658445312 [2, 3, 5, 7, 11, 19, 47, 293, 401, 4799] ⟨p2, p3, p5, p7, p11, p19, p47, p293, p401, p4799, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2381290930176 : PassesAt 26 2381290930176 :=
  passes_at_of_certificate 26 2381290930176 [2, 3, 7, 29, 157, 571, 1051, 2957] ⟨p2, p3, p7, p29, p157, p571, p1051, p2957, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2898214453124 : PassesAt 26 2898214453124 :=
  passes_at_of_certificate 26 2898214453124 [2, 3, 5, 7, 17, 19, 23, 71, 683, 15401] ⟨p2, p3, p5, p7, p17, p19, p23, p71, p683, p15401, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3150601781247 : PassesAt 26 3150601781247 :=
  passes_at_of_certificate 26 3150601781247 [2, 3, 5, 7, 11, 13, 17, 229, 3607, 8243] ⟨p2, p3, p5, p7, p11, p13, p17, p229, p3607, p8243, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3330825781247 : PassesAt 26 3330825781247 :=
  passes_at_of_certificate 26 3330825781247 [2, 3, 5, 7, 11, 387587, 3330825781247] ⟨p2, p3, p5, p7, p11, p387587, p3330825781247, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3330825781248 : PassesAt 26 3330825781248 :=
  passes_at_of_certificate 26 3330825781248 [2, 3, 5, 7, 11, 387587, 1110275260417] ⟨p2, p3, p5, p7, p11, p387587, p1110275260417, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3808398671872 : PassesAt 26 3808398671872 :=
  passes_at_of_certificate 26 3808398671872 [2, 3, 5, 7, 23, 47, 67, 79, 257, 1049] ⟨p2, p3, p5, p7, p23, p47, p67, p79, p257, p1049, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3865294218750 : PassesAt 26 3865294218750 :=
  passes_at_of_certificate 26 3865294218750 [2, 3, 5, 7, 11, 19, 41, 907, 65357] ⟨p2, p3, p5, p7, p11, p19, p41, p907, p65357, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3918212890622 : PassesAt 26 3918212890622 :=
  passes_at_of_certificate 26 3918212890622 [2, 3, 5, 11, 23, 41, 97, 1459, 1549] ⟨p2, p3, p5, p11, p23, p41, p97, p1459, p1549, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3918212890623 : PassesAt 26 3918212890623 :=
  passes_at_of_certificate 26 3918212890623 [2, 3, 5, 11, 23, 41, 859, 1459, 1549] ⟨p2, p3, p5, p11, p23, p41, p859, p1459, p1549, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3923019871614 : PassesAt 26 3923019871614 :=
  passes_at_of_certificate 26 3923019871614 [2, 3, 5, 7, 11, 13, 17, 19, 61, 83, 139, 2909] ⟨p2, p3, p5, p7, p11, p13, p17, p19, p61, p83, p139, p2909, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4857090670590 : PassesAt 26 4857090670590 :=
  passes_at_of_certificate 26 4857090670590 [2, 3, 5, 7, 41, 59, 167, 199, 15319] ⟨p2, p3, p5, p7, p41, p59, p167, p199, p15319, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4857090670591 : PassesAt 26 4857090670591 :=
  passes_at_of_certificate 26 4857090670591 [2, 3, 7, 41, 59, 167, 199, 15319] ⟨p2, p3, p7, p41, p59, p167, p199, p15319, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4857090670592 : PassesAt 26 4857090670592 :=
  passes_at_of_certificate 26 4857090670592 [2, 3, 5, 7, 41, 59, 199, 15319, 971418134119] ⟨p2, p3, p5, p7, p41, p59, p199, p15319, p971418134119, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4996238671872 : PassesAt 26 4996238671872 :=
  passes_at_of_certificate 26 4996238671872 [2, 3, 5, 7, 11, 113, 139, 387587, 318089939] ⟨p2, p3, p5, p7, p11, p113, p139, p387587, p318089939, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5648590729618 : PassesAt 26 5648590729618 :=
  passes_at_of_certificate 26 5648590729618 [2, 3, 5, 7, 37, 173, 48012229] ⟨p2, p3, p5, p7, p37, p173, p48012229, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5648590729619 : PassesAt 26 5648590729619 :=
  passes_at_of_certificate 26 5648590729619 [2, 3, 5, 7, 293, 5557, 1734611] ⟨p2, p3, p5, p7, p293, p5557, p1734611, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y5648590729620 : PassesAt 26 5648590729620 :=
  passes_at_of_certificate 26 5648590729620 [2, 3, 5, 7, 17, 293, 5557, 31039] ⟨p2, p3, p5, p7, p17, p293, p5557, p31039, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6113193989373 : PassesAt 26 6113193989373 :=
  passes_at_of_certificate 26 6113193989373 [2, 3, 5, 11, 29, 59, 71, 83, 59921] ⟨p2, p3, p5, p11, p29, p59, p71, p83, p59921, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6256251109375 : PassesAt 26 6256251109375 :=
  passes_at_of_certificate 26 6256251109375 [2, 3, 5, 23, 29, 37, 43, 1120507] ⟨p2, p3, p5, p23, p29, p37, p43, p1120507, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6737830608894 : PassesAt 26 6737830608894 :=
  passes_at_of_certificate 26 6737830608894 [2, 3, 5, 7, 11, 19, 127, 157, 401, 1171] ⟨p2, p3, p5, p7, p11, p19, p127, p157, p401, p1171, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6737830608895 : PassesAt 26 6737830608895 :=
  passes_at_of_certificate 26 6737830608895 [2, 3, 5, 17, 157, 401, 461, 1171, 1279] ⟨p2, p3, p5, p17, p157, p401, p461, p1171, p1279, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6737830608896 : PassesAt 26 6737830608896 :=
  passes_at_of_certificate 26 6737830608896 [2, 3, 13, 17, 157, 251, 401, 461, 739] ⟨p2, p3, p13, p17, p157, p251, p401, p461, p739, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y7156425781248 : PassesAt 26 7156425781248 :=
  passes_at_of_certificate 26 7156425781248 [2, 3, 5, 53, 89, 173, 251, 5009] ⟨p2, p3, p5, p53, p89, p173, p251, p5009, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y8176513671872 : PassesAt 26 8176513671872 :=
  passes_at_of_certificate 26 8176513671872 [2, 3, 5, 7, 13, 29, 73, 107, 139, 313] ⟨p2, p3, p5, p7, p13, p29, p73, p107, p139, p313, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9208409882622 : PassesAt 26 9208409882622 :=
  passes_at_of_certificate 26 9208409882622 [2, 3, 5, 7, 17, 19, 53, 67, 83, 157, 15739069] ⟨p2, p3, p5, p7, p17, p19, p53, p67, p83, p157, p15739069, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9208409882623 : PassesAt 26 9208409882623 :=
  passes_at_of_certificate 26 9208409882623 [2, 3, 5, 7, 19, 53, 67, 83, 283, 19853] ⟨p2, p3, p5, p7, p19, p53, p67, p83, p283, p19853, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9208409882624 : PassesAt 26 9208409882624 :=
  passes_at_of_certificate 26 9208409882624 [2, 3, 5, 29, 67, 79, 283, 19853, 819487] ⟨p2, p3, p5, p29, p67, p79, p283, p19853, p819487, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9320174703872 : PassesAt 26 9320174703872 :=
  passes_at_of_certificate 26 9320174703872 [2, 3, 5, 7, 11, 17, 23, 1667, 96137] ⟨p2, p3, p5, p7, p11, p17, p23, p1667, p96137, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9714181341183 : PassesAt 26 9714181341183 :=
  passes_at_of_certificate 26 9714181341183 [2, 3, 5, 7, 11, 41, 43, 59, 199, 941] ⟨p2, p3, p5, p7, p11, p41, p43, p59, p199, p941, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9714181341184 : PassesAt 26 9714181341184 :=
  passes_at_of_certificate 26 9714181341184 [2, 3, 5, 7, 41, 59, 199, 941, 15319] ⟨p2, p3, p5, p7, p41, p59, p199, p941, p15319, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9918212890622 : PassesAt 26 9918212890622 :=
  passes_at_of_certificate 26 9918212890622 [2, 3, 5, 13, 29, 457, 5939, 10847] ⟨p2, p3, p5, p13, p29, p457, p5939, p10847, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9918212890623 : PassesAt 26 9918212890623 :=
  passes_at_of_certificate 26 9918212890623 [2, 3, 5, 13, 29, 5939, 114311, 4820287] ⟨p2, p3, p5, p13, p29, p5939, p114311, p4820287, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y9918212890624 : PassesAt 26 9918212890624 :=
  passes_at_of_certificate 26 9918212890624 [2, 3, 5, 13, 29, 151, 114311, 4820287] ⟨p2, p3, p5, p13, p29, p151, p114311, p4820287, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y10423921328125 : PassesAt 26 10423921328125 :=
  passes_at_of_certificate 26 10423921328125 [2, 3, 5, 7, 11, 17, 89, 151, 263, 283] ⟨p2, p3, p5, p7, p11, p17, p89, p151, p263, p283, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y11281787109375 : PassesAt 26 11281787109375 :=
  passes_at_of_certificate 26 11281787109375 [2, 3, 5, 7, 193, 557, 787, 4903] ⟨p2, p3, p5, p7, p193, p557, p787, p4903, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y11297181459239 : PassesAt 26 11297181459239 :=
  passes_at_of_certificate 26 11297181459239 [2, 3, 5, 7, 13, 41, 98887, 2786423] ⟨p2, p3, p5, p7, p13, p41, p98887, p2786423, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y11297181459240 : PassesAt 26 11297181459240 :=
  passes_at_of_certificate 26 11297181459240 [2, 3, 5, 7, 41, 10487, 98887, 2786423] ⟨p2, p3, p5, p7, p41, p10487, p98887, p2786423, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12886238384128 : PassesAt 26 12886238384128 :=
  passes_at_of_certificate 26 12886238384128 [2, 3, 5, 7, 11, 19, 59, 149, 211, 4327] ⟨p2, p3, p5, p7, p11, p19, p59, p149, p211, p4327, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y12991758678125 : PassesAt 26 12991758678125 :=
  passes_at_of_certificate 26 12991758678125 [2, 3, 5, 19, 23, 31, 1367, 1597, 3041231] ⟨p2, p3, p5, p19, p23, p31, p1367, p1597, p3041231, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y13475661217791 : PassesAt 26 13475661217791 :=
  passes_at_of_certificate 26 13475661217791 [2, 3, 23, 31, 71, 157, 401, 1171, 1279] ⟨p2, p3, p23, p31, p71, p157, p401, p1171, p1279, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y13475661217792 : PassesAt 26 13475661217792 :=
  passes_at_of_certificate 26 13475661217792 [2, 3, 5, 7, 101, 157, 401, 1171, 1279] ⟨p2, p3, p5, p7, p101, p157, p401, p1171, p1279, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y14571272011776 : PassesAt 26 14571272011776 :=
  passes_at_of_certificate 26 14571272011776 [2, 3, 7, 13, 31, 41, 59, 137, 199, 521] ⟨p2, p3, p7, p13, p31, p41, p59, p137, p199, p521, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y15707923999999 : PassesAt 26 15707923999999 :=
  passes_at_of_certificate 26 15707923999999 [2, 3, 5, 7, 11, 13, 41, 59, 101, 659, 3217] ⟨p2, p3, p5, p7, p11, p13, p41, p59, p101, p659, p3217, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y16945772188860 : PassesAt 26 16945772188860 :=
  passes_at_of_certificate 26 16945772188860 [2, 3, 5, 7, 11, 101, 257, 263, 2423, 112831] ⟨p2, p3, p5, p7, p11, p101, p257, p263, p2423, p112831, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y18416819765247 : PassesAt 26 18416819765247 :=
  passes_at_of_certificate 26 18416819765247 [2, 3, 5, 67, 761, 2011, 12034219] ⟨p2, p3, p5, p67, p761, p2011, p12034219, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y18416819765248 : PassesAt 26 18416819765248 :=
  passes_at_of_certificate 26 18416819765248 [2, 3, 5, 67, 101, 761, 2011, 12034219] ⟨p2, p3, p5, p67, p101, p761, p2011, p12034219, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y19836425781247 : PassesAt 26 19836425781247 :=
  passes_at_of_certificate 26 19836425781247 [2, 3, 5, 7, 11, 13, 29, 47, 79, 193, 229] ⟨p2, p3, p5, p7, p11, p13, p29, p47, p79, p193, p229, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y19836425781248 : PassesAt 26 19836425781248 :=
  passes_at_of_certificate 26 19836425781248 [2, 3, 5, 7, 11, 13, 23, 29, 31, 47, 79, 193] ⟨p2, p3, p5, p7, p11, p13, p23, p29, p31, p47, p79, p193, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y20213491826688 : PassesAt 26 20213491826688 :=
  passes_at_of_certificate 26 20213491826688 [2, 3, 5, 7, 29, 103, 157, 193, 257, 401] ⟨p2, p3, p5, p7, p29, p103, p157, p193, p257, p401, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y20245361328125 : PassesAt 26 20245361328125 :=
  passes_at_of_certificate 26 20245361328125 [2, 3, 5, 11, 13, 31, 41, 107, 1129, 73079] ⟨p2, p3, p5, p11, p13, p31, p41, p107, p1129, p73079, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y21054825639728 : PassesAt 26 21054825639728 :=
  passes_at_of_certificate 26 21054825639728 [2, 3, 5, 7, 13, 53, 103, 487, 209621] ⟨p2, p3, p5, p7, p13, p53, p103, p487, p209621, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y22163574218749 : PassesAt 26 22163574218749 :=
  passes_at_of_certificate 26 22163574218749 [2, 3, 5, 7, 19, 859, 1597, 2389, 14741] ⟨p2, p3, p5, p7, p19, p859, p1597, p2389, p14741, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y22163574218750 : PassesAt 26 22163574218750 :=
  passes_at_of_certificate 26 22163574218750 [2, 3, 5, 7, 11, 19, 29, 859, 1597, 2389] ⟨p2, p3, p5, p7, p11, p19, p29, p859, p1597, p2389, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y27625229647872 : PassesAt 26 27625229647872 :=
  passes_at_of_certificate 26 27625229647872 [2, 3, 5, 11, 13, 31, 67, 146681, 1317031] ⟨p2, p3, p5, p11, p13, p31, p67, p146681, p1317031, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y27799801630334 : PassesAt 26 27799801630334 :=
  passes_at_of_certificate 26 27799801630334 [2, 3, 5, 7, 11, 31, 43, 47, 181, 349, 30307] ⟨p2, p3, p5, p7, p11, p31, p43, p47, p181, p349, p30307, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y27799801630335 : PassesAt 26 27799801630335 :=
  passes_at_of_certificate 26 27799801630335 [2, 3, 5, 7, 11, 23, 29, 31, 43, 47, 181, 349] ⟨p2, p3, p5, p7, p11, p23, p29, p31, p43, p47, p181, p349, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y28933440000000 : PassesAt 26 28933440000000 :=
  passes_at_of_certificate 26 28933440000000 [2, 3, 5, 7, 11, 19, 23, 47, 683, 1877, 30139] ⟨p2, p3, p5, p7, p11, p19, p23, p47, p683, p1877, p30139, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y29144287109374 : PassesAt 26 29144287109374 :=
  passes_at_of_certificate 26 29144287109374 [2, 3, 5, 11, 23, 191, 461, 823, 1707767] ⟨p2, p3, p5, p11, p23, p191, p461, p823, p1707767, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y29144287109375 : PassesAt 26 29144287109375 :=
  passes_at_of_certificate 26 29144287109375 [2, 3, 5, 7, 11, 19, 23, 191, 823, 16103] ⟨p2, p3, p5, p7, p11, p19, p23, p191, p823, p16103, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y29754638671872 : PassesAt 26 29754638671872 :=
  passes_at_of_certificate 26 29754638671872 [2, 3, 5, 13, 29, 61, 4409, 4729, 41748943] ⟨p2, p3, p5, p13, p29, p61, p4409, p4729, p41748943, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1092914558009341 : PassesAt 26 1092914558009341 :=
  passes_at_of_certificate 26 1092914558009341 [2, 3, 7, 19, 31, 67, 71, 83, 103, 241, 58391] ⟨p2, p3, p7, p19, p31, p67, p71, p83, p103, p241, p58391, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1092914558009342 : PassesAt 26 1092914558009342 :=
  passes_at_of_certificate 26 1092914558009342 [2, 3, 5, 7, 19, 31, 67, 71, 83, 241, 35591] ⟨p2, p3, p5, p7, p19, p31, p67, p71, p83, p241, p35591, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y1092914558009343 : PassesAt 26 1092914558009343 :=
  passes_at_of_certificate 26 1092914558009343 [2, 3, 5, 7, 19, 29, 67, 71, 83, 35591, 58391] ⟨p2, p3, p5, p7, p19, p29, p67, p71, p83, p35591, p58391, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2185829116018685 : PassesAt 26 2185829116018685 :=
  passes_at_of_certificate 26 2185829116018685 [2, 3, 5, 7, 19, 67, 71, 83, 3529, 8093] ⟨p2, p3, p5, p7, p19, p67, p71, p83, p3529, p8093, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2185829116018686 : PassesAt 26 2185829116018686 :=
  passes_at_of_certificate 26 2185829116018686 [2, 3, 7, 17, 19, 67, 71, 83, 251, 911, 1213] ⟨p2, p3, p7, p17, p19, p67, p71, p83, p251, p911, p1213, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2280241934368765 : PassesAt 26 2280241934368765 :=
  passes_at_of_certificate 26 2280241934368765 [2, 3, 5, 37, 53, 79, 457, 503, 643, 1667] ⟨p2, p3, p5, p37, p53, p79, p457, p503, p643, p1667, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2280241934368766 : PassesAt 26 2280241934368766 :=
  passes_at_of_certificate 26 2280241934368766 [2, 3, 7, 53, 457, 643, 1667, 7867, 163063] ⟨p2, p3, p7, p53, p457, p643, p1667, p7867, p163063, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y2280241934368767 : PassesAt 26 2280241934368767 :=
  passes_at_of_certificate 26 2280241934368767 [2, 3, 5, 7, 19, 53, 457, 1667, 7867, 163063] ⟨p2, p3, p5, p7, p19, p53, p457, p1667, p7867, p163063, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y3278743674028029 : PassesAt 26 3278743674028029 :=
  passes_at_of_certificate 26 3278743674028029 [2, 3, 5, 7, 11, 13, 19, 67, 71, 83, 2267, 13841] ⟨p2, p3, p5, p7, p11, p13, p19, p67, p71, p83, p2267, p13841, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4560483868737533 : PassesAt 26 4560483868737533 :=
  passes_at_of_certificate 26 4560483868737533 [2, 3, 5, 11, 43, 53, 457, 1543, 1667, 11369] ⟨p2, p3, p5, p11, p43, p53, p457, p1543, p1667, p11369, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y4560483868737534 : PassesAt 26 4560483868737534 :=
  passes_at_of_certificate 26 4560483868737534 [2, 3, 5, 13, 17, 43, 53, 457, 1667, 21713] ⟨p2, p3, p5, p13, p17, p43, p53, p457, p1667, p21713, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y6840725803106301 : PassesAt 26 6840725803106301 :=
  passes_at_of_certificate 26 6840725803106301 [2, 3, 29, 53, 373, 433, 457, 1667, 5023] ⟨p2, p3, p29, p53, p373, p433, p457, p1667, p5023, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y11080534587342846 : PassesAt 26 11080534587342846 :=
  passes_at_of_certificate 26 11080534587342846 [2, 3, 11, 17, 61, 283, 383, 421, 2999, 37747] ⟨p2, p3, p11, p17, p61, p283, p383, p421, p2999, p37747, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y11080534587342847 : PassesAt 26 11080534587342847 :=
  passes_at_of_certificate 26 11080534587342847 [2, 3, 5, 7, 11, 61, 107, 283, 383, 421, 2293] ⟨p2, p3, p5, p7, p11, p61, p107, p283, p383, p421, p2293, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y11080534587342848 : PassesAt 26 11080534587342848 :=
  passes_at_of_certificate 26 11080534587342848 [2, 3, 5, 7, 37, 107, 383, 421, 2293, 2999] ⟨p2, p3, p5, p7, p37, p107, p383, p421, p2293, p2999, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y22161069174685695 : PassesAt 26 22161069174685695 :=
  passes_at_of_certificate 26 22161069174685695 [2, 3, 5, 19, 23, 29, 79, 383, 421, 547, 1087] ⟨p2, p3, p5, p19, p23, p29, p79, p383, p421, p547, p1087, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y22161069174685696 : PassesAt 26 22161069174685696 :=
  passes_at_of_certificate 26 22161069174685696 [2, 3, 19, 29, 383, 421, 2791, 2999, 85831] ⟨p2, p3, p19, p29, p383, p421, p2791, p2999, p85831, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem y33241603762028544 : PassesAt 26 33241603762028544 :=
  passes_at_of_certificate 26 33241603762028544 [2, 3, 5, 13, 43, 383, 421, 2999, 65983] ⟨p2, p3, p5, p13, p43, p383, p421, p2999, p65983, trivial⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Starts taken from the second column of the witness table. -/
def starts : List ℕ :=
  [125, 4372, 4373, 4374, 13122,
   156247, 156248, 483325, 483326, 483327,
   688125, 688126, 688127, 966653, 966654,
   1071872, 1376253, 1376254, 1449981, 5471872,
   6436340, 6436341, 8168445, 9764864, 12890623,
   12890624, 17432574, 17432575, 17432576, 17764998,
   17764999, 20709375, 24505335, 25781247, 34865151,
   34865152, 36315133, 36315134, 36315135, 43046718,
   43046719, 43046720, 52297728, 72630269, 72630270,
   86093439, 86093440, 108945405, 129140160, 132890622,
   132890623, 132890624, 134217726, 134217727, 134217728,
   184549373, 184549374, 189999997, 189999998, 189999999,
   214358878, 214358879, 265781247, 265781248, 268435455,
   268435456, 301327045, 301327046, 301327047, 379999997,
   379999998, 398671872, 402653184, 537109375, 569999997,
   602654093, 602654094, 903981141, 1487503357, 1487503358,
   1487503359, 2050781247, 2711943421, 2711943422, 2711943423,
   2975006717, 2975006718, 4462510077, 4638671872, 5403265622,
   5403265623, 5423886845, 5423886846, 7340031997, 7340031998,
   8135830269, 8589934592, 11811160064, 12847153149, 12884901885,
   12884901886, 12884901887, 13225781247, 17024127232, 21340618749,
   21750594171, 21750594172, 21750594173, 23715887104, 25769803773,
   25769803774, 26910654461, 26910654462, 30574218750, 34447818750,
   50365234374, 50755272702, 50755272703, 50755272704, 64426592430,
   65251782519, 74147954685, 81787109373, 81787109374, 81787109375,
   83740234373, 83740234374, 96467701758, 96467701759, 96467701760,
   101510545407, 101510545408, 150907109373, 152265818112, 163574218749,
   163574218750, 173042031615, 173042031616, 190033027072, 191894218749,
   192935403519, 192935403520, 257016298319, 289403105280, 305175781248,
   422276890623, 462212890622, 462212890623, 481272890623, 498610169342,
   498610169343, 527872688125, 613852618749, 618475290622, 618475290623,
   618475290624, 793763643390, 793763643391, 793763643392, 898105868287,
   898105868288, 1007451109375, 1236950581247, 1236950581248, 1434326171874,
   1434326171875, 1500017328125, 1587527286783, 1587527286784, 1665412890622,
   1665412890623, 1665412890624, 1770361328125, 1855425871872, 2025459380240,
   2025459380241, 2310658445312, 2381290930176, 2898214453124, 3150601781247,
   3330825781247, 3330825781248, 3808398671872, 3865294218750, 3918212890622,
   3918212890623, 3923019871614, 4857090670590, 4857090670591, 4857090670592,
   4996238671872, 5648590729618, 5648590729619, 5648590729620, 6113193989373,
   6256251109375, 6737830608894, 6737830608895, 6737830608896, 7156425781248,
   8176513671872, 9208409882622, 9208409882623, 9208409882624, 9320174703872,
   9714181341183, 9714181341184, 9918212890622, 9918212890623, 9918212890624,
   10423921328125, 11281787109375, 11297181459239, 11297181459240, 12886238384128,
   12991758678125, 13475661217791, 13475661217792, 14571272011776, 15707923999999,
   16945772188860, 18416819765247, 18416819765248, 19836425781247, 19836425781248,
   20213491826688, 20245361328125, 21054825639728, 22163574218749, 22163574218750,
   27625229647872, 27799801630334, 27799801630335, 28933440000000, 29144287109374,
   29144287109375, 29754638671872, 1092914558009341, 1092914558009342, 1092914558009343,
   2185829116018685, 2185829116018686, 2280241934368765, 2280241934368766, 2280241934368767,
   3278743674028029, 4560483868737533, 4560483868737534, 6840725803106301, 11080534587342846,
   11080534587342847, 11080534587342848, 22161069174685695, 22161069174685696, 33241603762028544]

theorem starts_length : starts.length = 255 := by decide +kernel
theorem starts_nodup : starts.Nodup := by decide +kernel

private theorem prepend {a : ℕ} {l : List ℕ} (ha : PassesAt 26 a) (hl : ∀ y ∈ l, PassesAt 26 y) :
    ∀ y ∈ a :: l, PassesAt 26 y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact ha
  · exact hl y h

theorem all_pass_26 : ∀ y ∈ starts, PassesAt 26 y := by
  unfold starts
  refine prepend y125 ?_
  refine prepend y4372 ?_
  refine prepend y4373 ?_
  refine prepend y4374 ?_
  refine prepend y13122 ?_
  refine prepend y156247 ?_
  refine prepend y156248 ?_
  refine prepend y483325 ?_
  refine prepend y483326 ?_
  refine prepend y483327 ?_
  refine prepend y688125 ?_
  refine prepend y688126 ?_
  refine prepend y688127 ?_
  refine prepend y966653 ?_
  refine prepend y966654 ?_
  refine prepend y1071872 ?_
  refine prepend y1376253 ?_
  refine prepend y1376254 ?_
  refine prepend y1449981 ?_
  refine prepend y5471872 ?_
  refine prepend y6436340 ?_
  refine prepend y6436341 ?_
  refine prepend y8168445 ?_
  refine prepend y9764864 ?_
  refine prepend y12890623 ?_
  refine prepend y12890624 ?_
  refine prepend y17432574 ?_
  refine prepend y17432575 ?_
  refine prepend y17432576 ?_
  refine prepend y17764998 ?_
  refine prepend y17764999 ?_
  refine prepend y20709375 ?_
  refine prepend y24505335 ?_
  refine prepend y25781247 ?_
  refine prepend y34865151 ?_
  refine prepend y34865152 ?_
  refine prepend y36315133 ?_
  refine prepend y36315134 ?_
  refine prepend y36315135 ?_
  refine prepend y43046718 ?_
  refine prepend y43046719 ?_
  refine prepend y43046720 ?_
  refine prepend y52297728 ?_
  refine prepend y72630269 ?_
  refine prepend y72630270 ?_
  refine prepend y86093439 ?_
  refine prepend y86093440 ?_
  refine prepend y108945405 ?_
  refine prepend y129140160 ?_
  refine prepend y132890622 ?_
  refine prepend y132890623 ?_
  refine prepend y132890624 ?_
  refine prepend y134217726 ?_
  refine prepend y134217727 ?_
  refine prepend y134217728 ?_
  refine prepend y184549373 ?_
  refine prepend y184549374 ?_
  refine prepend y189999997 ?_
  refine prepend y189999998 ?_
  refine prepend y189999999 ?_
  refine prepend y214358878 ?_
  refine prepend y214358879 ?_
  refine prepend y265781247 ?_
  refine prepend y265781248 ?_
  refine prepend y268435455 ?_
  refine prepend y268435456 ?_
  refine prepend y301327045 ?_
  refine prepend y301327046 ?_
  refine prepend y301327047 ?_
  refine prepend y379999997 ?_
  refine prepend y379999998 ?_
  refine prepend y398671872 ?_
  refine prepend y402653184 ?_
  refine prepend y537109375 ?_
  refine prepend y569999997 ?_
  refine prepend y602654093 ?_
  refine prepend y602654094 ?_
  refine prepend y903981141 ?_
  refine prepend y1487503357 ?_
  refine prepend y1487503358 ?_
  refine prepend y1487503359 ?_
  refine prepend y2050781247 ?_
  refine prepend y2711943421 ?_
  refine prepend y2711943422 ?_
  refine prepend y2711943423 ?_
  refine prepend y2975006717 ?_
  refine prepend y2975006718 ?_
  refine prepend y4462510077 ?_
  refine prepend y4638671872 ?_
  refine prepend y5403265622 ?_
  refine prepend y5403265623 ?_
  refine prepend y5423886845 ?_
  refine prepend y5423886846 ?_
  refine prepend y7340031997 ?_
  refine prepend y7340031998 ?_
  refine prepend y8135830269 ?_
  refine prepend y8589934592 ?_
  refine prepend y11811160064 ?_
  refine prepend y12847153149 ?_
  refine prepend y12884901885 ?_
  refine prepend y12884901886 ?_
  refine prepend y12884901887 ?_
  refine prepend y13225781247 ?_
  refine prepend y17024127232 ?_
  refine prepend y21340618749 ?_
  refine prepend y21750594171 ?_
  refine prepend y21750594172 ?_
  refine prepend y21750594173 ?_
  refine prepend y23715887104 ?_
  refine prepend y25769803773 ?_
  refine prepend y25769803774 ?_
  refine prepend y26910654461 ?_
  refine prepend y26910654462 ?_
  refine prepend y30574218750 ?_
  refine prepend y34447818750 ?_
  refine prepend y50365234374 ?_
  refine prepend y50755272702 ?_
  refine prepend y50755272703 ?_
  refine prepend y50755272704 ?_
  refine prepend y64426592430 ?_
  refine prepend y65251782519 ?_
  refine prepend y74147954685 ?_
  refine prepend y81787109373 ?_
  refine prepend y81787109374 ?_
  refine prepend y81787109375 ?_
  refine prepend y83740234373 ?_
  refine prepend y83740234374 ?_
  refine prepend y96467701758 ?_
  refine prepend y96467701759 ?_
  refine prepend y96467701760 ?_
  refine prepend y101510545407 ?_
  refine prepend y101510545408 ?_
  refine prepend y150907109373 ?_
  refine prepend y152265818112 ?_
  refine prepend y163574218749 ?_
  refine prepend y163574218750 ?_
  refine prepend y173042031615 ?_
  refine prepend y173042031616 ?_
  refine prepend y190033027072 ?_
  refine prepend y191894218749 ?_
  refine prepend y192935403519 ?_
  refine prepend y192935403520 ?_
  refine prepend y257016298319 ?_
  refine prepend y289403105280 ?_
  refine prepend y305175781248 ?_
  refine prepend y422276890623 ?_
  refine prepend y462212890622 ?_
  refine prepend y462212890623 ?_
  refine prepend y481272890623 ?_
  refine prepend y498610169342 ?_
  refine prepend y498610169343 ?_
  refine prepend y527872688125 ?_
  refine prepend y613852618749 ?_
  refine prepend y618475290622 ?_
  refine prepend y618475290623 ?_
  refine prepend y618475290624 ?_
  refine prepend y793763643390 ?_
  refine prepend y793763643391 ?_
  refine prepend y793763643392 ?_
  refine prepend y898105868287 ?_
  refine prepend y898105868288 ?_
  refine prepend y1007451109375 ?_
  refine prepend y1236950581247 ?_
  refine prepend y1236950581248 ?_
  refine prepend y1434326171874 ?_
  refine prepend y1434326171875 ?_
  refine prepend y1500017328125 ?_
  refine prepend y1587527286783 ?_
  refine prepend y1587527286784 ?_
  refine prepend y1665412890622 ?_
  refine prepend y1665412890623 ?_
  refine prepend y1665412890624 ?_
  refine prepend y1770361328125 ?_
  refine prepend y1855425871872 ?_
  refine prepend y2025459380240 ?_
  refine prepend y2025459380241 ?_
  refine prepend y2310658445312 ?_
  refine prepend y2381290930176 ?_
  refine prepend y2898214453124 ?_
  refine prepend y3150601781247 ?_
  refine prepend y3330825781247 ?_
  refine prepend y3330825781248 ?_
  refine prepend y3808398671872 ?_
  refine prepend y3865294218750 ?_
  refine prepend y3918212890622 ?_
  refine prepend y3918212890623 ?_
  refine prepend y3923019871614 ?_
  refine prepend y4857090670590 ?_
  refine prepend y4857090670591 ?_
  refine prepend y4857090670592 ?_
  refine prepend y4996238671872 ?_
  refine prepend y5648590729618 ?_
  refine prepend y5648590729619 ?_
  refine prepend y5648590729620 ?_
  refine prepend y6113193989373 ?_
  refine prepend y6256251109375 ?_
  refine prepend y6737830608894 ?_
  refine prepend y6737830608895 ?_
  refine prepend y6737830608896 ?_
  refine prepend y7156425781248 ?_
  refine prepend y8176513671872 ?_
  refine prepend y9208409882622 ?_
  refine prepend y9208409882623 ?_
  refine prepend y9208409882624 ?_
  refine prepend y9320174703872 ?_
  refine prepend y9714181341183 ?_
  refine prepend y9714181341184 ?_
  refine prepend y9918212890622 ?_
  refine prepend y9918212890623 ?_
  refine prepend y9918212890624 ?_
  refine prepend y10423921328125 ?_
  refine prepend y11281787109375 ?_
  refine prepend y11297181459239 ?_
  refine prepend y11297181459240 ?_
  refine prepend y12886238384128 ?_
  refine prepend y12991758678125 ?_
  refine prepend y13475661217791 ?_
  refine prepend y13475661217792 ?_
  refine prepend y14571272011776 ?_
  refine prepend y15707923999999 ?_
  refine prepend y16945772188860 ?_
  refine prepend y18416819765247 ?_
  refine prepend y18416819765248 ?_
  refine prepend y19836425781247 ?_
  refine prepend y19836425781248 ?_
  refine prepend y20213491826688 ?_
  refine prepend y20245361328125 ?_
  refine prepend y21054825639728 ?_
  refine prepend y22163574218749 ?_
  refine prepend y22163574218750 ?_
  refine prepend y27625229647872 ?_
  refine prepend y27799801630334 ?_
  refine prepend y27799801630335 ?_
  refine prepend y28933440000000 ?_
  refine prepend y29144287109374 ?_
  refine prepend y29144287109375 ?_
  refine prepend y29754638671872 ?_
  refine prepend y1092914558009341 ?_
  refine prepend y1092914558009342 ?_
  refine prepend y1092914558009343 ?_
  refine prepend y2185829116018685 ?_
  refine prepend y2185829116018686 ?_
  refine prepend y2280241934368765 ?_
  refine prepend y2280241934368766 ?_
  refine prepend y2280241934368767 ?_
  refine prepend y3278743674028029 ?_
  refine prepend y4560483868737533 ?_
  refine prepend y4560483868737534 ?_
  refine prepend y6840725803106301 ?_
  refine prepend y11080534587342846 ?_
  refine prepend y11080534587342847 ?_
  refine prepend y11080534587342848 ?_
  refine prepend y22161069174685695 ?_
  refine prepend y22161069174685696 ?_
  refine prepend y33241603762028544 ?_
  simp

theorem all_pass_811 : ∀ y ∈ starts, PassesAt 811 y :=
  fun y hy => (all_pass_26 y hy).mono (by decide : 26 ≤ 811)

theorem radical_bound_811 {y : ℕ} (hy : y ∈ starts) : y ^ 812 < blockRad y ^ 811 :=
  (all_pass_811 y hy).2

theorem all_pass : ∀ y ∈ starts, Passes y :=
  fun y hy => (all_pass_811 y hy).mono (by decide : 811 ≤ 1000)

theorem radical_bound {y : ℕ} (hy : y ∈ starts) : y ^ 1001 < blockRad y ^ 1000 :=
  (all_pass y hy).2

theorem separates_listed {x y : ℕ} (hy : y ∈ starts) (hx : 0 < x) (hlt : x < y) :
    ∃ i < 4, ∃ p ∈ (y + i).primeFactors, p ∉ (x + i).primeFactors :=
  (all_pass y hy).distinguishes hx hlt

end ErdosWoods.Comparison.Four
