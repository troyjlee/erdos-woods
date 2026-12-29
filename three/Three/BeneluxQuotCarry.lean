import Three.BeneluxEndpointFive

/-!
# The second remainder for an endpoint sixth power

Use h = 1 for the left endpoint and h = −1 for the right, so that
the endpoint is X−h, where X is the smaller center. Write P=X(X+h).
For the putative cofactor B, reduce 4(X−h)⁵ = (2+sP)·2B modulo P.
This gives 2B = 62X−2h+tP. A second reduction gives a small product
k·t and the quadratic identity used below.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing

private def test (h t k : ℤ) : Bool :=
  let a := 248-k*t
  let b := 1744*h+62*k+92*t+h*k*t
  let c := 56+2*h*k+2*t^2+104*h*t
  (List.range (c.natAbs / (47*t).toNat + 1)).all fun n =>
    let z : ℤ := n
    decide ((z ≠ 0 ∨ c = 0) →
      4*c.natAbs ≥ (218*t+28*h+k)*z →
      a*c ≠ z*(b-z) ∧ a*c ≠ -z*(b+z))

private def row (t : ℕ) : Bool :=
  (List.range (300 / t)).all fun i => test 1 t (i+1 : ℕ) && test (-1) t (i+1 : ℕ)

private theorem positive_test : (List.range 300).all (fun i => row (i+1)) = true := by
  decide +kernel

private def testNeg (X h n : ℤ) : Bool :=
  let P := X*(X+h)
  let B := 62*X - 2*h - n*P
  let M := 4*(X-h)^5 - 2*B
  decide (2 < B → B ≠ 2*(X-h) → 218*P*B ≤ M → ¬P*B ∣ M)

private theorem negative_test :
    (List.range 61).all (fun i =>
      (List.range 32).all fun j =>
        testNeg (i+3 : ℕ) 1 (j+1 : ℕ) && testNeg (i+3 : ℕ) (-1) (j+1 : ℕ)) = true := by
  decide +kernel

private theorem impossible {X h t k : ℤ}
    (sign : h=1 ∨ h= -1) (pt : 0 < t) (pk : 0 < k) (cap : k*t ≤ 300)
    (large : 218*t+28*h+k ≤ 4*X)
    (eq : (248-k*t)*X^2 + (56+2*h*k+2*t^2+104*h*t) =
      (1744*h+62*k+92*t+h*k*t)*X) : False := by
  have tc : t ≤ 300 := le_trans (by nlinarith) cap
  have r := List.all_eq_true.mp positive_test (t.toNat-1)
    (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t.toNat),row] at r
  have kt : k.toNat ≤ 300 / t.toNat := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have ht : (k.toNat:ℤ)*t.toNat ≤ 300 := by
      rw [Int.toNat_of_nonneg pk.le,Int.toNat_of_nonneg pt.le]
      exact cap
    exact_mod_cast ht
  have pair := List.all_eq_true.mp r (k.toNat-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k.toNat),Bool.and_eq_true,
      Int.toNat_of_nonneg pk.le,Int.toNat_of_nonneg pt.le] at pair
  have hit : test h t k = true := by rcases sign with rfl|rfl; exact pair.1;exact pair.2
  let a := 248-k*t
  let b := 1744*h+62*k+92*t+h*k*t
  let c := 56+2*h*k+2*t^2+104*h*t
  let u := b-a*X
  change a*X^2+c=b*X at eq
  have xc : c = u*X := by dsimp only [u];linarith only [eq]
  have ac : a*c=u*(b-u) := by rw [xc];dsimp only [u];ring
  have tx : 47*t ≤ X := by omega
  have abs : (c.natAbs:ℤ) = u.natAbs*X := by
    rw [xc,Int.natAbs_mul,Nat.cast_mul,Int.natCast_natAbs,Int.natCast_natAbs,
        abs_of_nonneg (show 0 ≤ X by omega)]
  have bound : u.natAbs ≤ c.natAbs / (47*t).toNat := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have e : (u.natAbs:ℤ)*(47*t).toNat ≤ c.natAbs := by
      rw [abs, Int.toNat_of_nonneg (by omega)]
      exact mul_le_mul_of_nonneg_left tx (by omega)
    exact_mod_cast e
  unfold test at hit
  have res := of_decide_eq_true (List.all_eq_true.mp hit u.natAbs (List.mem_range.mpr (Nat.lt_succ_of_le bound)))
  have sz : (218*t+28*h+k)*(u.natAbs:ℤ) ≤ 4*(c.natAbs:ℤ) := by
    rw [abs]
    linarith only [mul_le_mul_of_nonneg_right large (by omega : (0:ℤ) ≤ u.natAbs)]
  have v := res (by by_cases hu : u=0; exact .inr (by change c = 0; rw [xc,hu,zero_mul]);left;omega) sz
  change a*c ≠ (u.natAbs:ℤ)*(b-u.natAbs) ∧
    a*c ≠ -(u.natAbs:ℤ)*(b+u.natAbs) at v
  rcases le_or_gt 0 u with hu|hu
  · apply v.1
    rwa [Int.natCast_natAbs,abs_of_nonneg hu]
  apply v.2
  simpa [Int.natCast_natAbs,abs_of_neg hu,sub_eq_add_neg] using ac

private theorem neg {X h t s B : ℤ} (lo : 3 ≤ X) (sign : h=1 ∨ h= -1)
    (st : 218 ≤ s) (pos : 1 < B) (ne : B ≠ X-h)
    (eq : 4*(X-h)^5=(2+s*(X*(X+h)))*(2*B))
    (carry : 2*B=62*X-2*h+t*(X*(X+h))) (nt : t<0) : False := by
  have p : 0 < X*(X+h) := mul_pos (by omega) (by omega)
  have cap : X ≤ 63 := by
    have e := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) p.le
    by_contra! f
    rcases sign with rfl|rfl <;> nlinarith
  have nb : -t ≤ 32 := by
    by_contra! f
    have e := mul_le_mul_of_nonneg_right (show t ≤ -33 by omega) p.le
    rcases sign with rfl|rfl <;> nlinarith
  have ub := List.all_eq_true.mp negative_test (X.toNat-3) (List.mem_range.mpr (by omega))
  have tb := List.all_eq_true.mp ub ((-t).toNat-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 3 ≤ X.toNat),Nat.sub_add_cancel (by omega : 1 ≤ (-t).toNat),
      Bool.and_eq_true,Int.toNat_of_nonneg (by omega : 0 ≤ X), Int.toNat_of_nonneg (by omega)] at tb
  have hit : testNeg X h (-t) = true := by rcases sign with rfl|rfl; exact tb.1;exact tb.2
  have e : 62*X-2*h- -t*(X*(X+h))=2*B := by linarith only [carry]
  unfold testNeg at hit
  dsimp only at hit
  rw [e] at hit
  refine of_decide_eq_true hit (by omega) (by omega) ?_ ⟨s,?_⟩
  · linarith only [eq,mul_le_mul_of_nonneg_right st (mul_pos p (by omega : 0 < B)).le]
  · linarith only [eq]

private theorem positive {X h t s : ℤ} (lo : 3 ≤ X) (sign : h=1 ∨ h= -1)
    (st : 218 ≤ s) (pt : 0<t)
    (eq : (4*X-28*h-s*t)*(X*(X+h))=(62*X-2*h)*s+2*t-92*X+104*h) :
    False := by
  let k := 4*X-28*h-s*t
  change k*(X*(X+h))=_ at eq
  have pp : 0 < X*(X+h) := mul_pos (by omega) (by omega)
  have pk : 0<k := by
    by_contra! e
    have p := mul_nonpos_of_nonpos_of_nonneg e pp.le
    have d := mul_le_mul_of_nonneg_left st (show 0 ≤ 62*X-2*h by omega)
    linarith only [eq,p,d,lo,pt,show h ≤ 1 by omega]
  have kt : s*t=4*X-28*h-k := by dsimp only [k];ring
  have large : 218*t+28*h+k ≤ 4*X := by
    linarith only [kt,mul_le_mul_of_nonneg_right st pt.le]
  have prod : k*t*(X*(X+h))=(62*X-2*h)*(4*X-28*h-k)+2*t^2-92*X*t+104*h*t := by
    rw [← kt]
    linarith only [congrArg (fun z => z*t) eq]
  have cap : k*t ≤ 300 := by
    by_contra! bad
    have l := mul_le_mul_of_nonneg_right (by omega : 301 ≤ k*t) pp.le
    have r := mul_le_mul_of_nonneg_left (by omega : 4*X-28*h-k ≤ 4*X+28)
      (show 0 ≤ 62*X-2*h by omega)
    have tx : 47*t ≤ X := by omega
    have q := mul_le_mul_of_nonneg_right tx pt.le
    have f := mul_le_mul_of_nonneg_left (by omega : 47 ≤ X) (show 0 ≤ X by omega)
    rcases sign with rfl|rfl <;> linarith only [l,r,prod,q,f,tx,pt,sq_nonneg t]
  apply impossible sign pt pk cap large
  rcases sign with rfl|rfl <;> linarith only [prod]

theorem sixth_cofactor {X h s B : ℤ} (lo : 3 ≤ X) (sign : h=1 ∨ h= -1)
    (st : 218 ≤ s) (pos : 1 < B) (ne : B ≠ X-h)
    (eq : 4*(X-h)^5=(2+s*(X*(X+h)))*(2*B)) : B=31*X-h := by
  let P := X*(X+h)
  have pp : 0 < P := mul_pos (by omega) (by omega)
  let t := 2*((X-7*h)*P+23*X-26*h)-s*B
  have carry : 2*B = 62*X-2*h + t*(X*(X+h)) := by
    dsimp only [t,P]
    rcases sign with rfl|rfl <;> linarith only [eq]
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (neg lo sign st pos ne eq carry ht).elim
  · rw [ht,zero_mul] at carry
    omega
  have detail : (4*X-28*h-s*t)*(X*(X+h))=(62*X-2*h)*s+2*t-92*X+104*h := by
    apply mul_left_cancel₀ pp.ne'
    dsimp only [P]
    have red := congrArg (fun z => (2+s*(X*(X+h)))*z) carry
    rcases sign with rfl|rfl <;> linarith only [eq,red]
  exact (positive lo sign st ht detail).elim

#print axioms sixth_cofactor
end ErdosWoods.Three.Benelux.Dividing
