import Three.BeneluxTraceClass

/-!
# Polynomial brackets for the small indices

On z = h + a t with t nonnegative, a list is a polynomial in t, with
constant coefficient first. A certificate brackets the scaled radicand
between squares of consecutive integers. Both strict inequalities are
proved coefficientwise, so they hold on the entire progression.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Bracket

def val (t : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a + t * val t p

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def times (p : List ℤ) : List ℤ → List ℤ
  | [] => []
  | b::q => plus (p.map (b * ·)) (0 :: times p q)

def sub (p q : List ℤ) : List ℤ := plus p (q.map (-1 * ·))

def positive : List ℤ → Bool
  | [] => false
  | a::p => decide (0<a) && p.all (fun x => decide (0≤x))

theorem val_plus (t : ℤ) (p q : List ℤ) :
    val t (plus p q) = val t p + val t q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q => rw [plus,val,val,val,ih];ring

theorem val_scale (t b : ℤ) (p : List ℤ) :
    val t (p.map (b * ·)) = b * val t p := by
  induction p with
  | nil => simp [val]
  | cons a p ih => rw [List.map_cons,val,val,ih];ring

theorem val_times (t : ℤ) (p q : List ℤ) :
    val t (times p q) = val t p * val t q := by
  induction q with
  | nil => simp [val,times]
  | cons b q ih => rw [times,val_plus,val_scale,val,val,ih];ring

theorem val_sub (t : ℤ) (p q : List ℤ) :
    val t (sub p q) = val t p - val t q := by
  rw [sub,val_plus,val_scale];ring

theorem val_positive (t : ℤ) (ht : 0≤t) (p : List ℤ) (h : positive p) :
    0 < val t p := by
  have aux (l : List ℤ) (s : ∀ x ∈ l, 0≤x) : 0≤val t l := by
    induction l with
    | nil => simp [val]
    | cons b q ih =>
      rw [val]
      exact add_nonneg (s _ List.mem_cons_self) (mul_nonneg ht (ih
        (fun x hx => s x (List.mem_cons_of_mem _ hx))))
  cases p with
  | nil => contradiction
  | cons a p =>
    simp [positive] at h
    rw [val]
    exact add_pos_of_pos_of_nonneg h.1 (mul_nonneg ht (aux p h.2))

def pair (z : List ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([],[1])
  | n+1 =>
    let d := pair z n
    (d.2, sub (times (plus z [2]) d.2) d.1)

theorem val_pair (t : ℤ) (z : List ℤ) (n : ℕ) :
    val t (pair z n).1 = U (val t z) n ∧
    val t (pair z n).2 = U (val t z) (n+1) := by
  induction n with
  | zero => simp [pair,val,U]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    simp only [pair,val_sub,val_times,val_plus,ih.1,ih.2]
    rw [U.eq_3 (val t z) n];simp [val]

def test (h a : ℤ) (n : ℕ) (odd : Bool) (j : ℤ) (q : List ℤ) : Bool :=
  let z := [h,a]
  let d := pair z n
  let p := if odd then times z d.2 else sub d.2 d.1
  let f := p.map (j^2 * ·)
  let b := plus q [1]
  positive (sub f (times q q)) && positive (sub (times b b) f)

private theorem between {u v w : ℤ} (e : w=u^2) (l : v^2<w) (r : w<(v+1)^2) : False := by
  rcases le_or_gt |u| v with h|h
  · nlinarith only [sq_abs u,e,l,pow_le_pow_left₀ (abs_nonneg u) h 2]
  have k : v+1 ≤ |u| := by omega
  have p : 0≤v+1 := by nlinarith only [l,r]
  nlinarith only [sq_abs u,e,r,pow_le_pow_left₀ p k 2]

theorem sound {h a : ℤ} {n : ℕ} {odd : Bool} {j : ℤ} {q : List ℤ}
    (ok : test h a n odd j q) (t : ℤ) (ht : 0≤t)
    {R S : ℤ} (sq : U (h+a*t) (n+1)-U (h+a*t) n=R^2)
    (prod : (h+a*t)*U (h+a*t) (n+1)=S^2) : False := by
  simp only [test,Bool.and_eq_true] at ok
  have l := val_positive t ht _ ok.1
  have r := val_positive t ht _ ok.2
  have pairEq := val_pair t [h,a] n
  cases odd <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,val_sub,val_times,val_scale,val_plus,
      pairEq.1,pairEq.2,val,mul_zero,add_zero,mul_comm t a,sq,prod] at l r
  · exact between (show j^2*R^2=(j*R)^2 by ring) (by linarith only [l] : val t q ^ 2 < _) (by linarith only [r])
  · exact between (show j^2*S^2=(j*S)^2 by ring) (by linarith only [l] : val t q ^ 2 < _) (by linarith only [r])

end ErdosWoods.Three.Benelux.Vieta.Bracket

namespace ErdosWoods.Three.Benelux.Vieta.Bracket

inductive Plan where
  | leaf (j : ℤ) (q : List ℤ)
  | split (left right : Plan)

def check (n : ℕ) (h a : ℤ) : Plan → Bool
  | .leaf j q => test h a n (n%2 == 1) j q
  | .split l r => check n h (2*a) l && check n (h+a) (2*a) r

theorem Plan.reject {n : ℕ} (p : Plan) {h a : ℤ} (ok : check n h a p) (t : ℤ) (ht : 0≤t)
    {R S : ℤ} (sq : U (h+a*t) (n+1)-U (h+a*t) n=R^2)
    (prod : (h+a*t)*U (h+a*t) (n+1)=S^2) : False := by
  induction p generalizing h a t with
  | leaf j q => exact sound (n:=n) (odd:=n%2 == 1) (j:=j) (q:=q) ok t ht sq prod
  | split left right il ir =>
    rw [check,Bool.and_eq_true] at ok
    rcases Int.even_or_odd t with ⟨u,hu⟩|⟨u,hu⟩
    · rw [show h+a*t=h+2*a*u by rw [hu];ring] at sq prod
      exact il ok.1 u (by omega) sq prod
    rw [show h+a*t=h+a+2*a*u by rw [hu];ring] at sq prod
    exact ir ok.2 u (by omega) sq prod

theorem reject {n : ℕ} {z a R S : ℤ} (p : Plan) (ok : check n a a p)
    (hz : 0<z) (ha : 0<a) (d : a∣z)
    (sq : U z (n+1)-U z n=R^2) (prod : z*U z (n+1)=S^2) : False := by
  obtain ⟨t,rfl⟩ := d
  have ht := pos_of_mul_pos_right hz ha.le
  rw [show a*t=a+a*(t-1) by ring] at sq prod
  exact p.reject ok (t-1) (by omega) sq prod

#print axioms reject
end ErdosWoods.Three.Benelux.Vieta.Bracket
