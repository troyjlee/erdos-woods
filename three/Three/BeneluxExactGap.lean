import Three.BeneluxResidual

/-!
# Exact common gap

For X=x+1 the common part of the reduced gaps is the denominator of
`((X^3-X) / gcd(x,2)) / (y-x)` in lowest terms. The numerator before
reduction is the lcm of the two adjacent products. The formula needs
no prime-support assumption.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

/-- The quotient at a center X. We divide the adjacent product by the
common factor of the endpoints before taking the gcd with the gap. -/
def exactGap (X Y : ℕ) : ℕ :=
  (Y-X) / (Y-X).gcd ((X^3-X) / (X-1).gcd 2)

theorem center_lcm (x : ℕ) :
    ((x+1)^3-(x+1)) / x.gcd 2 = (x*(x+1)).lcm ((x+1)*(x+2)) := by
  rw [mul_comm x, Nat.lcm_mul_left, ← Nat.gcd_self_add_right x 2]
  apply Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_right _ (by omega))
  rw [mul_left_comm, Nat.gcd_mul_lcm]
  exact Nat.sub_eq_of_eq_add (by ring)

private theorem gap_column {x y : ℕ} (le : x ≤ y) :
    gap x y = (y-x) / (y-x).gcd (x*(x+1)) := by
  have adj : x.Coprime (x+1) := by simp
  have mid : (y-x).gcd (x+1) = (x+1).gcd (y+1) := by
    rw [← Nat.add_sub_add_right y 1 x, Nat.gcd_sub_self_left (Nat.add_le_add_right le 1),
      Nat.gcd_comm]
  rw [adj.gcd_mul,mid,Nat.gcd_sub_self_left le,Nat.gcd_comm y x]
  rfl

private theorem joint_denominator {d u v : ℕ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    (d / d.gcd u).gcd (d / d.gcd v) = d / d.gcd (u.lcm v) := by
  have pos (w : ℕ) : 0 < d / d.gcd w := Nat.div_pos
    (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (pos u)).ne' (pos _).ne'
  intro p
  rw [Nat.factorization_gcd (pos u).ne' (pos v).ne',
    Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hd.ne' hu.ne', Nat.factorization_gcd hd.ne' hv.ne',
    Nat.factorization_gcd hd.ne' (Nat.lcm_pos hu hv).ne', Nat.factorization_lcm hu.ne' hv.ne']
  simp only [Finsupp.inf_apply,Finsupp.sup_apply,Finsupp.tsub_apply]
  omega

theorem commonGap_exact {x y : ℕ} (lt : x < y) :
    commonGap x y = exactGap (x+1) (y+1) := by
  unfold commonGap exactGap
  rw [Nat.add_sub_add_right, Nat.add_sub_cancel, center_lcm,
    gap_column lt.le, gap_column (Nat.add_le_add_right lt.le 1), Nat.add_sub_add_right]
  by_cases h : x = 0
  · simp [h,Nat.div_self (by omega : 0 < y)]
  exact joint_denominator (Nat.sub_pos_of_lt lt) (by positivity) (by positivity)

#print axioms commonGap_exact

variable {X Y : ℕ}

theorem residual_pos (lt : X < Y) : 0 < residual X Y :=
  Nat.div_pos (Nat.gcd_le_left _ (Nat.sub_pos_of_lt lt))
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt lt))

private theorem endpoint_factor (X : ℕ) : (X-1).gcd 2 ∣ X^3-X := by
  cases X with
  | zero => simp
  | succ x =>
    rw [Nat.add_sub_cancel,
      show (x+1)^3-(x+1)=x*(x+1)*(x+2) from Nat.sub_eq_of_eq_add (by ring)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _

theorem residual_le_exact (lt : X < Y) : residual X Y ≤ exactGap X Y := by
  have e := Nat.div_dvd_div_left (Nat.gcd_dvd_left (Y-X) (X^3-X))
    (Nat.gcd_dvd_gcd_of_dvd_right (Y-X) (Nat.div_dvd_of_dvd (endpoint_factor X)))
  exact Nat.le_of_dvd (Nat.div_pos (Nat.gcd_le_left _ (Nat.sub_pos_of_lt lt))
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt lt))) e

/-- The center column alone suffices, even with the smaller denominator
obtained before removing the endpoint overlap. -/
theorem residual_height_except {M : ℕ} (hx : 1 < X) (lt : X < Y)
    (ex : ¬(Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5))
    (hm : 0 < M) (dv : X^2 ∣ Y*M) : X < residual X Y ^ 2 * M^3 := by
  let g := (Y-X).gcd (X^3-X)
  let T := (X^3-X)/g
  have big : X < X^3 := by simpa using Nat.pow_lt_pow_right hx (by decide : 1 < 3)
  have tp : 0 < T := Nat.div_pos (Nat.gcd_le_right _ (Nat.sub_pos_of_lt big))
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt lt))
  have e : T*(Y-X) = residual X Y*(X^3-X) := by
    have r : g*residual X Y = Y-X := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have t : T*g = X^3-X := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    rw [←r,←mul_assoc,t,mul_comm]
  apply center_cost_bound_except (by omega) (by omega) hm (residual_pos lt) tp ex _ dv
  conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel lt.le]
  conv_rhs => lhs; rhs; rw [← Nat.sub_add_cancel big.le]
  rw [mul_add,mul_add,e]
  ring

theorem residual_height {M : ℕ} (hx : 1 < X) (lt : X < Y)
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → X^m ≠ Y^n)
    (hm : 0 < M) (dv : X^2 ∣ Y*M) : X < residual X Y ^ 2 * M^3 := by
  exact residual_height_except hx lt (no_center_exception ind) hm dv

theorem allowance_le_residual_except (hx : 1 < X) (lt : X < Y)
    (ex : ¬(Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5)) :
    allowance X Y ≤ residual X Y ^ 2 := by
  have mp : 0 < low (X^2) Y := low_pos (pow_pos (by omega) _)
  have d : X^2 ∣ Y*low (X^2) Y := by
    refine ⟨high (X^2) Y,?_⟩
    calc
      _ = (Nat.gcd (X^2) Y * high (X^2) Y) * low (X^2) Y := by rw [high_mul]
      _ = _ := by rw [mul_right_comm,low_mul]
  unfold allowance
  rw [add_comm]
  exact (Nat.div_lt_iff_lt_mul (pow_pos mp 3)).mpr (residual_height_except hx lt ex mp d)

theorem allowance_le_residual (hx : 1 < X) (lt : X < Y)
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → X^m ≠ Y^n) :
    allowance X Y ≤ residual X Y ^ 2 := by
  exact allowance_le_residual_except hx lt (no_center_exception ind)

theorem refined_eq_residual (hx : 1 < X) (lt : X < Y)
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → X^m ≠ Y^n) :
    refined X Y = residual X Y ^ 2 := by
  exact ite_eq_left (allowance_le_residual hx lt ind)

theorem refined_le_exact (hx : 1 < X) (lt : X < Y)
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → X^m ≠ Y^n) :
    refined X Y ≤ exactGap X Y ^ 2 := by
  rw [refined_eq_residual hx lt ind]
  exact Nat.pow_le_pow_left (residual_le_exact lt) _

#print axioms residual_height
#print axioms refined_le_exact

/-- Scaling a numerator only cancels against the reduced denominator. -/
private theorem scaled_gcd {u v : ℕ} (hu : 0 < u.gcd v) (k : ℕ) :
    u.gcd (k*v) = u.gcd v * (u/u.gcd v).gcd k := by
  let g := u.gcd v
  have cop : (v/g).Coprime (u/g) :=
    (Nat.coprime_div_gcd_div_gcd hu).symm
  calc
    _ = (g*(u/g)).gcd (g*(k*(v/g))) := by
      rw [mul_left_comm g k,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = _ := by
      rw [Nat.gcd_mul_left,Nat.gcd_comm (u/g),cop.gcd_mul_right_cancel,Nat.gcd_comm k]

/-- Removing the endpoint overlap multiplies the denominator precisely
by the portion of that overlap not cancelled by the old numerator. -/
theorem exactGap_scale (lt : X < Y) :
    exactGap X Y * ((X-1).gcd 2).gcd (low (X^3-X) (Y-X)) =
      residual X Y * (X-1).gcd 2 := by
  let e := (X-1).gcd 2
  let d := Y-X
  let K := X^3-X
  let g := d.gcd K
  have ep := endpoint_factor X
  have h : g * e.gcd (low K d) = e * d.gcd (K/e) := by
    have p := Nat.gcd_pos_of_pos_right K (Nat.sub_pos_of_lt lt)
    rw [← Nat.gcd_mul_left e, Nat.mul_div_cancel' (show e ∣ K from ep),
      Nat.gcd_comm (e*d), scaled_gcd p]
    unfold g low
    rw [Nat.gcd_comm d, Nat.gcd_comm _ e]
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left (X^3-X) (Nat.sub_pos_of_lt lt))
  change g * (d / d.gcd (K/e) * e.gcd (low K d)) = g * (d / g * e)
  rw [mul_comm (d / d.gcd (K/e)),← mul_assoc,h,mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    ←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm]

/-- A direct parity test using only the original reduced numerator. -/
theorem exactGap_double_iff (lt : X < Y) :
    exactGap X Y = 2 * residual X Y ↔
      2 ∣ X-1 ∧ ¬ 2 ∣ low (X^3-X) (Y-X) := by
  have p := residual_pos lt
  have h := exactGap_scale lt
  by_cases e : 2 ∣ X-1
  · rw [Nat.gcd_eq_right e] at h
    by_cases f : 2 ∣ low (X^3-X) (Y-X)
    · rw [Nat.gcd_eq_left f] at h
      omega
    rw [(Nat.prime_two.coprime_iff_not_dvd.mpr f).gcd_eq_one] at h
    omega
  have e' := (Nat.prime_two.coprime_iff_not_dvd.mpr e).symm.gcd_eq_one
  rw [e',Nat.gcd_one_left] at h
  omega

#print axioms exactGap_double_iff

theorem exactGap_ite (hx : 0 < X) (lt : X < Y) :
    exactGap X Y =
      if 2 ∣ X-1 ∧ ¬ 2 ∣ low (X^3-X) (Y-X) then 2*residual X Y else residual X Y := by
  split
  · exact (exactGap_double_iff lt).mpr ‹_›
  rename_i h
  have cases : exactGap X Y = residual X Y ∨ exactGap X Y = 2*residual X Y := by
    cases X with
    | zero => omega
    | succ x =>
      cases Y with
      | zero => omega
      | succ y =>
        have xy : x < y := by omega
        rw [←commonGap_exact xy]
        exact residual_cases xy
  exact cases.resolve_right (mt (exactGap_double_iff lt).mp h)

/-- The exact center cost is at least the previous refined cost, and
the quotient is determined by a single parity test. -/
theorem exactGap_sq (hx : 1 < X) (lt : X < Y)
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → X^m ≠ Y^n) :
    exactGap X Y ^ 2 =
      (if 2 ∣ X-1 ∧ ¬ 2 ∣ low (X^3-X) (Y-X) then 4 else 1) * refined X Y := by
  rw [refined_eq_residual hx lt ind,exactGap_ite (by omega) lt]
  split <;> ring

#print axioms exactGap_sq

private theorem stable_twice {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (h : x.factorization 2 = y.factorization 2) : 2 * x.gcd y ∣ y-x := by
  have hy := hx.trans lt
  have noLow : ¬2 ∣ low x y := by
    intro e
    have p := Nat.prime_two.factorization_pos_of_dvd (low_pos hx).ne' e
    unfold low at p
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd hx.ne' hy.ne',
      Finsupp.tsub_apply,Finsupp.inf_apply,h] at p
    omega
  have noHigh : ¬2 ∣ high x y := by
    intro e
    have hp : 0 < high x y := Nat.pos_of_mul_pos_left (by
      rw [high_mul]; exact hy : 0 < x.gcd y * high x y)
    have p := Nat.prime_two.factorization_pos_of_dvd hp.ne' e
    unfold high at p
    rw [Nat.factorization_div (Nat.gcd_dvd_right _ _),Nat.factorization_gcd hx.ne' hy.ne',
      Finsupp.tsub_apply,Finsupp.inf_apply,h] at p
    omega
  have d : 2 ∣ high x y - low x y := by omega
  have t := Nat.mul_dvd_mul_left (x.gcd y) d
  rw [Nat.mul_sub,high_mul,low_mul,mul_comm (x.gcd y)] at t
  exact t

private theorem even_gap {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (h : x.factorization 2 = y.factorization 2)
    (g : (x+1).factorization 2 = (y+1).factorization 2) : 2 ∣ gap x y := by
  have l := stable_twice hx lt h
  have r := stable_twice (by omega) (Nat.add_lt_add_right lt 1) g
  rw [Nat.add_sub_add_right] at r
  have cp : (x.gcd y).Coprime ((x+1).gcd (y+1)) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) (by simp)
  have hv := cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_div_of_mul_dvd l) (Nat.dvd_div_of_mul_dvd r)
  have dv : 2 ∣ y-x := (dvd_mul_right _ _).trans l
  apply Nat.dvd_div_of_mul_dvd
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd dv).mp hv

/-- At the prime two, stability is also sufficient for divisibility.
The converse does not require a matching triple. -/
theorem stable_two_iff {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    2 ∣ commonGap x y ↔ ∀ i < 3, (x+i).factorization 2 = (y+i).factorization 2 := by
  refine ⟨stable hx lt Nat.prime_two,fun e => Nat.dvd_gcd ?_ ?_⟩
  · exact even_gap hx lt (e 0 (by decide)) (e 1 (by decide))
  · exact even_gap (by omega) (Nat.add_lt_add_right lt 1) (e 1 (by decide)) (e 2 (by decide))

theorem commonGap_double_even {x y : ℕ} (lt : x < y) :
    commonGap x y = 2*residual (x+1) (y+1) ↔ 2 ∣ x ∧ 2 ∣ commonGap x y := by
  have p := Nat.add_lt_add_right lt 1
  rw [commonGap_exact lt]
  constructor
  · intro e
    have h := (exactGap_double_iff p).mp e
    exact ⟨by simpa using h.1, e.symm ▸ dvd_mul_right _ _⟩
  rintro ⟨dx,d⟩
  apply (exactGap_double_iff p).mpr
  refine ⟨by simpa using dx,?_⟩
  intro he
  have eq := exactGap_ite (Nat.succ_pos x) p
  rw [ite_eq_right (fun h => h.2 he)] at eq
  rw [eq] at d
  have cp : (residual (x+1) (y+1)).Coprime (low ((x+1)^3-(x+1)) (y+1-(x+1))) := by
    unfold residual low
    rw [Nat.gcd_comm ((x+1)^3-(x+1))]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt p))
  have f := Nat.dvd_gcd d he
  rw [cp.gcd_eq_one] at f
  omega

/-- The extra factor of two occurs precisely for even starts with
unchanged 2-adic orders at both endpoints. -/
theorem commonGap_double_stable {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    commonGap x y = 2*residual (x+1) (y+1) ↔
      2 ∣ x ∧ x.factorization 2 = y.factorization 2 ∧
        (x+2).factorization 2 = (y+2).factorization 2 := by
  rw [commonGap_double_even lt,stable_two_iff hx lt]
  refine ⟨fun h => ⟨h.1,h.2 0 (by decide),h.2 2 (by decide)⟩,?_⟩
  rintro ⟨dx,l,r⟩
  have dy : 2 ∣ y := by
    by_contra miss
    have pos := Nat.prime_two.factorization_pos_of_dvd hx.ne' dx
    rw [l,Nat.factorization_eq_zero_of_not_dvd miss] at pos
    omega
  refine ⟨dx,?_⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact l
  · rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ x+1),
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ y+1)]
  exact r

#print axioms commonGap_double_stable

private theorem exceptional (hx : 1 < X) (lt : X < Y)
    (ex : Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5) :
    residual X Y = 1 ∧ low (X^2) Y ^ 3 ≤ X := by
  have hp : 0 < X := by omega
  have hy := hp.trans lt
  suffices h : (Y-X) ∣ X^3-X ∧ low (X^2) Y ^ 3 ≤ X by
    refine ⟨?_,h.2⟩
    unfold residual
    rw [Nat.gcd_eq_left h.1,Nat.div_self (Nat.sub_pos_of_lt lt)]
  rcases ex with e|e|e
  · subst Y
    constructor
    · refine ⟨X+1, Nat.sub_eq_of_eq_add ?_⟩
      have t := congrArg (· * (X+1)) (Nat.sub_add_cancel lt.le)
      linarith only [t]
    · unfold low
      rw [Nat.gcd_self,Nat.div_self (pow_pos hp _),one_pow]
      exact hx.le
  · subst Y
    refine ⟨dvd_refl _,?_⟩
    unfold low
    rw [Nat.gcd_eq_left (Nat.pow_dvd_pow X (by decide : 2 ≤ 3)),
      Nat.div_self (pow_pos hp _),one_pow]
    exact hx.le
  · have dvd : Y ∣ X^2 := by
      rw [← Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0),e,←pow_mul]
      exact Nat.pow_dvd_pow X (by decide)
    let t := X^2/Y
    have ht : Y*t = X^2 := Nat.mul_div_cancel' dvd
    have xt : t^3 = X := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hy 3)
      rw [←mul_pow,ht,e]
      ring
    have yt : t^5 = Y := by
      apply (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp
      rw [e,←xt]
      ring
    constructor
    · refine ⟨t^4+t^2+1, Nat.sub_eq_of_eq_add ?_⟩
      have z := congrArg (· * (t^4+t^2+1)) (Nat.sub_add_cancel lt.le)
      rw [←xt,←yt] at z ⊢
      linarith only [z]
    · unfold low
      rw [Nat.gcd_eq_right dvd]
      exact xt.le

/-- The exact three exceptions to the center-height inequality.
No support or independence assumption is needed. -/
theorem allowance_gt_residual_iff (hx : 1 < X) (lt : X < Y) :
    residual X Y ^ 2 < allowance X Y ↔ Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5 := by
  constructor
  · intro bad
    by_contra ex
    exact bad.not_ge (allowance_le_residual_except hx lt ex)
  intro ex
  obtain ⟨h,m⟩ := exceptional hx lt ex
  have p : 0 < low (X^2) Y ^ 3 := pow_pos (low_pos (pow_pos (by omega) _)) _
  have d : 1 ≤ X / low (X^2) Y ^ 3 := (Nat.le_div_iff_mul_le p).mpr (by rwa [one_mul])
  rw [h, one_pow]
  unfold allowance
  omega

#print axioms allowance_gt_residual_iff

theorem refined_gt_residual_iff (hx : 1 < X) (lt : X < Y) :
    residual X Y ^ 2 < refined X Y ↔ Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5 := by
  rw [← allowance_gt_residual_iff hx lt]
  refine ⟨?_, fun h => lt_of_lt_of_le h (allowance_le_refined X Y)⟩
  intro h
  by_contra! e
  unfold refined at h
  rw [ite_eq_left e] at h
  exact lt_irrefl _ h

#print axioms refined_gt_residual_iff
end ErdosWoods.Three.Benelux.Shared
