import LocalRational
import SelectedWeights
import Grid.Comparison.SixReadings

/-!
# Valuations of the reduced ratios

Orient by inversion at a pole. The valuation of the oriented argument
is v_p(|ab|), and the twelfth root has exactly one twelfth of that
valuation. For a measured prime the orientation is unchanged and
the valuation of the difference from one is v_p(Z).
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
variable {p : ℕ} [hp : Fact p.Prime] {q : Ratio}

def orient (p : ℕ) (q : Ratio) : ℚ :=
  if p ∣ q.b then q.value⁻¹ else q.value

theorem nat_exact {n : ℕ} (h : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (n.factorization p) := by
  rw [Nat.factorization_def n hp.out]
  exact VExact.natCast h

theorem value_exact (h : q.Primitive) :
    VExact p (q.value:PadicAlgCl p) ((q.a.factorization p:ℝ)-q.b.factorization p) := by
  have a := nat_exact (p:=p) h.1.ne'
  have b := nat_exact (p:=p) h.2.1.ne'
  unfold Ratio.value
  split
  · push_cast
    exact a.neg.div b
  push_cast
  exact a.div b

theorem oriented (h : q.Primitive) :
    VExact p (orient p q:PadicAlgCl p) ((q.a*q.b).factorization p) := by
  rw [Nat.factorization_mul h.1.ne' h.2.1.ne',Finsupp.add_apply,Nat.cast_add]
  unfold orient
  have hv := value_exact (p:=p) h
  split
  · rename_i hb
    have ha : ¬p ∣ q.a := by
      intro ha
      have hd := Nat.dvd_gcd ha hb
      rw [h.2.2.2.1] at hd
      exact hp.out.not_dvd_one hd
    rw [Rat.cast_inv]
    simpa only [Nat.factorization_eq_zero_of_not_dvd ha,Nat.cast_zero,zero_add,zero_sub,neg_neg]
      using hv.inv
  rename_i hb
  simpa only [Nat.factorization_eq_zero_of_not_dvd hb,Nat.cast_zero,sub_zero,add_zero] using hv

theorem oriented_root (h : q.Primitive) {u : PadicAlgCl p}
    (hu : u^12 = (orient p q:PadicAlgCl p)) :
    VExact p u (((q.a*q.b).factorization p:ℝ)/12) := by
  have hi := oriented (p:=p) h
  rw [← hu] at hi
  simpa using hi.of_pow (by decide : 12 ≠ 0)

theorem difference (h : q.Primitive) (he : 0 < q.z.factorization p) :
    VExact p ((q.value:PadicAlgCl p)-1) (q.z.factorization p) := by
  have b := nat_exact (p:=p) h.2.1.ne'
  have z := nat_exact (p:=p) h.2.2.1.ne'
  rw [Nat.factorization_eq_zero_of_not_dvd (Selected.denominator_unit h hp.out he),Nat.cast_zero] at b
  have eq : q.value - 1 = -(q.z:ℚ)/q.b := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr h.2.1.ne'),mul_comm,Selected.difference h]
  have eq' := congrArg (fun a : ℚ => (a:PadicAlgCl p)) eq
  push_cast at eq'
  rw [eq']
  simpa using z.neg.div b

theorem unit_value (h : q.Primitive) (he : 0 < q.z.factorization p) :
    VExact p (q.value:PadicAlgCl p) 0 := by
  have z := difference (p:=p) h he
  have e : (0:ℝ) < q.z.factorization p := by exact_mod_cast he
  have w := (VExact.one (p:=p) (K:=PadicAlgCl p)).add_of_lt z.bound e
  rwa [add_sub_cancel] at w

theorem measured_root (h : q.Primitive) (he : 0 < q.z.factorization p)
    {u : PadicAlgCl p} (hu : u^12 = (q.value:PadicAlgCl p)) :
    VExact p u 0 := by
  have hi := unit_value (p:=p) h he
  rw [← hu] at hi
  simpa using hi.of_pow (by decide : 12 ≠ 0)

theorem exponent_zero (h : q.Primitive) (he : 0 < q.z.factorization p) :
    (q.a*q.b).factorization p = 0 := by
  have hv := oriented (p:=p) h
  rw [orient,ite_eq_right (Selected.denominator_unit h hp.out he)] at hv
  exact_mod_cast hv.unique (unit_value h he)

#print axioms oriented_root
#print axioms difference
end ErdosWoods.Comparison.Orders.Local
