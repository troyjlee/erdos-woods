import RelativeLayer
import SelectedWeights

/-!
# Realizing a rational displacement at all frequencies

A rational base frequency gives a rational valuation. Choose the
corresponding root of an integral power of p, using 1 at zero weight.
The single choice applies to every slot at every level.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Four.Spectral (Ratio effWeight deficit)
open Selected
variable {p : Nat.Primes} {q : Ratio} {u : ℝ} {K : Type} [Field K]

theorem rational_value (p : Nat.Primes) (a : ℚ) (ha : 0 ≤ a) :
    ∃ x : ℂ_[p], VExact p.val x (a:ℝ) := by
  have hp := (VExact.natCast (p:=p.val) p.property.ne_zero).coe
  rw [padicValNat.self p.property.one_lt,Nat.cast_one,PadicComplex.coe_eq,map_natCast] at hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val:ℂ_[p])^a.num.toNat) a.den_pos
  have H := hp.pow a.num.toNat
  rw [← hx,mul_one] at H
  refine ⟨x,?_⟩
  rw [Rat.cast_def,← Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha),Int.cast_natCast]
  exact H.of_pow a.den_pos.ne'

def motion (q : Ratio) (p : Nat.Primes) (u : ℝ) : ℝ :=
  u*rate q p.val / 6 / 2

structure ShiftAt (q : Ratio) (p : Nat.Primes) (u : ℝ) where
  x : ℂ_[p]
  val : VExact p.val x (motion q p u)
  still : rate q p.val = 0 → x = 1
  pos : 0 ≤ motion q p u

theorem shiftAt_exists (q : Ratio) (p : Nat.Primes) {t : ℚ} (ht : 0 ≤ (t:ℝ)) :
    Nonempty (ShiftAt q p t) := by
  have hn : 0 ≤ motion q p t := by
    unfold motion
    have hw := rate_nonneg q p.val
    positivity
  by_cases hw : rate q p.val = 0
  · exact ⟨1,by simpa [motion,hw] using (VExact.one (p:=p.val) (K:=ℂ_[p])),fun _ => rfl,hn⟩
  let e := q.z.factorization p.val
  let a := t*((e:ℚ)-deficit p.val e)/6/2
  have he : (a:ℝ) = motion q p t := by simp [a,motion,e,rate,effWeight]
  obtain ⟨x,hx⟩ := rational_value p a (by exact_mod_cast (he.symm ▸ hn : 0 ≤ (a:ℝ)))
  rw [he] at hx
  exact ⟨x,hx,fun h => (hw h).elim,hn⟩

theorem motion_scaled (q : Ratio) (u : ℝ) (i : Slot p K) :
    qval i (motion q p u) = ((p.val:ℝ)^i.1*u) * rate q p.val / 6 / 2 := by
  unfold qval motion
  ring

theorem ShiftAt.higher (T : ShiftAt q p u) (i : Slot p K) :
    VExact p.val (shift i T.x) (((p.val:ℝ)^i.1*u) * rate q p.val / 6 / 2) := by
  rw [← motion_scaled]
  exact shift_exact i T.val

theorem ShiftAt.still_shift (T : ShiftAt q p u) (i : Slot p K) (hw : rate q p.val = 0) :
    shift i T.x = 1 := by rw [shift,T.still hw,one_pow]

#print axioms shiftAt_exists
end ErdosWoods.Comparison.Orders.Relative
