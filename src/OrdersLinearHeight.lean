import OrdersProgram

/-!
# Coercivity from the finite flags in the two-column application

The strict margin used here allows the entire denominator credit at
every pole. No estimate for the number of poles lying on the current
shortest line is needed. The argument extends the coercivity estimate
in Beal.NeutralSubstitution to number-field flags and a varying ledger.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]

theorem Anchor.control (A : Anchor K) (v : FinPlace K) :
    ∃ C ≥ 0, ∀ x : Row K, A.cross x ≠ 0 →
      log (Gauge.sup v.place x) ≤
        log (v.abv (A.cross x)) + (rowHeight x + C) / v.place.weight := by
  let f : Row K →ₗ[K] K :=
    A.basis 0 0 • LinearMap.proj 1 - A.basis 0 1 • LinearMap.proj 0
  obtain ⟨E,hE,hf⟩ := good_sup.lower (P:=Place K) f
  let C := mean E - v.place.weight * E v.place
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  let g (w : Place K) := log (Gauge.sup w x) + E w - log (w.abv (A.cross x))
  have hg : HasMean g (rowHeight x + mean E - 0) :=
    ((good_sup.hasMean_height x).add hE.hasMean).sub (hasMean_log _)
  have h : v.place.weight * g v.place ≤ rowHeight x + mean E - 0 := by
    rw [←hg.eq,mean_place]
    refine single_le_finsum _ (hg.light.hasFiniteSupport.mul_right _) fun w =>
      mul_nonneg w.weight_pos.le (sub_nonneg.mpr ?_)
    exact log_le_of_le_exp_mul (w.abv.pos hx) (hf w x)
  rw [←sub_le_iff_le_add',le_div_iff₀ v.place.weight_pos]
  have hc := le_max_left C 0
  change v.place.weight * (log (Gauge.sup v.place x) + _ - log (v.abv (A.cross x))) ≤ _ at h
  dsimp [C] at hc ⊢
  linarith

def Anchor.signed (A : Anchor K) (x : Row K) :=
  if A.cross x = 0 then -A.shift else A.shift

namespace Program
variable (U : Program K ι) {x : Row K} {d : ℝ}

def Matches (ρ : ℝ) : Prop :=
  ∀ x : Row K, x ≠ 0 → ρ ≤ ∑ v ∈ U.S, v.place.weight * (U.U v).signed x

variable {U}

theorem Ready.height (hx : U.Ready d D x)
    (f : FinPlace K → ℝ) (hf : ∀ v ∈ U.S, log (Gauge.sup v.place x) ≤ f v) :
    rowHeight x ≤ -D.hi * d + U.ledger.total U.q D + ∑ v ∈ U.S, v.place.weight * f v := by
  refine (good_sup.hasMean_height x).le
    (((hasMean_arch _).add (U.ledger.mean U.q D)).add (finitePart_mean U.S f)) ?_
  rintro (v | v)
  · simp only [arch,isArch_place,Ledger.idle,finitePart,Place.isInf_inf,↓reduceIte,add_zero]
    exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr (sup_le (exp_pos _).le (hx.small v))
  · rw [arch_eq_zero (by simp),zero_add,finitePart]
    split
    · exact (hf _ ‹_›).trans (le_add_of_nonneg_left (U.ledger.rate_nonneg U.q _))
    · rw [add_zero]
      exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
        (sup_le (exp_pos _).le ((hx.away v ‹_›).bound))

omit [Fintype ι] in
theorem Ready.support (hx : U.Ready d D x) (v : FinPlace K) (hv : v ∈ U.S) :
    log (Gauge.sup v.place x) ≤ D.lo * (U.U v).shift :=
  (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
    (sup_le (exp_pos _).le ((U.U v).bound (hx.anchor v hv)))

theorem Ready.upper (hx : U.Ready d D x) (hd : 0 ≤ d)
    (h : U.ledger.total U.q D ≤ D.lo * U.ledger.target U.q) :
    rowHeight x ≤ D.lo * (U.ledger.target U.q + U.shift) := by
  refine (hx.height _ hx.support).trans ?_
  rw [mul_add,shift,Finset.mul_sum]
  apply add_le_add
  · linarith [mul_nonneg D.hi_pos.le hd]
  exact Finset.sum_le_sum fun _ _ => (mul_left_comm ..).le

theorem Matches.lower {ρ : ℝ} (hs : U.Matches ρ) :
    ∃ C : ℝ, ∀ {d : ℝ} {D : Band} {x}, U.Ready d D x →
      0 ≤ d → U.ledger.total U.q D ≤ D.lo * U.ledger.target U.q →
      D.lo * (ρ + d - U.ledger.target U.q) ≤ U.S.card * rowHeight x + C := by
  choose C hc hb using fun v => (U.U v).control v
  refine ⟨∑ v ∈ U.S, C v, ?_⟩
  intro d D x hx hd hden
  let f (v : FinPlace K) :=
    -D.lo * (U.U v).signed x + (rowHeight x + C v) / v.place.weight
  have hn := rowHeight_nonneg x
  have hh := hx.height f (by
    intro v hv
    dsimp only [f,Anchor.signed]
    split
    · refine (hx.support v hv).trans (le_add_of_le_of_nonneg (by linarith) ?_)
      exact div_nonneg (add_nonneg hn (hc v)) v.place.weight_pos.le
    · rename_i hne
      refine (hb v x hne).trans (add_le_add_left ?_ _)
      refine ((log_le_iff_le_exp (v.abv.pos hne)).mpr
        ((U.U v).cross_bound (hx.anchor v hv))).trans ?_
      exact mul_le_mul_of_nonneg_right (neg_le_neg D.lt.le) (U.U v).pos)
  have eq (v : FinPlace K) : v.place.weight * f v =
      -D.lo * (v.place.weight * (U.U v).signed x) + (rowHeight x + C v) := by
    dsimp only [f]
    rw [mul_add,mul_div_cancel₀ _ v.place.weight_pos.ne',mul_left_comm]
  simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_left (hs x hx.ne) D.pos.le,
    mul_le_mul_of_nonneg_right D.lt.le hd]

end Program
#print axioms Program.Matches.lower
end ErdosWoods.Comparison.Orders.Discount
