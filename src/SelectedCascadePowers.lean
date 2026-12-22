import SelectedCascadeSlice
import OAI.NumberTheory.Beal.Gauss.Power
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Simultaneous access to near-extremal coefficients

This strengthens the extraction argument in OpenAI's
`OAI.NumberTheory.Beal.Gauss.Coefficients` to apply at every
sufficiently large power, including prescribed common powers
for the deformed tensors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Fintype X]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}
variable {ν : Type}

def powers (P : X → MvPolynomial ν A) (n : ℕ) : Finset (ν →₀ ℕ) :=
  univ.biUnion fun x => (tpow P n x).support

theorem supported (P : X → MvPolynomial ν A) (n : ℕ) (x : Fin n → X) :
    (tpow P n x).support ⊆ powers P n :=
  fun _ h => mem_biUnion.mpr ⟨x,mem_univ _,h⟩

variable [Finite ν]

structure Small (W ε : ℝ) (n : ℕ) {ι : Type} (D : Finset ι) : Prop where
  log_size : log D.card ≤ n*ε
  cost : W * log D.card ≤ n*ε

theorem Small.subset {W ε : ℝ} {n : ℕ} {ι : Type} {D E : Finset ι}
    (h : Small W ε n D) (hE : E ⊆ D) (hW : 0 ≤ W) :
    Small W ε n E := by
  have he : log E.card ≤ log D.card := by
    rcases E.eq_empty_or_nonempty with rfl|hne
    · simpa using log_natCast_nonneg D.card
    exact log_le_log (by exact_mod_cast hne.card_pos) (by exact_mod_cast card_le_card hE)
  exact ⟨he.trans h.log_size,(mul_le_mul_of_nonneg_left he hW).trans h.cost⟩

theorem small (P : X → MvPolynomial ν A) (W : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Small W ε n (powers P n) := by
  let :=  Fintype.ofFinite ν
  let d := univ.sup (fun x => (P x).totalDegree)
  let c := max 1 W
  have hc : 0 ≤ c := le_trans zero_le_one (le_max_left ..)
  have hl := (tendsto_log_linear d (by positivity)).const_mul (c * Fintype.card ν)
  rw [mul_zero] at hl
  filter_upwards [eventually_gt_atTop 0,hl.eventually_le_const he] with n hn hs
  have hcard : (powers P n).card ≤ (n*d+1)^Fintype.card ν := by
    apply Finsupp.card_le_of_degree_le
    intro m hm
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hm
    refine (MvPolynomial.degree_le_totalDegree hx).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    exact (sum_le_sum (s:=univ) (g:=fun _ : Fin n => d) (fun j _ =>
      le_sup (s:=univ) (f:=fun y => (P y).totalDegree) (mem_univ (x j)))).trans_eq
        (by simp)
  have hb : c * log (powers P n).card ≤ n*ε := by
    rw [← mul_div_assoc,mul_assoc,div_le_iff₀' (by positivity)] at hs
    refine le_trans ?_ hs
    rw [← Real.log_pow]
    apply mul_le_mul_of_nonneg_left _ hc
    rcases (powers P n).eq_empty_or_nonempty with hz|hz
    · rw [hz,card_empty,Nat.cast_zero,log_zero]
      exact log_nonneg (one_le_pow₀ (by simp; positivity))
    exact log_le_log (by exact_mod_cast hz.card_pos) (by exact_mod_cast hcard)
  have hl := log_natCast_nonneg (powers P n).card
  exact ⟨(le_mul_of_one_le_left hl (le_max_left ..)).trans hb,
    (mul_le_mul_of_nonneg_right (le_max_right ..) hl).trans hb⟩

variable {P : X → MvPolynomial ν A} {n : ℕ}

theorem power_bound (hP : P ≠ 0) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ε : ℝ} (h : Small (Flat.width s) ε n (powers P n))
    {m} (hm : coeff (tpow P n) m ≠ 0) {B : Type} [Field B] {a : Arena A B}
    {p : PriceAt B} (hp : Good a p) (w : ν → ℝ) :
    p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) m) - wt m w ≤
      n * poly a p L P w + n * ε := by
  have e := hp.lower w hs ((L.supp_pow n).trans hL) (supported P n) hm
  rw [tpow_map,real_tpow _ _ (eval_ne (hp.inj w) hP)] at e
  exact e.trans (add_le_add le_rfl h.cost)

theorem extremal (hS : Core S) (hP : P ≠ 0) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ε : ℝ} (h : Small (Flat.width s) ε n (powers P n))
    (hn : 0 < n) (w : ν → ℝ) :
    ∃ m, PowerCoeff L P ε n m ∧ n * poly S.arena S.cold L P w ≤
      S.cold.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m) - wt m w + n * ε := by
  let a := S.arena
  let U (j : powers P n) : (Fin n → X) → S.B :=
    mon j.val (a.x w) • (a.emb ∘ coeff (tpow P n) j.val)
  have eq : ∑ j, U j = tpow (a.eval w ∘ P) n := by
    rw [← tpow_map]
    funext x
    rw [Finset.sum_apply]
    exact (expand (supported P n x) a.emb (a.x w)).symm
  have hne := eval_ne (hS.cold_good.inj w) hP
  obtain ⟨j,hj,hh⟩ := S.cold.price.exists_term_real hs ((L.supp_pow n).trans hL)
    (show ∑ j, U j ≠ 0 from eq ▸ tpow_ne_zero hne n)
  unfold U at hj
  have h₁ : mon j.val (a.x w) ≠ 0 := fun e => hj (by rw [e,zero_smul])
  have h₂ : a.emb ∘ coeff (tpow P n) j.val ≠ 0 := fun e => hj (by rw [e,smul_zero])
  have h₃ : coeff (tpow P n) j.val ≠ 0 := fun e => h₂ (by rw [e]; ext; simp)
  rw [eq,real_tpow _ _ hne] at hh
  unfold U at hh
  rw [real_smul _ _ h₁ h₂, mon_radius (f:=S.cold.av) (w:=-w)
    (hS.cold_good.generic.av_x w), log_exp,map_neg,Fintype.card_coe] at hh
  refine ⟨j.val,⟨hn,h₃,fun hp w => power_bound hP hs hL h h₃ hp w⟩,?_⟩
  rw [sub_eq_neg_add]
  exact hh.trans (add_le_add le_rfl h.cost)

end ErdosWoods.Comparison.Orders.Cascade
