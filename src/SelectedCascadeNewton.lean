import SelectedCascadePF

/-!
# A simultaneous Newton cut criterion

Only the original tensor must have integral coefficients. For a
place-dependent cut we require a fixed exponential denominator and
a uniform upper bound on its conjugates. The bound read by the
product formula is on the complement at that place.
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

def Cuts (S : Gauss.System i) (L : Layout Plane X) (V : Finset (FinPlace K))
    (t : ℝ) (f : ∀ v, S.Ω v t → ℝ) (a : (K →+* ℂ) → ℝ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ d : ℝ, 0 < d ∧ ∃ R : ℝ,
    ∀ᶠ n : ℕ in atTop, ∃ C : ℝ, ∃ F : Cut S (L.pow n) n D (n*d) C,
      (∀ v ∈ V, ∀ u, amt S (S.lab u) (L.pow n) F.main ≤ ↑(C-n*f v u)) ∧
      (∀ w, Arch i (F.low w) (fun _ => n*R)) ∧
      (∀ τ : A →+* ℂ, (∑ x, ‖τ ((F.main - F.low (InfinitePlace.mk (τ.comp i))) x)‖)
          ≤ exp (n*a (τ.comp i)))

theorem Cuts.compare (hc : Core S) {V : Finset (FinPlace K)}
    {t : ℝ} (ht : 0 < t) {f : ∀ v, S.Ω v t → ℝ} {a : (K →+* ℂ) → ℝ}
    (hf : ∀ v ∈ V, Mean.Bdd (f v)) (h : Cuts S L V t f a) :
    (∑ v ∈ V, v.place.weight * S.mean v t (f v)) ≤ t * 𝔼 σ, a σ := by
  obtain ⟨D,hD,d,hd,R,h⟩ := h
  choose b hb using hf
  obtain ⟨H,hH⟩ := Finite.bddAbove_range (fun v : V => b v.val v.property)
  obtain ⟨M,hM,hv⟩ := multiplier V (H/t)
  obtain ⟨A₀,hA₀⟩ := Finite.bddBelow_range a
  let R' := max R (-A₀)
  obtain ⟨W,hVW,ha⟩ := auxiliary V (2*R'+log (M*D:ℕ)+1)
    (show 0 < d/(2*t) by positivity)
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  let B := log (Fintype.card (InfinitePlace K) + 1)
  let U := Flat.width s * log (Fintype.card (InfinitePlace K))
  let E := t*B + (∑ v ∈ V ∪ W, v.place.weight) * (2*Flat.width s * log 2)
  by_contra! hn
  let y := (∑ v ∈ V, v.place.weight * S.mean v t (f v)) - t * (𝔼 σ, a σ)
  have hy : 0 < y := sub_pos.mpr hn
  have hbig (r : ℝ) : ∀ᶠ n : ℕ in atTop, r < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,⟨C,F,H₁,H₂,H₃⟩,hh,sel,hn1,hn2,hn3⟩ := (h.and (ha.and
    ((select_arch i R' (Nat.mul_pos hM hD)).and ((hbig ((U+Flat.width s*log 2)/d)).and
      ((hbig ((2*U)/d)).and (hbig (E/y))))))).exists
  obtain ⟨N,hN,he,h1,h2,h3⟩ := hh
  obtain ⟨c,hsim⟩ := sel N hN he

  have hpr : Arch i (F.fixed N M c) (fun σ => (n*a σ+B) + log N) := by
    have e : ∀ σ, -(n:ℝ)*R' ≤ n*a σ := by
      intro σ
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (by
        linarith [le_max_right R (-A₀),hA₀ (Set.mem_range_self (f:=a) σ)]) (by positivity)
    have hR (w) : Arch i (F.low w) (fun _ => n*R') :=
      fun τ => (H₂ w τ).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_max_left _ _) (by positivity)))
    intro τ
    dsimp only
    rw [add_right_comm]
    exact hsim F.main F.low (fun σ => n*a σ) e hR H₃ τ
  have hz (v) (j : v ∈ W) : -(n*d)/2 ≤ t*log (v.abv (N:K)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h2 v j) ht.le)
    exact le_of_eq (by field_simp)
  have h5 (v) (j : v ∈ V) (u) : n * f v u ≤ -t*n*log (v.abv (M:K)) := by
    have hm : f v u ≤ H := (le_abs_self _).trans ((hb v j u).trans
      (hH (Set.mem_range_self (f:=fun v : V => b v.val v.property) ⟨v,j⟩)))
    have := (div_le_iff₀ ht).mp (le_neg.mpr (hv v j))
    nlinarith [mul_le_mul_of_nonneg_left (hm.trans this) (Nat.cast_nonneg (α:=ℝ) n)]
  have hpf := F.pf hs ((L.supp_pow n).trans hL) hN hM c hc
    ((div_lt_iff₀ hd).mp hn1) (by positivity)
    (by change U ≤ _; linarith [(div_lt_iff₀ hd).mp hn2]) hVW h1 ht hz h3
    (fun v u => n*f v u) (fun v j => (show Mean.Bdd (f v) from ⟨_,hb v j⟩).smul n) H₁ h5 hpr
  simp only [Mean.mul,mul_left_comm _ (n:ℝ),← mul_sum,expect_add_distrib,
    expect_const univ_nonempty,← mul_expect] at hpf
  have hbad := (div_lt_iff₀ hy).mp hn3
  dsimp [E,y] at hbad
  linarith

#print axioms Cuts.compare
end ErdosWoods.Comparison.Orders.Cascade
