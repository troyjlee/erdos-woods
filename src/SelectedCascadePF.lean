import SelectedCascadeCut
import OAI.NumberTheory.Beal.Gauss.PolynomialFormula

/-!
# Product formula with corrections at infinity

At original places a large multiplier suppresses the discarded
tensors. At each auxiliary place the cold gap pays for the
denominator. Summing the latter contributions cancels its entire
archimedean cost.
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
namespace Cut
variable {n D N M : ℕ} {d C : ℝ} (F : Cut S L n D d C)
    {c : InfinitePlace K → 𝓞 K}

def dropAt (S : Gauss.System i) (L : Layout Plane X) (T : X → A)
    (v : FinPlace K) (t : ℝ) := v.place.weight * S.mean v t (fun u =>
      S.cold.price.real L (S.arena.emb ∘ T) -
      (S.lab u).price.real L (S.arena.emb ∘ T))

theorem fixed_mean (hs : s.Nonempty) (hL : L.supp ⊆ s) (hN : 0 < N)
    (hM : 0 < M) (c : InfinitePlace K → 𝓞 K) (hc : Core S)
    (hg : Flat.width s * log (Fintype.card (InfinitePlace K)) + Flat.width s * log 2 < d)
    {v t} (ht : 0 < t) (f : S.Ω v t → ℝ) (hf : Mean.Bdd f)
    (h1 : ∀ u, amt S (S.lab u) L F.main ≤ ↑(C-f u))
    (h2 : ∀ u, t * n * log (v.abv (M:K)) + (C-d) + Flat.width s *
      log (Fintype.card (InfinitePlace K)) ≤ t * log (v.abv (N:K)) + (C-f u)) :
    v.place.weight * (S.mean v t f - t * log (v.abv (N:K)) - 2*Flat.width s * log 2) ≤
      dropAt S L (F.fixed N M c) v t := by
  have ca := F.fixed_cold hs hL hN M c hg
  have hne : F.fixed N M c ≠ 0 := by intro h; simp [h] at ca
  rw [amt_coe hne,WithBot.coe_le_coe] at ca
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  let B := 2*Flat.width s*log 2
  let x := t*log (v.abv (N:K))
  have he : S.mean v t f - x - B = S.mean v t (fun u => f u - x - B) := by
    rw [Mean.sub,Mean.sub,Mean.const,Mean.const]
  rw [he]
  refine (S.mean v t).mono ((hf.sub (.const _)).sub (.const _))
    ((Mean.Bdd.const _).sub (hc.bdd_real L _ v t)) fun u => ?_
  have hb := F.fixed_hot hs hL hN hM c hc u ht (h1 u) (h2 u)
  rw [amt_coe hne,WithBot.coe_le_coe] at hb
  dsimp [B,x]
  linarith

theorem pf (hs : s.Nonempty) (hL : L.supp ⊆ s) (hN : 0 < N)
    (hM : 0 < M) (c : InfinitePlace K → 𝓞 K) (hc : Core S)
    (hg : Flat.width s * log (Fintype.card (InfinitePlace K)) + Flat.width s * log 2 < d)
    (hd0 : 0 ≤ d) (hd : Flat.width s * log (Fintype.card (InfinitePlace K)) ≤ d/2)
    {V W : Finset (FinPlace K)} (hVW : Disjoint V W)
    (h1 : ∀ v ∈ V, v.abv (N:K) = 1)
    {t} (ht : 0 < t) (h2 : ∀ v ∈ W, -d/2 ≤ t*log (v.abv (N:K)))
    (h3 : (∑ v ∈ W, v.place.weight * log (v.abv (N:K))) = -log N)
    (f : ∀ v, S.Ω v t → ℝ)
    (hf : ∀ v ∈ V, Mean.Bdd (f v))
    (h4 : ∀ v ∈ V, ∀ u, amt S (S.lab u) L F.main ≤ ↑(C-f v u))
    (h5 : ∀ v ∈ V, ∀ u, f v u ≤ -t*n*log (v.abv (M:K)))
    {a : (K →+* ℂ) → ℝ}
    (ha : Arch i (F.fixed N M c) (fun σ => a σ + log N)) :
    (∑ v ∈ V, v.place.weight * S.mean v t (f v)) ≤
      t * (𝔼 σ, a σ) + (∑ v ∈ V ∪ W, v.place.weight) * (2*Flat.width s * log 2) := by
  have ca := F.fixed_cold hs hL hN M c hg
  have hne : F.fixed N M c ≠ 0 := by intro h; simp [h] at ca
  let z := F.fixed N M c
  let B := 2*Flat.width s*log 2
  have hv : ∑ v ∈ V, v.place.weight * (S.mean v t (f v) - B) ≤
      ∑ v ∈ V, dropAt S L z v t := by
    refine sum_le_sum fun v h => ?_
    have w := F.fixed_mean hs hL hN hM c hc hg ht (f v) (hf v h) (h4 v h) (fun u => by
      rw [h1 v h,log_one,mul_zero]
      linarith [h5 v h u])
    simpa only [h1 v h,log_one,mul_zero,sub_zero] using w
  have hw : ∑ v ∈ W, v.place.weight * (0 - t * log (v.abv (N:K)) - B) ≤
      ∑ v ∈ W, dropAt S L z v t := by
    refine sum_le_sum fun v h => ?_
    have hl : log (v.abv (M:K)) ≤ 0 := log_nonpos (v.abv.nonneg _)
      (by simpa using v.abv_le_one (M:𝓞 K))
    have w := F.fixed_mean hs hL hN hM c hc hg (v:=v) ht (fun _ => 0) (.const _)
      (fun u => by
        rw [sub_zero]
        exact (amt_dom hc u F.integral).trans_eq F.exact_price)
      (fun _ => by
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t*n by positivity) hl
        linarith [h2 v h])
    rwa [Mean.const] at w
  have w := hc.pf L hne (F.fixed_integral N M c) ha (V ∪ W) ht
  rw [sum_union hVW,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at w
  have hu := (add_le_add hv hw).trans w
  simp only [mul_sub,mul_zero,sum_sub_distrib,sum_const_zero,mul_left_comm _ t,
    ← mul_sum,h3] at hu
  rw [sum_union hVW,add_mul]
  dsimp [B] at hu
  simp_rw [sum_mul]
  linarith

end Cut
end ErdosWoods.Comparison.Orders.Cascade
