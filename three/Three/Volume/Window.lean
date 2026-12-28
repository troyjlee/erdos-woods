import P.M77216
import P.M81580

/-!
# Two separate margins for the finite polynomial tests

The grid and the source use the same set of axes, so no shift of
threshold is needed to pass between them. When going to a strict
subset we still charge the full width and retain the lower test
at its original threshold of 3e. At a degree cutoff only the
rounding of each coordinate is needed. We leave one millionth
of the usual fee for that purpose.

The interface tracks the two changes at once. Its weaker consequence
is the original Project 11 comparison (P.M67108).
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w646443)
open w357961.w560388.w846893 (v129527 w722469 w240864 w084218 w502878 w664217 ev)
open w357961.w080701 (w702044)
open private w376082 w592518 from P.M77216

variable {ι V : Type}

def refund (e : ℝ) : w667447 ι V → w667447 ι V
  | .t z T θ => .t z T θ
  | .c ω γ => .c ω (γ + 999999/1000000 * e)

def loosen (e : ℝ) : w667447 ι (ι → ℤ) → w667447 ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e/1000000)

def fee [DecidableEq ι] (e : ℝ) (T T' : Finset ι) : ℝ :=
  if T = T' then 0 else 10001/10000*e

def gap [DecidableEq ι] (e : ℝ) (T T' : Finset ι) : ℝ :=
  if T = T' then 0 else e

structure Tuned [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ w240864 p dep (w702044 p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ w084218 dep (w702044 p) (w664217 p (w702044 p) (y v)) (w502878 T) ((c - a - fee e T T') * N)) →
      ev (w702044 p) dep (w664217 p (w702044 p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (w213154 w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : w689164 (w667447 ι V)) (F : v129527 (w702044 p) dep), T.Nonempty → 20001/10000 * e ≤ a → (T = Finset.univ ∨ 3*e ≤ a) →
    K.v783589 (w667447.v364617 k) → w756867 K ≤ k → ev (w702044 p) dep (w664217 p (w702044 p) (y z)) F ≠ 0 →
    (∀ G ∈ w240864 p dep (w702044 p) 1 (20001/10000 * e * N), ∃ h : F * G ∈ w722469 p dep (w702044 p) N,
      (⟨F * G, h⟩ : w722469 p dep (w702044 p) N) ∈ w949381.w465421 p dep N y (K.map (refund e))) →
    1 ≤ len (.atom (.t z T a)) K

variable [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
  {N e : ℝ} {k : ℕ} {y : V → ι → ℤ}
  {len : w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ}

omit [Fintype ι] in
private theorem relax (hn : 0 ≤ N) (he : 0 ≤ e) (K : w689164 (w667447 ι V)) :
    w949381.w465421 p dep N y K ≤ w949381.w465421 p dep N y (K.map (refund e)) := by
  induction K with
  | atom l =>
    cases l with
    | t => exact le_rfl
    | c ω γ =>
      intro f hf
      exact w376082 (γ:=γ*N) (γ':=(γ+999999/1000000*e)*N)
        (mul_le_mul_of_nonneg_right (by linarith) hn) hf
  | sup _ _ h g => exact inf_le_inf h g
  | inf _ _ h g => exact sup_le_sup h g

theorem Tuned.original (h : Tuned p dep N e k y len) (hn : 0 ≤ N) (he : 0 ≤ e) :
    w877795 p dep N e k y len := by
  refine ⟨h.nonneg,h.triangle,h.inf_le,?_,?_⟩
  · intro z w ws T T' a c ht ht' hyp
    refine h.upper z w ws T T' a c ht ht' ?_
    intro F hF hv
    refine hyp F hF fun v hmem => w592518 ?_ (hv v hmem)
    apply mul_le_mul_of_nonneg_right _ hn
    unfold fee
    split <;> linarith
  · intro z T a K F ht ha hk sz nz hyp
    refine h.lower z T a K F ht (by linarith) (Or.inr ha) hk sz nz ?_
    intro G hG
    obtain ⟨hg,mem⟩ := hyp G (w376082 (mul_le_mul_of_nonneg_right (by linarith) hn) hG)
    exact ⟨hg,relax hn he K mem⟩

def Shifted : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ) (_ : 0 ≤ N)
  (y y' : V → ι → ℤ) (K : w689164 (w667447 ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ w949381.w465421 p dep ((1 - e) * N) y (K.map (refund e)),
    F.1 ∈ w451021 p dep N ((1 - e) * N) (((K.map (w300223 e)).map (G.w984794 y')).map (loosen e))


theorem shifted : Shifted := by
  intro p _ ι V _ _ dep N e hn y y' K hy
  suffices h : w949381.w465421 p dep ((1 - e) * N) y (K.map (refund e)) ≤
      (w451021 p dep N ((1 - e) * N)
        (((K.map (w300223 e)).map (G.w984794 y')).map (loosen e))).comap
        (w722469 p dep (w357961.w080701.w702044 p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := w403962.v823908.w265110 p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) (y' z)) (w502878 T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ w240864 p dep (w646443 p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e/1000000) * N)
      exact w376082 (γ:=(γ+999999/1000000*e)*((1-e)*N)) (by nlinarith only [mul_nonneg (sq_nonneg e) hn]) hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end ErdosWoods.Three.Volume
