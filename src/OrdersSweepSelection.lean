import OrdersSweepPivot

/-!
# Obtaining the full height for every selected pivot
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField


open OAI.NumberTheory.Transcendence.Arith Filter
open Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K}
variable {T : Frame L.series P b} {I : Sector} {W : World L.series}
variable {m j : ℕ} {t h : ℝ}

variable {A C : Type} [Fintype A] [Fintype C]
namespace Bands
variable {B : Bands v.resPrime A} {V : C → Type}
variable [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)]
variable {red : ∀ i, 𝓞 K →+ V i}
variable {X : Type} [Fintype X] [Nonempty X] {E : Env X}
variable {U : Reading L.series E} {r : X → 𝓞 K}

open Real
variable {H D₀ q : ℝ}
variable {Y R Z : Type} [Fintype Y] [Fintype R] [Fintype Z]
variable {D : R → Emb K → ℝ} {y : Z → X → Y → 𝓞 K}
variable {w : Y → ℝ} {M : Matrix R Y (𝓞 K)} {p : R → Finset R}
variable {d d' : R → ℝ} {idx : R → ℕ}

variable {P₀ : R → Finset R} {x : X → Y → 𝓞 K}
variable {source : A → Gal(K/ℚ) → Y → ℕ}
variable {target : A → Gal(K/ℚ) → R → ℕ}


def Quote.orders (C : Type) (j : ℕ) (n : A → Gal(K/ℚ) → ℕ) (ht : t ≤ h) :
    Quote A Gal(K/ℚ) C j t h where
  main a l i := if i.val < n a l then h-t else 0
  aux _ := 0
  main_range _ _ _ := by split <;> simp [ht]
  aux_range _ := by simp [ht]

def Credit (B : Bands v.resPrime A) (n : A → Gal(K/ℚ) → ℕ) :=
  ∑ a, ∑ l, (B.band a).len * n a l

omit [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)] in
theorem order_discount {n : A → Gal(K/ℚ) → ℕ}
    (ht : t ≤ h) (hn : ∀ a l, n a l ≤ j) :
    B.discount V (Quote.orders C j n ht) = (h-t) * B.Credit n := by
  simp only [discount,Quote.orders,residueCredit,zero_mul,sum_const_zero,add_zero,
    Credit,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [←Finset.mul_sum]
  have eq : ∑ i : Fin j, (if i.val < n a l then h-t else 0) = (n a l : ℝ) * (h-t) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < n a l then h-t else 0),
      ←Finset.sum_filter]
    have he : (Finset.range j).filter (· < n a l) = Finset.range (n a l) := by
      ext i
      simp [and_iff_right_of_imp (fun hi => lt_of_lt_of_le hi (hn a l))]
    rw [he,sum_const,card_range,nsmul_eq_mul]
  rw [eq]
  ring

def Inputs (B : Bands v.resPrime A) (T : Frame L.series P b) (I : Sector)
    (source : A → Gal(K/ℚ) → Y → ℕ) (H : ℝ) (U : Reading L.series E)
    (x : X → Y → 𝓞 K) :=
  ∀ a l y k, 0 < k → k ≤ source a l y →
    (fun u => x u y) ∈ channel T I U (B.shift a,emb v l) k
      (Strip.rect b (B.band a) H)

def Pivots (p : Nat.Primes) (M : Matrix R Y (𝓞 K)) (P₀ : R → Finset R)
    (source : A → Gal(K/ℚ) → Y → ℕ) (target : A → Gal(K/ℚ) → R → ℕ) :=
  ∀ a l i, 0 < target a l i → ∃ (c : R → 𝓞 K) (d : 𝓞 K),
    d ≠ 0 ∧ |(Algebra.norm ℤ d : ℝ)| < p.val ∧
    (∀ r, r ∉ P₀ i → c r = 0) ∧
    ∀ y, source a l y < target a l i → d * M i y = ∑ r, c r * M r y
omit [Fintype A] [Fintype C] [∀ i, Finite (V i)] in
theorem Inputs.resolve [IsGalois ℚ K] (hs : B.Inputs T I source H U x)
    (hp : Pivots v.resPrime M P₀ source target) (hr : ∀ a, E.Typed I (fun z => x z a))
    (ht : 0 ≤ t) (hh : t ≤ h) (he : h ≤ H) {i : R} {W : Reading L.series E}
    (hu : U ≤ W) (ho : ∀ r ∈ P₀ i, see L.series E h (form M x r) ≤ W) :
    B.Supply T I red (Quote.orders C j (fun a l => target a l i) hh) W (form M x i) := by
  constructor
  · intro a l k hk
    have hki : k.val < target a l i := by
      by_contra hn
      simp [Quote.orders,hn] at hk
    obtain ⟨c,d,hd,hv,hc,hy⟩ := hp a l i (lt_of_le_of_lt (Nat.zero_le k.val) hki)
    let g := Strip.rect b (B.band a) h
    have hg : B.rates (Quote.orders C j (fun a l => target a l i) hh).main b t a l k = g := by
      simp only [rates,Quote.orders,ite_eq_left hki,add_sub_cancel,g]
    rw [hg]
    have H₁ := (Strip.le_rect (ht.trans hh)).mp (le_refl g)
    have hgh : g ≤ Strip.rect b (B.band a) H :=
      (Strip.le_rect ((ht.trans hh).trans he)).mpr ⟨H₁.1, H₁.2.mono he⟩
    change form M x i ∈ channel T I W (B.shift a,emb v l) (k.val+1) g
    apply channel_divide hd hv
    apply eliminate (c:=c)
    · intro y no
      apply hy y
      by_contra! hl
      refine no ?_
      intro W' z hz
      exact (hs a l y _ (Nat.succ_pos _) (hki.trans_le hl) W' z (hz.mono hu)).mono
        (T.jet_mono I _ _ hgh)
    · intro r hc'
      exact channel_of_tap (form_typed hr) (ho r (by_contra fun h => hc' (hc r h))) H₁.2
  · intro i hi
    exact False.elim (lt_irrefl _ hi)

#print axioms Inputs.resolve
#print axioms order_discount
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
