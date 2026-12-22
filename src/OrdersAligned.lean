import OrdersJets
import OAI.NumberTheory.Beal.JetBounds.Aligned

/-!
# Independent orders in a common strip

Generalize the aligned jet calculation of the OAI Beal proof from
constant orders in {1, 2} to a family of positive orders. A repeated
index set for clearing ensures each contact is counted with the
product of the two orders. All capacities are actual bounded-probe
capacities in an OAI lab frame.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}

variable {D : Band} {α : Type*} (J : α → ℕ) (S : Finset α) (σ : α → Jets.Slot p K)

/-- Number of ordinary layers. -/
def total : ℝ := ∑ i ∈ S, (J i : ℝ)

/-- Effect of a scalar on principal layers. -/
def loss (P : Prism p K) (a : P.R) : ℝ :=
  ∑ i ∈ S, (J i : ℝ) * P.w (σ i) a

def aligned (g : Strip b) :=
  S.sup fun i => T.jet I (σ i) (J i) g

variable {J S σ} {a : P.R}

theorem nonneg : 0 ≤ loss J S σ P a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)

theorem stable : (aligned T I J S σ g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _

theorem below : aligned T I J S σ g ≤ T.F I g :=
  Finset.sup_le fun i _ => T.jet_le I (σ i) (J i) g

theorem loss_single (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (ha : P.ev s a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.jet I s j g) ≤ D.width * (j * P.w s a) := by
  have he := Strip.area_sub_tilt_le hg (P.w_nonneg s a)
  rw [Coeff.loss, cap T I hs hj]
  linarith only [scaled T I hs hj ha g, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) j)]

theorem loss_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2 * J i ≤ b.n)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (aligned T I J S σ g) ≤ D.width * loss J S σ P a := by
  rw [loss, Finset.mul_sum]
  exact (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => loss_single T I (hs i hi) (hj i hi) (ha i hi) hg)

/-- Clear a single coefficient modulo all prescribed powers at once. -/
theorem complement (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hj₀ : ∀ i ∈ S, 0 < J i) (hj : ∀ i ∈ S, 2 * J i ≤ b.n)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      loss J S σ P a + loss J S σ P c = total J S * loss J S σ P a ∧
      ∀ g : Strip b, T.C.star (a*c) (aligned T I J S σ g) =
        aligned T I J S σ (g.tilt (loss J S σ P a)) := by
  classical
  let V := S.sigma (fun i => Finset.range (J i))
  let slots : (Σ _ : α, ℕ) → Jets.Slot p K := fun t => σ t.1
  obtain ⟨z, c, hz, hn, hw, hd⟩ := P.common_teich V slots 1 a
    (fun t ht => ha t.1 (Finset.mem_sigma.mp ht).1)
  simp only [V, slots, Finset.sum_sigma, Finset.prod_sigma, Finset.sum_const,
    Finset.prod_const, Finset.card_range, nsmul_eq_mul, Nat.cast_one, one_mul, pow_one] at hw hd
  have hw' (s) : P.w s z = loss J S σ P a := hw s
  have dvd (i) (hi : i ∈ S) : P.eta (σ i) ^ J i ∣ z - a*c :=
    (Finset.dvd_prod_of_mem (fun i => P.eta (σ i) ^ J i) hi).trans hd
  have eq (i) (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (hj₀ i hi).ne').trans (dvd i hi)
  have hc (i) (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c,hc,?_,?_⟩
  · simp only [loss, total, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_add, ← P.w_mul (ha i hi) (hc i hi), ← hw (σ i)]
    unfold Prism.w
    rw [eq i hi]
  · intro g
    rw [aligned, Coeff.star_finset_sup, aligned]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← congr T I (hs i hi) (hj i hi) (dvd i hi), T.jet_teich I _ _ hz hn, hw']

theorem loss_eq {t : ℝ} (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hj₀ : ∀ i ∈ S, 0 < J i) (hj : ∀ i ∈ S, 2 * J i ≤ b.n)
    (ht : 0 ≤ t)
    (exactAt : ∀ f : Strip b, f.High D t →
      (aligned T I J S σ f).cap = total J S * f.area - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D (t + loss J S σ P a)) :
    T.C.loss a (aligned T I J S σ g) = D.width * loss J S σ P a := by
  obtain ⟨c,hc,e,star⟩ := complement T I hs hj₀ hj ha
  have hn : 0 ≤ loss J S σ P a := nonneg
  apply (loss_le T I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * loss J S σ P c)
  calc
    _ = T.C.loss (a*c) (aligned T I J S σ g) := by
      rw [← mul_add, e, Coeff.loss, star,
        exactAt _ (hg.mono (le_add_of_nonneg_right hn)), exactAt _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      ring
    _ ≤ _ := (T.C.loss_mul (stable T I) ..).trans
      (add_le_add le_rfl (loss_le T I hs hj hc hg.1))


theorem peel [DecidableEq α] (J : α → ℕ) (S : Finset α) (σ : α → Jets.Slot p K)
    (x : α) (hx : (σ x).1 ≤ b.shifts) (hj : 2 * J x ≤ b.n) (g : Strip b) :
    (aligned T I J (insert x S) σ g).cap =
      (T.C.star (P.eta (σ x)^J x) (aligned T I J S σ g)).cap + J x * g.area := by
  have he : aligned T I J (insert x S) σ g =
      T.jet I (σ x) (J x) g ⊔ aligned T I J S σ g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x)^J x), T.C.ker_interval ?_ (below T I), ← kernel T I hx hj,
    cap T I hx hj, he, Coeff.star_sup, kill T I hx hj, bot_sup_eq]
  rw [he, ← kernel T I hx hj]
  exact le_sup_left

variable [LinearOrder α]

def contacts (P : Prism p K) (J : α → ℕ) (S : Finset α) (σ : α → Jets.Slot p K) : ℝ :=
    ∑ i ∈ S, ∑ k ∈ S.filter (· < i),
      (J i : ℝ) * (J k * P.w (σ i) (P.eta (σ k)))

theorem contacts_nonneg : 0 ≤ contacts P J S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..))

theorem insert_eq {x : α} (h : ∀ i ∈ S, x < i) :
    contacts P J (insert x S) σ = contacts P J S σ + loss J S σ P (P.eta (σ x) ^ J x) := by
  have nx : x ∉ S := fun h' => lt_irrefl x (h x h')
  have he : (insert x S).filter (· < x) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
    rintro ⟨rfl|hk,hk'⟩
    · exact lt_irrefl _ hk'
    · exact lt_asymm hk' (h k hk)
  rw [contacts, Finset.sum_insert nx, he, Finset.sum_empty, zero_add, contacts, loss,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.filter_insert, ite_eq_left (h i hi),
    Finset.sum_insert (fun hm => nx (Finset.mem_filter.mp hm).1), P.w_pow, add_comm]

/-- Exact cap formula for arbitrary orders on a common high profile. -/
theorem capacity (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : ∀ i ∈ S, 0 < J i) (hj : ∀ i ∈ S, 2 * J i ≤ b.n)
    (hg : g.High D (contacts P J S σ)) :
    (aligned T I J S σ g).cap = total J S * g.area - D.width * contacts P J S σ := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [aligned, total, contacts]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have hs' := fun i hi => hs i (sub hi)
    have h₀ := fun i hi => hj₀ i (sub hi)
    have hj' := fun i hi => hj i (sub hi)
    have prev g := @ih g hs' (inj.mono sub) h₀ hj'
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x)^J x) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [insert_eq hx] at hg ⊢
    rw [peel T I J S σ x (hs x mx) (hj x mx), Coeff.cap_star,
      loss_eq T I hs' h₀ hj' contacts_nonneg prev nz hg,
      prev _ (hg.mono (le_add_of_nonneg_right nonneg)), total,
      total, Finset.sum_insert nx]
    ring

/-- The same formula holds on literal arithmetic arguments when the
profile lies on a fundamental frequency interval. -/
theorem cap_literal (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : ∀ i ∈ S, 0 < J i) (hj : ∀ i ∈ S, 2 * J i ≤ b.n)
    (hg : g.High D (contacts P J S σ)) (simple : g.Simple) :
    ((aligned T I J S σ g).pull T.lit).cap =
      total J S * g.area - D.width * contacts P J S σ := by
  rw [T.cap_lit simple (below T I), capacity T I hs inj hj₀ hj hg]

#print axioms cap_literal
end ErdosWoods.Comparison.Orders.Jet
