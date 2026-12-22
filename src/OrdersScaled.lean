import OrdersPartition
import OrdersMarkers
import OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.Lower

/-!
# The local capacity identity in every actual scaled model

The same arithmetic prism and pivot history work at every positive scale.
Only the frame, which must represent the realized profile in the given
scaled model, is chosen after the band data.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem arithmetic_prism [IsGalois ℚ K] (v : FinPlace K) :
    ∃ P, Available v P := by
  have := Cone.costs
  have := bose
  have := profiles
  exact Jets.lower K (prisms K) v

variable {α : Type} {S : Finset α}

theorem on_sup {ι : Type} {p : Nat.Primes} {b : Budget p}
    {D : Band} {f : ι → Strip b} {S : Finset ι}
    (h : ∀ i ∈ S, (f i).On D) : (S.sup f).On D := by
  classical
  induction S using Finset.induction with
  | empty => simp [Strip.On]
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem high_rect {p : Nat.Primes} {b : Budget p} {D : Band} {t u : ℝ}
    (h : (Strip.rect b D t).Flat D t) (hu : u ≤ D.lo * t) :
    (Strip.rect b D t).High D u := by
  refine ⟨h.onBand, fun r hr => ?_⟩
  rw [h.of_mem hr]
  exact hu.trans (mul_le_mul_of_nonneg_right hr.1 h.1)

structure Panels (P : Prism v.resPrime K) (α : Type) where
  parts : Finset α
  base : Band
  period : Period v.resPrime base
  band : α → Band
  under : ∀ a ∈ parts, band a ≤ base
  apart : ∀ a ∈ parts, ∀ c ∈ parts, a ≠ c → Disjoint (band a : Set ℝ) (band c : Set ℝ)
  matrix : α → Jets.Slot v.resPrime K → Pairing P.R
  det : ∀ a ∈ parts, ∀ i, P.ev i (matrix a i).det ≠ 0
  main : α → List (Jets.Slot v.resPrime K)
  offset : α → List (Jets.Slot v.resPrime K)

namespace Panels
variable (R : Panels (v := v) P α)

def HistoryAt (x : α → ℝ) :=
  ∀ a ∈ R.parts, ∃ N y, History P (R.matrix a) (R.main a) N (x a) y

theorem exists_history : ∃ x, R.HistoryAt x := by
  have ex (a : α) :
      ∃ x, a ∈ R.parts → ∃ N y, History P (R.matrix a) (R.main a) N x y := by
    by_cases h : a ∈ R.parts
    · obtain ⟨N,x,y,hh⟩ := history_exists P (R.matrix a) (R.det a h) (R.main a)
      exact ⟨x, fun _ => ⟨N,y,hh⟩⟩
    exact ⟨0,fun h' => False.elim (h h')⟩
  choose x hx using ex
  exact ⟨x,hx⟩

def test (T : Frame Z.series P b) (I : Sector) (n : ℕ) (t : α → ℝ) :=
  (R.parts.sup fun a => gallery T I (R.matrix a) (R.main a) (R.offset a) n
    (Strip.rect b (R.band a) (t a))).pull (literals T (Rows n))

def mass (n : ℕ) (t x : α → ℝ) : ℝ :=
  ∑ a ∈ R.parts, (volumeWeight (R.main a) (R.offset a) n * ((R.band a).len * t a) -
    (R.band a).width * expense P (R.matrix a) (R.main a) (R.offset a) (x a) n)

theorem cap_test {t x : α → ℝ} {n : ℕ} (hx : R.HistoryAt x)
    (he : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hs : ∀ a ∈ R.parts, ∀ s ∈ R.main a ++ R.offset a, s.1 ≤ b.shifts)
    (hb : ∀ a ∈ R.parts, 2*(n*(R.main a).length+(R.offset a).length) ≤ b.n)
    (hu : ∀ a ∈ R.parts, expense P (R.matrix a) (R.main a) (R.offset a) (x a) n ≤
      (R.band a).lo * t a)
    (T : Frame Z.series P b) (I : Sector) : (R.test T I n t).cap = R.mass n t x := by
  let w := fun a => Strip.rect b (R.band a) (t a)
  have h : (R.parts.sup w).Simple :=
    ⟨R.base,R.period,on_sup fun a ha => (he a ha).onBand.mono (R.under a ha)⟩
  refine Eq.trans (partition T I n w R.band R.main R.offset R.matrix x hx R.det hs hb
    (fun a ha => high_rect (he a ha) (hu a ha)) h
    (fun a ha c hc hne => (he a ha).onBand.disjoint (he c hc).onBand (R.apart a ha c hc hne))) ?_
  exact Finset.sum_congr rfl fun a ha => by rw [show (w a).area = _ from (he a ha).area]

def shiftsNeeded (a : α) :=
  (R.main a ++ R.offset a).toFinset.sup Prod.fst

def precisionNeeded (n : ℕ) (a : α) := 2*(n*(R.main a).length+(R.offset a).length)

def energyNeeded (t : α → ℝ) :=
  ∑ a ∈ R.parts, (R.band a).hi * t a

theorem exists_frame (hav : Available v P) (Z : ScaledModel v κ) (hk : 0 < κ)
    {t x : α → ℝ} {n : ℕ} (hx : R.HistoryAt x) (ht : ∀ a ∈ R.parts, 0 ≤ t a)
    (hu : ∀ a ∈ R.parts, expense P (R.matrix a) (R.main a) (R.offset a) (x a) n ≤
      (R.band a).lo * t a) :
    ∃ (b : Budget v.resPrime) (T : Frame Z.series P b), Ready T ∧
      (∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a)) ∧
      (∀ a ∈ R.parts, ∀ s ∈ R.main a ++ R.offset a, s.1 ≤ b.shifts) ∧
      (∀ a ∈ R.parts, R.precisionNeeded n a ≤ b.n) ∧
      ∀ I : Sector, (R.test T I n t).cap = R.mass n t x := by
  obtain ⟨b,T,hr,he,hs,hb⟩ := available hav Z hk (R.energyNeeded t)
    (R.parts.sup R.shiftsNeeded) (R.parts.sup (R.precisionNeeded n))
  have hf (a) (ha : a ∈ R.parts) :
      (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a) := by
    apply Strip.rect_flat (ht a ha)
    refine le_trans (Finset.single_le_sum (f := fun i => (R.band i).hi * t i) ?_ ha) he
    exact fun i hi => mul_nonneg ((R.band i).pos.trans (R.band i).lt).le (ht i hi)
  have hg (a) (ha : a ∈ R.parts) (s) (hs' : s ∈ R.main a ++ R.offset a) :
      s.1 ≤ b.shifts :=
    le_trans (Finset.le_sup (f := Prod.fst) (List.mem_toFinset.mpr hs'))
      ((Finset.le_sup (f := R.shiftsNeeded) ha).trans hs)
  have hp (a) (ha : a ∈ R.parts) : R.precisionNeeded n a ≤ b.n :=
    (Finset.le_sup (f := R.precisionNeeded n) ha).trans hb
  exact ⟨b,T,hr,hf,hg,hp,fun I => R.cap_test hx hf hg hp hu T I⟩

end Panels
#print axioms arithmetic_prism
#print axioms Panels.exists_frame
end ErdosWoods.Comparison.Orders.Jet
