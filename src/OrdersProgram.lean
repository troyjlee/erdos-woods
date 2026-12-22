import OrdersRooms

/-!
# Short simultaneous rows on a denominator ledger

These boxes use the existing adelic rank-two Minkowski bound in
Beal.NeutralSubstitution. Only the fixed flag places consume its
rounding allowance. At a resonant place the allowed denominator is an
integral power of the underlying rational prime.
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

structure Program (K : Type) [Field K] [NumberField K] (ι : Type) where
  ledger : Ledger ι
  S : Finset (FinPlace K)
  U : FinPlace K → Anchor K
  q : ι → ℕ
  G : ι → FinPlace K → Pairing K
  integral : ∀ i (v : FinPlace K) a b, v.abv (G i v a b) ≤ 1
  unit : ∀ᶠ v : FinPlace K in cofinite, ∀ i, v.abv (G i v).det = 1

namespace Program
variable (U : Program K ι) {x y : Row K} {d : ℝ}

def shift := ∑ v ∈ U.S, v.place.weight * (U.U v).shift

def part := finitePart U.S (fun v => (U.U v).shift)

omit [Fintype ι] in
theorem mean : HasMean U.part U.shift := finitePart_mean ..

def CanUse (D : Band) (v : FinPlace K) (x : Row K) : Prop :=
  (∀ k, v.abv (x k) ≤ 1) ∨ ∃ i, v.resPrime ∈ U.ledger.primes D i ∧
    (venue (U.G i v) (U.q i) v).Contains v x

structure Ready (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  small (v : InfinitePlace K) (i : Fin 2) : v (x i) ≤ exp (-D.hi * d)
  anchor : ∀ v ∈ U.S, ((U.U v).room D).Contains v x
  away : ∀ v ∉ U.S, U.CanUse D v x

variable {U}

omit [Fintype ι] in
theorem Ready.narrow {D' : Band} (hx : U.Ready d D x) (hd : 0 ≤ d)
    (h : D' ≤ D) : U.Ready d D' x where
  ne := hx.ne
  small v i := (hx.small v i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp h).2) hd))
  anchor v hv := (U.U v).refine_at h (hx.anchor v hv)
  away v hv := by
    rcases hx.away v hv with a|⟨i,hi,ok⟩
    · exact Or.inl a
    · exact Or.inr ⟨i,U.ledger.persistent h i hi,ok⟩

theorem CanUse.bound (hx : U.CanUse D v x) (k : Fin 2) :
    v.abv (x k) ≤ exp (U.ledger.rate U.q D v.place) := by
  rcases hx with h|⟨i,hi,ok⟩
  · exact (h k).trans (one_le_exp_iff.mpr (U.ledger.rate_nonneg U.q _))
  rw [U.ledger.on U.q hi]
  exact venue.bound _ _ (U.integral i v) ok k

variable (U)

theorem start :
    ∃ C B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ d : ℝ,
      C - (U.ledger.total U.q D + (D.lo-D.hi) * U.shift) / 2 ≤ -D.hi * d →
      ∃ x, U.Ready d D x := by
  obtain ⟨C,hC⟩ := Box.minkowski _ U.S.finite_toSet
  have away := U.S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨B,hB⟩ := U.ledger.regular (away.and U.unit)
  refine ⟨C,B,fun D hd d h => ?_⟩
  have build (w : FinPlace K) :
      ∃ F : Box K, F.UnitDet w ∧ (w ∉ U.S → F.Exact w) ∧
        U.ledger.rate U.q D w.place + (D.lo-D.hi) * U.part w.place ≤ F.vol ∧
        (w ∉ U.S → (∀ i, w.resPrime ∉ U.ledger.primes D i) → F = Box.std) ∧
        (∀ x, F.Contains w x → w ∈ U.S → ((U.U w).room D).Contains w x) ∧
        (∀ x, F.Contains w x → w ∉ U.S → U.CanUse D w x) := by
    by_cases off : ∀ i, w.resPrime ∉ U.ledger.primes D i
    · rw [U.ledger.off U.q off,zero_add]
      rw [show U.part w.place = U.part (.fin w) from rfl]
      by_cases hw : w ∈ U.S
      · exact ⟨(U.U w).room D,(U.U w).unit ..,by simp [hw],
          by simp [part,finitePart,hw,Anchor.size],by simp [hw],fun _ hx _ => hx,by simp [hw]⟩
      · exact ⟨Box.std,by simp,by simp,by simp [part,finitePart,hw],
          fun _ _ => rfl,by simp [hw],fun _ hx _ => Or.inl (Box.integral_std w hx)⟩
    push Not at off
    obtain ⟨i,hi⟩ := off
    obtain ⟨hn,hu⟩ := hB D hd w i hi
    change w ∉ U.S at hn
    refine ⟨venue (U.G i w) (U.q i) w,venue.unit _ _ (hu i),fun _ => venue.exact _ _ w,?_,
      fun _ contra => (contra i hi).elim,fun _ _ hw => (hn hw).elim,
      fun _ hx _ => Or.inr ⟨i,hi,hx⟩⟩
    rw [U.ledger.on U.q hi,venue.size,show U.part w.place = 0 from ite_eq_right hn]
    simp
  choose F hu he hv hs hf hl using build
  obtain ⟨x,hx,hf',hi⟩ := hC F
    ((away.and (U.ledger.finite D)).mono (fun w h => hs w h.1 h.2))
    hu he ((U.ledger.mean U.q D).add (U.mean.const_mul (D.lo-D.hi))) hv
    (fun w => by simp [Ledger.idle,part,finitePart])
  exact ⟨x,hx,fun v i => (hi v i).trans (exp_le_exp.mpr h),
    fun v => hf v x (hf' v),fun v => hl v x (hf' v)⟩

end Program
#print axioms Program.start
end ErdosWoods.Comparison.Orders.Discount
