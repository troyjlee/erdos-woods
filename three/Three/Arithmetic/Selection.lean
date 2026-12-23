import Three.Arithmetic.Realize

/-!
# Prime choice with separate budgets

The avoidance integer is allowed height kJ, where k is the original
rule bound. The geometric scale may be much larger than k.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open w357961.w903466
open w403962.w816080 (w444176 w374670 w900112 w193822 w062109 w826137
  w564372 v235887)

variable {A : v746865} {d : v622112 A}

variable {K : w444176 d T.n} {a : v235887 K T.dep T.τ}
variable {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}

variable {xs : List (Query T)}


/-- Simultaneous reduction for all lists within the query budget. -/
def Reduces {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {τ : ι → ℝ≥0} {K : w444176 d n} {a : v235887 K dep τ}
    (V : a.v295377) (δ : ℝ) : Prop :=
  ∀ (𝒲 : List (w689164 (G.v995607 dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.v783589 a.w736792) →
    (𝒲.map w756867).sum ≤ K.Q → M ≠ 0 → |(M:ℝ)| ≤ Real.exp (K.Q*K.J) →
    ∃ P ∈ K.level.w473136, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : G.w536022 dep → w080701.w131897 → ZMod ((P : ℕ) ^ n), w080701.w369767 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |w919496.val (x.eval V.w130487) -
          w919496.val (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E)| ≤
            w756867 x * δ

theorem select_reducing {δ : ℝ} (K : w444176 d T.n) (limits : K.w919035)
    (cnt : T.rules.length ≤ K.Q)
    (cap : T.k ≤ K.Q) (size : (xs.map w756867).sum ≤ K.Q)
    (small : ∀ x ∈ xs, x.v783589 (Allowed T k))
    (budget : K.Q^12 ≤ D) (slack : 2*m ≤ K.Q^60) (err : δ ≤ ε)
    (prime : ∀ (M : ℤ), (T.rules.map (·.ω)).length ≤ K.Q → M ≠ 0 →
      |(M:ℝ)| ≤ Real.exp (K.Q*K.J) → ∃ a : v235887 K T.dep T.τ, ¬ ((a.q:ℕ):ℤ) ∣ M ∧
        ∀ ω ∈ T.rules.map (·.ω), (∀ l, ω l = T.τ l ∨ ω l = 0) → a.w655499 ω)
    (choice : ∀ a : v235887 K T.dep T.τ, ∃ V : a.v295377, Reduces V δ ∧
      ∀ y e, w077423 T D K.J a.q y e → (∀ r ∈ T.rules, a.w655499 r.ω) → FitsFrame a V s k w ε y e) :
    Frames T s k w m D K.J ε xs := by
  intro M hm hM
  have sizeM : |(M:ℝ)| ≤ Real.exp (K.Q*K.J) :=
    (w403962.w188585 hM).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) limits.w705503.le))
  obtain ⟨a,hq,works⟩ := prime M
    (by rwa [List.length_map]) hm sizeM
  refine ⟨a.q,a.q.property,hq,(limits.w599225 a.q a.mem).2,?_⟩
  intro y e adm
  obtain ⟨le,all,_,_⟩ := w193822 T a D y e limits budget adm
  obtain ⟨V,reduce,fits⟩ := choice a
  obtain ⟨B,hB⟩ := fits y e adm (by
    intro r hr
    exact works r.ω (List.mem_map.mpr ⟨r,hr,rfl⟩) (fun l => (adm.wt r hr l).imp_right And.left))
  obtain ⟨P,hP,neq,avoids,X,uniform,close⟩ :=
    reduce (xs.map (·.map (send a y e))) M
      (send_valid small all) (send_width size) hm sizeM
  have : Fact (P:ℕ).Prime := ⟨P.property⟩
  have : NeZero (P:ℕ) := ⟨P.property.ne_zero⟩
  have : NeZero ((P:ℕ)^T.n) := ⟨pow_ne_zero _ P.property.ne_zero⟩
  have unit : IsUnit ((a.q:ℕ):ZMod ((P:ℕ)^T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (((Nat.coprime_primes a.q.property P.property).mpr
        (fun h => neq (Subtype.ext h.symm))).pow_right _)
  refine ⟨B,P,inferInstance,inferInstance,A.res P,K.level.w530544 P,K.w338779,
    w900112 a.q a.w734448 0 X,not_dvd_mul neq avoids,?_,
    w564372 a.w734448 0 X unit uniform,lower_scale limits slack,upper_scale limits hP,?_⟩
  · rw [limits.w877700]
    exact K.level.isExact P hP
  intro y' lift x hx
  have bound := (close _ (List.mem_map.mpr ⟨x,hx,rfl⟩)).trans
    (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _))
  rw [w935253,framed_eval X unit le lift x] at bound
  rw [hB x]
  exact bound

theorem select_with (K : w444176 d T.n) (limits : K.w919035)
    (hs : w403962.w816080.w554842 K T.dep T.τ) (cnt : T.rules.length ≤ K.Q)
    (cap : T.k ≤ K.Q) (size : (xs.map w756867).sum ≤ K.Q)
    (small : ∀ x ∈ xs, x.v783589 (Allowed T k))
    (budget : K.Q^12 ≤ D) (slack : 2*m ≤ K.Q^60) (err : 6/(K.Q:ℝ)^4 ≤ ε)
    (prime : ∀ (M : ℤ), (T.rules.map (·.ω)).length ≤ K.Q → M ≠ 0 →
      |(M:ℝ)| ≤ Real.exp (K.Q*K.J) → ∃ a : v235887 K T.dep T.τ, ¬ ((a.q:ℕ):ℤ) ∣ M ∧
        ∀ ω ∈ T.rules.map (·.ω), (∀ l, ω l = T.τ l ∨ ω l = 0) → a.w655499 ω)
    (choice : ∀ a : v235887 K T.dep T.τ, Nonempty a.v295377)
    (fits : ∀ (a : v235887 K T.dep T.τ) (V : a.v295377) y e,
      w077423 T D K.J a.q y e → (∀ r ∈ T.rules, a.w655499 r.ω) → FitsFrame a V s k w ε y e) :
    Frames T s k w m D K.J ε xs := by
  refine select_reducing K limits cnt cap size small budget slack err prime ?_
  intro a
  obtain ⟨V⟩ := choice a
  exact ⟨V,V.w756131 limits hs,fits a V⟩

theorem select_frames (K : w444176 d T.n) (hK : K.w141924)
    (hs : w403962.w816080.w554842 K T.dep T.τ) (cnt : T.rules.length ≤ K.Q)
    (cap : T.k ≤ K.Q) (size : (xs.map w756867).sum ≤ K.Q)
    (small : ∀ x ∈ xs, x.v783589 (Allowed T k))
    (budget : K.Q^12 ≤ D) (slack : 2*m ≤ K.Q^60) (err : 6/(K.Q:ℝ)^4 ≤ ε)
    (fits : ∀ (a : v235887 K T.dep T.τ) (V : a.v295377) y e,
      w077423 T D K.J a.q y e → (∀ r ∈ T.rules, a.w655499 r.ω) → FitsFrame a V s k w ε y e) :
    Frames T s k w m D K.J ε xs := by
  exact select_with K hK.w322204 hs cnt cap size small budget slack err
    (hK.w839287 hs (T.rules.map (·.ω))) (fun a => a.w154611 hK hs) fits

theorem approximate (K : w444176 d T.n) (hK : K.w141924) (hk : Bounded T s k)
    (hu : k ≤ u) (hr : K.Q = rate u) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
    (budget : K.Q^12 ≤ D) (pay : k^5*m ≤ u^6)
    (small : ∀ x ∈ xs, x.v783589 (Allowed T k))
    (size : (xs.map w756867).sum ≤ width k) :
    Frames T s k (width k) m D K.J (delta u) xs := by
  obtain ⟨hs,cnt,_⟩ := w062109 (K:=K) (w510588 (bounded_mono hu hk)) hr narrow
  have one : 1 ≤ k := Nat.le_trans hk.wf.card.2.2 hk.k
  have cap : width k ≤ K.Q := by
    rw [hr]
    exact (width_mono hu).trans (Nat.mul_le_mul_right _ (by decide : 35 ≤ 100))
  have bound : T.k ≤ K.Q := hk.k.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 35)).trans cap))
  exact select_frames K hK hs cnt bound (size.trans cap) small budget
    (by rw [hr];exact lattice_lower one hu pay) (by rw [hr];exact reduction_cost (one.trans hu))
    (fun a V _ _ => fits_frame a V hK hk hu hr narrow budget)

#print axioms approximate
end ErdosWoods.Three.Arithmetic
