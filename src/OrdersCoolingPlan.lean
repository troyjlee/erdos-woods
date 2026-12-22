import OrdersD3

/-!
# One cooling budget for many independent pole orders

A slightly larger enclosing band covers all primes at which a pole
can contribute a denominator. We shrink the headroom by the largest
order before applying the prime-sum estimate for that band. The common
charge is linear in the number of bands, regardless of how many basis
vectors share one band.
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
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}

variable [IsGalois ℚ K]

omit [Fintype r] [IsGalois ℚ K] in
theorem Pole.Resonates.enclosed {a : Pole K r} {σ : Gal(K/ℚ)} {E : Band}
    (h : a.Resonates v σ D) (h₁ : E.lo ≤ a.band.lo) (h₂ : a.band.hi < E.hi) :
    v.resPrime ∈ denominators E D := by
  have sub : D ≤ a.band.scale _ (prime_pos v.resPrime) := by
    change Set.Ico D.lo D.hi ⊆ _
    exact fun u hu => (Band.mem_scale _ _ (prime_pos v.resPrime)).mpr (h.2 u hu)
  apply mem_denominators.mpr
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (prime_pos _).le).trans (Band.le_iff.mp sub).1,
    (Band.le_iff.mp sub).2.trans_lt (mul_lt_mul_of_pos_left h₂ (prime_pos _))⟩

omit [Fintype r] [IsGalois ℚ K] in
theorem Expansion.necessary {f : Form K r} {P₀ : Set (Pole K r)} {σ : Gal(K/ℚ)}
    (h : Expansion P₀ v σ D f) (h' : ¬ ∀ i, v.abv (f.value i) ≤ 1) :
    ∃ z ∈ P₀, z.Resonates v σ D := by
  obtain ⟨p,hp,ha,c,u,hs,-,eq⟩ := h
  by_contra no
  refine h' fun i => ?_
  rw [eq,Finset.sum_eq_zero (s:=Finset.univ) (fun j _ => ?_),add_zero]
  · exact hs i
  · exact (no ⟨p j,hp j,ha j⟩).elim

namespace Family

def Bounded (P₀ : ∀ j, Set (Pole K (I j))) : Prop :=
  ∃ (E : Band) (N : ℝ), 0 < N ∧ ∀ j, ∀ z ∈ P₀ j,
    E.lo ≤ z.band.lo ∧ z.band.hi < E.hi ∧ z.order ≤ N

omit [IsGalois ℚ K] [∀ j, Fintype (I j)] in
theorem bounded_of_finite [Fintype J] {P₀ : ∀ j, Set (Pole K (I j))}
    (h : ∀ j, (P₀ j).Finite) : Bounded P₀ := by
  let _ (j : J) : Finite (P₀ j) := (h j).to_subtype
  let ht (z : Σ j, P₀ j) := (z.2.val.band.lo)⁻¹ + z.2.val.band.hi + z.2.val.order
  obtain ⟨B,hB⟩ := (Set.finite_range ht).bddAbove
  let N := 2 + |B|
  have hN : 0 < N := by unfold N; positivity
  have h₁ : 1 < N := by unfold N; linarith [abs_nonneg B]
  refine ⟨⟨N⁻¹,N,inv_pos.mpr hN,(inv_lt_one_of_one_lt₀ h₁).trans h₁⟩,N,hN,
    fun j z hz => ?_⟩
  have H : z.band.lo⁻¹ + z.band.hi + z.order < N :=
    (hB (Set.mem_range_self ⟨j,⟨z,hz⟩⟩)).trans_lt (by unfold N; linarith [le_abs_self B])
  have lo := inv_pos.mpr z.band.pos
  have hi := z.band.hi_pos
  have ho : (0:ℝ) ≤ z.order := Nat.cast_nonneg _
  have hb : z.band.lo⁻¹ ≤ N := by linarith
  exact ⟨by simpa using one_div_le_one_div_of_le lo hb,by dsimp; linarith,by linarith⟩

omit [IsGalois ℚ K] in
theorem budget [Fintype J] {P₀ : ∀ j, Set (Pole K (I j))} (hpnt : PrimeEstimate.Result)
    (hb : Bounded P₀) {δ : ℝ} (hδ : 0 < δ) {G : FinPlace K → Prop}
    (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0:ℝ), ∃ B : ℝ, ∀ {p : Nat.Primes} (R : AuxRows K I p),
      (∀ j σ i, B ≤ (R.part j σ i).lo) →
      ∃ a : FinPlace K → ℝ, (∀ v, a v ∈ Set.Icc (0:ℝ) 1) ∧
        (∀ V : Finset (FinPlace K), ∑ v ∈ V, v.place.weight * a v ≤ C * R.m) ∧
        ∀ v, (0 < a v → G v) ∧
          ((∀ j σ i k, Expansion (P₀ j) v σ (R.part j σ i) (R.row j σ i k)) →
            Afford R P₀ v δ (a v)) := by
  obtain ⟨E,N,hN,h⟩ := hb
  obtain ⟨c,hc,B,select⟩ := cooling_plan hpnt E (div_pos hδ hN) hG
  refine ⟨c * ((Fintype.card J + 1:ℝ) * Fintype.card Gal(K/ℚ)),by positivity,B,
    fun {p} R ht => ?_⟩
  let e := Fintype.equivFin (J × Gal(K/ℚ) × Fin R.m)
  let D := fun l => R.part (e.symm l).1 (e.symm l).2.1 (e.symm l).2.2
  obtain ⟨Z⟩ := select _ D (fun _ => ht _ _ _)
  let a (v : FinPlace K) := if G v then Z.scale v else 0
  refine ⟨a,fun v => ?_,fun V => ?_,fun v => ⟨?_,?_⟩⟩
  · dsimp [a]
    split
    · exact Z.range v
    · exact ⟨le_rfl,zero_le_one⟩
  · refine le_trans (b:=∑ v ∈ V, v.place.weight * Z.scale v)
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
        v.place.weight_pos.le) ((Z.cost V).trans ?_)
    · unfold a
      split
      · exact le_rfl
      · exact (Z.range v).1
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    nlinarith [mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card Gal(K/ℚ))))
      (Nat.cast_nonneg (α:=ℝ) R.m)]
  · intro hv
    by_contra hn
    simp [a,hn] at hv
  intro expand j σ i k
  by_cases integral : ∀ e, v.abv ((R.row j σ i k).value e) ≤ 1
  · exact Or.inl integral
  have active z (hz : z ∈ P₀ j) (hr : z.Resonates v σ (R.part j σ i)) :
      v.resPrime ∈ denominators E (R.part j σ i) :=
    hr.enclosed (h j z hz).1 (h j z hz).2.1
  obtain ⟨z,hz,hr⟩ := (expand j σ i k).necessary integral
  obtain ⟨good,eq⟩ := Z.hits v (e (j,σ,i)) (by simpa [D] using active z hz hr)
  have ha : a v = cooling E (δ/N) v.resPrime := by simpa [a,good] using eq
  refine Or.inr ⟨ha.symm ▸ cooling_pos (div_pos hδ hN),expand j σ i k,?_⟩
  intro w hw hr u hu
  have hu' := (R.part j σ i).pos.trans_le hu.1
  have hle : (w.order:ℝ) ≤ N * 2 := (h j w hw).2.2.trans (by linarith)
  calc
    _ ≤ N * (2 * log v.resPrime.val / u) := by
      unfold Pole.amount
      rw [←mul_div_assoc,←mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (prime_log_pos _).le) hu'.le
    _ ≤ N * (cooling E (δ/N) v.resPrime * (δ/N)) :=
      mul_le_mul_of_nonneg_left (cooling_budget (div_pos hδ hN) (active w hw hr) hu) hN.le
    _ = a v * δ := by rw [ha]; field_simp

end Family
#print axioms Family.budget
end ErdosWoods.Comparison.Orders.Discount
