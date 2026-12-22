module
public import OAI.NumberTheory.Beal.Width.Shape
import all OAI.NumberTheory.Beal.Width.Shape

/-!
# Compatible shaping for many prescribed rates

The same auxiliary prime and the same matrix size must work at all the
leaves, even if their assigned rates differ. We vary the radius of the
lattice search with the rate. A product of blocks clears the common
denominator in the cardinality estimate before random projection.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {q d m D : ℕ}
  {B L W C : ℝ}
local notation "eK" => finrank ℚ K
local notation "ΣK" => K →+* ℂ

@[expose] public section

structure Shaper (v : FinPlace K) (D q d : ℕ) where
  M : Matrix (Fin q) (Fin q) (𝓞 K)
  signal : (Fin d → Res v) → Fin q → 𝓞 K
  target x (i : Fin q) :
    Res.red v ((M *ᵥ signal x) i) = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i

structure Shaper.Bounds (S : Shaper v D q d) (B C w ε : ℝ) : Prop where
  mat i : Small C (S.M i)
  signal x : Small C (S.signal x)
  power_le : 𝔼 x, power B (S.signal x) ≤ exp (w + sphereTerm K + ε) ^ 2

end

private theorem block {k c : ℕ}
    (hm : 0 < m) (hL : 1 ≤ L) (S : Finset (Fin q → 𝓞 K))
    {t : ℝ} (ht : t^m = exp (start v)^c)
    (hs : L * (t ^ (2*eK)) ^ k ≤ S.card)
    (hp : ∀ x ∈ S, power B x ≤ W^2)
    (hq : ∀ x ∈ S, Small C x) :
    Nonempty (Candidates v B L W C (m*q) (c*k)) := by
  let e : Fin (m*q) ≃ Fin m × Fin q := finProdFinEquiv.symm
  let vec (x : Fin m → S) (i : Fin (m*q)) := ((x (e i).1).val (e i).2)
  have hi : Function.Injective vec := by
    intro x y h
    funext j
    apply Subtype.ext
    funext l
    simpa [vec] using congrFun h (e.symm (j,l))
  refine ⟨⟨_,⟨vec,hi⟩,?_,fun x i => hq _ (x _).property _,?_⟩⟩
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
    have ht' : (t ^ (2*eK)) ^ k = (t ^ 2) ^ (eK*k) := by rw [←pow_mul,←pow_mul,mul_assoc]
    have hu : 0 ≤ (t ^ (2*eK)) ^ k := by rw [ht']; positivity
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by linarith) hu) hs m)
    rw [mul_pow,←pow_mul,←pow_mul,←start_pow,←pow_mul,
      show 2*eK*(k*m) = m*(2*eK*k) by ring,
      pow_mul t, ht, ←pow_mul, show c*(2*eK*k) = 2*eK*(c*k) by ring]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hL hm.ne') (by positivity)
  · intro x
    let : NeZero m := ⟨hm.ne'⟩
    calc
      _ = 𝔼 j, power B (x j).val := by
        unfold power
        rw [← Finset.expect_product' (ι := Fin m), Finset.univ_product_univ]
        exact Fintype.expect_equiv e _ _ (fun i => rfl)
      _ ≤ _ := Finset.expect_le Finset.univ_nonempty (fun _ _ => hp _ (x _).property)

private theorem spheres {J : Type} [Finite J] (c : J → ℕ)
    (hm : 0 < m) (h : ∀ j, 0 < c j ∧ c j ≤ m)
    (hD : 0 < D) (hB : 0 ≤ B) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
    ∃ C : ℝ, 0 ≤ C ∧ 2*C < exp (start v)^2 ∧
    ∃ k : ℕ, 0 < k ∧ ∀ j, Nonempty (Candidates v B L
      (exp (start v * c j / m) * exp (sphereTerm K + ε)) C (m*(2*k)) (c j*k)) := by
  obtain ⟨k,hk,hs⟩ := exists_sphere_block K (half_pos hε) (zero_le_one.trans hL)
  let A := exp (sphereTerm K + ε / 2)
  let C := A * √(((2 * k : ℕ) : ℝ) * eK)
  have hA : A < exp (sphereTerm K + ε) := exp_lt_exp.mpr (by linarith)
  have hlarge := (enlarge (exp_pos _) hA B C).and hs
  let scale (t : ℝ) (j : J) := t ^ ((c j : ℝ) / m)
  have hx (j : J) : Tendsto (fun t => scale t j) atTop atTop :=
    tendsto_rpow_atTop (by have := (h j).1; positivity)
  obtain ⟨v,hv,hu,hvC,hs'⟩ := choose_prime (K:=K) hD
    ((eventually_ge_atTop (1:ℝ)).and ((eventually_gt_atTop (2*C)).and
      (eventually_all.mpr fun j => (hx j).eventually hlarge)))
  have hn : 0 ≤ C := by unfold C A; positivity
  refine ⟨v,hv,exp (start v)*C,by positivity,?_,k,hk,fun j => ?_⟩
  · rw [mul_left_comm,pow_two]
    exact mul_lt_mul_of_pos_left hvC (exp_pos _)
  · let t := exp (start v * c j / m)
    have ht : scale (exp (start v)) j = t := by
      unfold scale t
      rw [← exp_mul, mul_div_assoc]
    have le : t ≤ exp (start v) := by
      unfold t
      apply exp_le_exp.mpr
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (h j).2) (one_le_exp_iff.mp hu)
    have he := hs' j
    rw [ht] at he
    obtain ⟨he,S,hS,hz⟩ := he
    have hsmall (x) (hx : x ∈ S) : Small (t*C) x := by
      unfold C
      rw [← mul_assoc]
      exact small_of_ms (by unfold A t; positivity) (hz x hx)
    have : NeZero (2*k) := ⟨by positivity⟩
    refine block hm hL S (t:=t) ?_ hS.le (fun x hx => ?_) (fun x hx i σ =>
      (hsmall x hx i σ).trans (mul_le_mul_of_nonneg_right le hn))
    · unfold t
      rw [←exp_nat_mul,←exp_nat_mul]
      congr 1
      field_simp
    · exact (power_bound hB (hsmall x hx)).trans ((add_le_add_left (hz x hx) _).trans he)

/-- The residue vector at each leaf occupies its own prescribed number
of positions in a common block. One prime and one coordinate bound
work for every multiple of the block length. -/
public theorem shapers {J : Type} [Finite J] (c : J → ℕ)
    (hm : 0 < m) (h : ∀ j, 0 < c j ∧ c j ≤ m)
    (hD : 0 < D) (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : FinPlace K, (D : 𝓞 K) ∉ v.asIdeal ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, 0 < k ∧
      ∀ a : ℕ, 0 < a → ∀ j, ∃ S : Shaper v D (a*(m*(2*k))) (a*(c j*k)),
        S.Bounds B C (start v * c j / m) ε := by
  obtain ⟨L,hL,hLe⟩ : ∃ L : ℝ, 2 < L ∧ 1 + 3 * L⁻¹ ≤ exp ε := by
    obtain ⟨L,h⟩ := exists_gt (max 2 (3 / (exp ε - 1)))
    obtain ⟨hl,hr⟩ := max_lt_iff.mp h
    refine ⟨L,hl,?_⟩
    rw [←div_eq_mul_inv,add_comm,←le_sub_iff_add_le,div_le_iff₀ (two_pos.trans hl),mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hε))).mp hr).le
  obtain ⟨v,hv,C,hC,hshort,k,hk,hs⟩ := spheres (K:=K) c hm h hD hB
    (one_lt_two.trans hL).le (half_pos hε)
  obtain ⟨R,hR⟩ := lift_matrix hv
  refine ⟨v,hv,max R (2*C),le_max_of_le_right (by positivity),k,hk,fun a ha j => ?_⟩
  obtain ⟨s⟩ := hs j
  obtain ⟨s'⟩ := s.repeatBlock (one_lt_two.trans hL).le ha
  obtain ⟨T,f,hf,hsmall,hp⟩ := s'.encode hB hL hC hshort
  obtain ⟨M,hM,hdvd,ht⟩ := hR T
  refine ⟨⟨M,f,fun x i => by rw [ht,hf],hdvd⟩,fun i j σ => le_max_of_le_left (hM i j σ),
    fun x i σ => le_max_of_le_right (hsmall x i σ),
    hp.trans ((mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans_eq ?_)⟩
  rw [← exp_add,←exp_nat_mul,←exp_nat_mul,←exp_add]
  congr 1
  push_cast
  ring

#print axioms shapers
end ErdosWoods.Comparison.Orders.Tree.Residue
