import P.M85002

/-!
# Interpolation on an integral line in depth two

We specialize the elimination and differential-ideal estimates of Project 11
(M00775, M21694, M93701). The first elimination removes only the second
Witt coordinate. Its auxiliary factor needs to be at most p but need not
be the factor used in the subsequent determinant estimate. Spending
a smaller order at that step leaves the square (2 M + 1)² in place of
(4 M + 1)², under the auxiliary prime bound stated below.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Finsupp w439130.w846084 w357961.w560388.w846893

private theorem detPower : w342158 :=
  w712777 (w657301 w877589 w934703 w053693 (w604025 w992386 w464224)) w417270

private theorem dropOne : w491570 :=
  w101763 w150834 w053693 w760574 w105064 detPower w547751
    (w770320 w105064) w336557

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]

private theorem eliminate {Q : v129527 K (w158898 1 2)} {γ d δ f e : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ w271546 p _ K 1 (γ:ℝ))
    (hd : 0 < d) (hδ : 0 < δ) (hdγ : d ≤ γ) (hδγ : δ ≤ γ)
    (hf : γ + 1 ≤ f*d) (he : γ + 1 ≤ e*δ) (hp : f ≤ p) :
    ∃ (ρ : ℕ) (R : v129527 K (w158898 1 2)), 0 < ρ ∧ R ≠ 0 ∧
      R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ w652669 p (2*d + δ) Q ^ ρ ∧ R ∈ w271546 p _ K 1 (γ * e * ρ : ℕ) := by
  let y : v973332 (w158898 1 2) := ⟨(0,1),by decide⟩
  let S := (Set.univ : Set (v973332 (w158898 1 2))) \ {y}
  have eq : S = {v | v.1.2 = 0} := by
    ext v
    change (_ ∧ v ≠ y) ↔ v.1.2 = 0
    have hi : v.1.2 < 2 := v.2
    refine ⟨fun h => ?_,fun h => ⟨Set.mem_univ _,?_⟩⟩
    · by_contra bad
      exact h.2 (Subtype.ext (Prod.ext (Subsingleton.elim ..)
        (show v.1.2 = 1 by omega)))
    · rintro rfl
      exact one_ne_zero h
  have start : w472901 (w652669 p 0 Q) Set.univ :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [v957260], by rw [w379477]; rfl⟩,
     hQ, by simp [MvPolynomial.supported_univ]⟩
  have first : w472901 (w652669 p (0 + 2*d) Q) S :=
    dropOne p K 1 1 Set.univ y Q 0 γ d f (fun _ _ _ _ _ => trivial)
      (show 1 ≠ (0:ℕ) by decide) hγ hd hdγ hf (by simpa) start
  have closed : v696127 S := by
    rw [eq]
    intro v hv u _ hu
    change v.1.2 = 0 at hv
    exact Nat.eq_zero_of_le_zero (hu.trans hv.le)
  obtain ⟨ρ,R,hρ,hR,supp,mem,deg⟩ :=
    detPower p K 1 1 S Q (0+2*d) γ δ e closed hγ hδ hδγ he first
  have count : Sᶜ.ncard = 1 := by simp [S,← Set.compl_eq_univ_sdiff]
  rw [count,Nat.factorial_one,mul_one,pow_one] at deg
  rw [zero_add] at mem
  rw [eq] at supp
  exact ⟨ρ,R,hρ,hR,supp,mem,deg⟩

omit [IsAlgClosed K] [CharP K p] in
private theorem degree_pow {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep} {γ : ℝ}
    (h : Q ∈ w271546 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ w271546 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w294710 ih h

omit [IsAlgClosed K] [CharP K p] in
private theorem order_pow {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep} {θ : ℝ}
    (h : Q ∈ w518310 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ w518310 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w545178 ih (w910113.2 fun a ha => (w230301.1 h a ha).le)

/-- The small order d is used in the first elimination, and the
remaining order δ is used twice, for the determinant and the zeros. -/
private theorem orders {θ : ℝ} {M : ℕ} (hM : 0 < M) (ht : 0 < θ) :
    ∃ i γ d δ : ℕ, 1 ≤ i ∧ 0 < d ∧ 0 < δ ∧ d ≤ γ ∧ δ ≤ γ ∧
      M * (i * θ) ≤ (γ:ℝ) ∧ 2*d + δ + (δ:ℝ) ≤ i*θ ∧
      γ + 1 ≤ (16*M*(2*M+1))*d ∧ γ+1 ≤ (2*M+1)*δ := by
  let i := ⌈(32 * (M:ℝ)) / θ⌉₊
  have big : 32*(M:ℝ) ≤ i*θ := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hi : 1 ≤ i := by
    by_contra! h
    rw [show i = 0 by omega,Nat.cast_zero,zero_mul] at big
    have : (0:ℝ) < M := by exact_mod_cast hM
    linarith
  let x := ⌊i*θ/2⌋₊
  have hx : (x:ℝ) ≤ i*θ/2 := Nat.floor_le (by positivity)
  have hx' : i*θ/2 < (x:ℝ)+1 := Nat.lt_floor_add_one _
  have low : 16*M ≤ x := Nat.le_floor (by push_cast; linarith only [big])
  let d := x/(8*M)
  let δ := x-d
  let γ := ⌈M*(i*θ)⌉₊
  have hγ : M*(i*θ) ≤ (γ:ℝ) := Nat.le_ceil _
  have cap : (γ:ℝ) < M*(i*θ)+1 := Nat.ceil_lt_add_one (by positivity)
  have a : d*(8*M) ≤ x := Nat.div_mul_le_self _ _
  have b : x < (d+1)*(8*M) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*M)).mp (Nat.lt_succ_self _)
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have dsmall : (2*M+1)*d ≤ x/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [mul_comm _ d,mul_assoc]
    exact (Nat.mul_le_mul_left d (show (2*M+1)*2 ≤ 8*M by omega)).trans a
  have dadd : δ + d = x := Nat.sub_add_cancel (Nat.div_le_self ..)
  have δpos : 0 < δ := by
    have : d ≤ (2*M+1)*d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have l : x ≤ γ := by
    have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
    exact_mod_cast (show (x:ℝ) ≤ γ by
      linarith only [hx,hγ,mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ i*θ by positivity), Nat.cast_nonneg (α:=ℝ) x])
  have main : γ+1 ≤ (2*M+1)*δ := by
    have m : γ+1 ≤ 2*M*x+2*M+2 := by
      exact_mod_cast (show (γ:ℝ)+1 ≤ 2*M*x+2*M+2 by
        linarith only [cap,mul_le_mul_of_nonneg_left hx'.le (Nat.cast_nonneg (α:=ℝ) M)])
    have h : (2*M+1)*δ + (2*M+1)*d = 2*M*x + x := by
      rw [← mul_add,dadd,add_mul,one_mul]
    omega
  refine ⟨i,γ,d,δ,hi,hd,δpos,by omega,by omega,hγ,?_,?_,main⟩
  · have h : (δ:ℝ)+d=x := by exact_mod_cast dadd
    linarith only [h,hx]
  have v : δ ≤ 16*M*d := by
    have h : (d+1)*(8*M) ≤ (2*d)*(8*M) := Nat.mul_le_mul_right _ (by omega)
    rw [show 2*d*(8*M) = 16*M*d by ring] at h
    omega
  exact main.trans ((Nat.mul_le_mul_left _ v).trans (le_of_eq (by ring)))

private theorem roots {M : ℕ} (hM : 0 < M) (hp : 8*(2*M+1)^2 ≤ p)
    {θ : ℝ} {Q : v129527 K (w158898 1 2)} (ht : 0 < θ)
    (hQ : Q ∈ w271546 p _ K 1 (M * θ))
    (hω : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ((2*M+1)^2:ℕ)) →
      Q ∈ w084218 _ K (w664217 p K ω) 1 θ) : Q = 0 := by
  by_contra ne
  obtain ⟨i,γ,d,δ,hi,hd,hδ,hdγ,hδγ,hγ,ht',hf,he⟩ := orders hM ht
  have dg : Q ^ i ∈ w271546 p _ K 1 (γ:ℝ) := by
    apply w606670.2
    intro a ha
    refine (w606670.1 (degree_pow hQ hi) a ha).trans ?_
    rwa [mul_left_comm]
  have le : 16*M*(2*M+1) ≤ p := by
    refine le_trans ?_ hp
    rw [sq,← mul_assoc 8]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨ρ,R,hρ,hR,h₀,mem,deg⟩ := eliminate (pow_ne_zero _ ne) dg hd hδ hdγ hδγ hf he le
  refine hR (w200089 p K 1 ((2*M+1)^2) (ρ * (δ:ℝ)) R
    (lt_of_lt_of_le (by have := (show 0 < (2*M+1)^2 by positivity); omega) hp)
    (by positivity) h₀ ?_ fun ω h => ?_)
  · refine w606670.2 fun a ha => (w606670.1 deg a ha).trans ?_
    have h : γ * (2*M+1) * ρ ≤ (2*M+1)^2 * (ρ*δ) := by
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_succ_le he))).trans ?_
      exact le_of_eq (by ring)
    exact_mod_cast h
  let q := RingHom.ker (ev K (w158898 1 2) (w664217 p K ω))
  have big : Q ^ i ∈ w084218 _ K (w664217 p K ω) 1 (i * θ) := by
    refine Submodule.mem_comap.2 ?_
    rw [AlgHom.toLinearMap_apply,map_pow]
    exact order_pow (Submodule.mem_comap.1 (hω ω h)) hi
  have van : w652669 p (2*d+δ+δ) (Q^i) ≤ q := by
    apply Ideal.span_le.2
    rintro _ ⟨I,hI,rfl⟩
    exact RingHom.mem_ker.2 ((w162881.1 big) I (hI.trans ht'))
  have zero := w547751 p K 1 2 q (Q^i) R _ _ ρ hρ van mem
  exact w162881.2 fun I hI => RingHom.mem_ker.1 (zero I hI)

omit [IsAlgClosed K] [CharP K p] in
/-- Specialization of the line-substitution argument in M78561. -/
theorem line (M p : ℕ) [Fact p.Prime] (hM : 0 < M) (hp : 8*(2*M+1)^2 ≤ p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (Ξ : ι → MvPolynomial (Fin 1) ℤ) (e₀ : ℕ) (T : Finset ι)
    (N θ θ' : ℝ) (Q : v129527 K dep) (hn : ∀ l, dep l ≤ 2)
    (hΞ : ∀ l, (Ξ l).totalDegree ≤ e₀) (ht : 0 < θ) (hN : e₀ * N ≤ M * θ)
    (hQ : Q ∈ w271546 p dep K 1 N)
    (hω : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ((2*M+1)^2:ℕ)) →
      Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) :
    ∀ z : Fin 1 → ℤ, Q ∈ w084218 dep K
      (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ' := by
  intro z
  refine w162881.2 fun I hI => ?_
  have deg : D p K I Q ∈ w271546 p dep K 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans
      (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have small : ∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ((2*M+1)^2:ℕ)) →
      D p K I Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ :=
    fun ω h => w230301.2 fun a ha => by
      have a₁ := w230301.1 (w080979 I (hω ω h)) a ha
      have a₂ : v957260 p (w502878 T) a ≤ v957260 p 1 a :=
        w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
      linarith
  have cost : ev K dep (w600693.w596062 p 2 K dep Ξ) (D p K I Q) ∈
      w271546 p (w158898 1 2) K 1 (M*θ) :=
    w606670.2 fun a ha => (w606670.1 (w600693.w288347 hn hΞ deg) a ha).trans hN
  have zero := roots hM hp ht cost fun ω h => w600693.w314584 hn ω (small ω h)
  rw [← w600693.w079847 hn z,zero,map_zero]

#print axioms line
end ErdosWoods.Three.Bridge
