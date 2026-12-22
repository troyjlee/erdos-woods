import OrdersFrobenius
import OAI.NumberTheory.Beal.JetBounds.Cover

/-!
# Independent periodic coverage at a prime

For each conjugate the frequency bands may differ. We transport
windows by a number of prime shifts fixing the conjugate, and then
apply the common one-period extraction lemma. The shift stride can be
one at a completely split prime or any multiple of the Frobenius order.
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
open Jets
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable [IsGalois ℚ K]
variable {ι : Type} [Fintype ι]

def Cycle (p : Nat.Primes) (e : ℕ) (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ i, ∃ k : ℤ, ((p.val:ℝ)^e)^k * u ∈ D i

omit [Fintype ι] in
theorem Cycle.scale {p : Nat.Primes} {e : ℕ} {D : ι → Band}
    (h : Cycle p e D) {b : ℝ} (hb : 0 < b) :
    Cycle p e (fun i => (D i).scale b hb) := by
  intro u hu
  obtain ⟨i,k,hk⟩ := h (u / b) (div_pos hu hb)
  exact ⟨i,k,by simpa [Band.mem_scale,mul_div_assoc] using hk⟩

variable [Profiles]

theorem rescale {x : W.Val (fun _ => 𝓞 K)}
    (lower : Jets.Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {f : ℝ → ℝ} (hf : Profile.Window 0 f)
    (hl : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val) (n : ℕ) :
    L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) x ↔
      L.RealizesProfile W c f (frob v ^ n • x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hp := Jets.prime_gt v.resPrime
    have h := pow_pos (one_pos.trans hp) n
    simp_rw [pow_succ,mul_assoc,mul_smul]
    refine Iff.trans (realizesProfile_frob_iff lower hk hu (hf.dilate h) ?_) (ih (x:=frob v • x))
    intro r hr
    refine le_trans ?_ (hl _ (mul_pos h hr))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ hp.le))
      (hf.le (mul_pos h hr))

theorem cover_one {x : W.Val (fun _ => 𝓞 K)}
    (lower : Jets.Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {e : ℕ} (he : 0 < e) (hf : frob v ^ e = 1)
    {D : ι → Band} (cover : Cycle v.resPrime e D) (ht : 0 ≤ t)
    (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ i, L.RealizesProfile W c ((D i).up 0 t) x)
    {R : Band} (hR : ∀ i, R.hi ≤ (D i).lo) :
    L.RealizesProfile W c (R.up 0 t) x := by
  have : Nonempty ι := (cover 1 one_pos).nonempty
  obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image (fun i => (D i).hi) Finset.univ_nonempty
  have hp := Jets.prime_gt v.resPrime
  have hl := one_lt_pow₀ hp he.ne'
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((D b).hi / R.lo) hl
  rw [div_lt_iff₀ R.pos] at hN
  let g (i : ι × Fin (N+1)) (r : ℝ) :=
    (D i.1).up 0 t ((v.resPrime.val:ℝ)^(e*i.2.val) * r)
  have hg i : Profile.Window 0 (g i) :=
    ((D i.1).window_up ..).dilate (pow_pos (one_pos.trans hp) _)
  refine ScaledModel.RealizesProfile.of_cover (f:=g) (s:=Finset.univ) ?_
    (fun i _ => (hg i).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i,k⟩ _
    refine (rescale lower hk hu ((D i).window_up ..) ?_ (e*k.val)).mpr ?_
    · intro r hr
      by_cases h : r ∈ D i
      · rw [(D i).up_of_mem _ _ h,max_eq_right ht,mul_comm]
        exact (mul_le_mul_of_nonneg_left h.2.le ht).trans (low i)
      rw [(D i).up_of_notMem _ _ h,mul_zero]
      exact mul_nonneg hk.le (log_prime_pos _).le
    rw [pow_mul,hf,one_pow,one_smul]
    exact hx i
  intro r hr
  by_cases h : r ∈ R
  · obtain ⟨i,k,hk⟩ := cover r hr
    have hn : 0 ≤ k := by
      by_contra! hneg
      exact (h.2.trans_le (hR i)).not_ge (hk.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hl.le hneg.le)))
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast] at hk
    have hlt : k < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hl.le ge) h.1 R.pos.le
        (pow_pos (one_pos.trans hl) _).le).trans (hk.2.le.trans (hb i (Finset.mem_univ _))))
    refine ⟨⟨i,k,hlt.trans (Nat.lt_succ_self _)⟩,Finset.mem_univ _,?_⟩
    change R.up 0 t r ≤ (D i).up 0 t ((v.resPrime.val:ℝ)^(e*k)*r)
    rw [pow_mul,R.up_of_mem _ _ h,(D i).up_of_mem _ _ hk]
  exact ⟨(b,0),Finset.mem_univ _,(R.up_of_notMem _ _ h).trans_le ((hg _).le hr)⟩

#print axioms cover_one
end ErdosWoods.Comparison.Orders.Discount
