import OrdersForms

/-!
# Reading flagged coordinates and recovering the cold basis

All coefficients lie in the number field. The local condition takes
the smaller of the two endpoint gains, so the same row works for
both positive and negative shifts inside the band.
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

structure Flag (K : Type) [Field K] (r : Type) where
  basis : Matrix r r (𝓞 K)
  weight : r → ℝ

def Admissible (v : FinPlace K) (σ : Gal(K/ℚ)) (F : Flag K r) (D : Band) (f : Form K r) :=
  ∃ a : r → K, (∀ k, f.value k = ∑ i, a i * σ (F.basis i k)) ∧
    ∀ i, a i ≠ 0 → log (v.abv (a i)) ≤ min (F.weight i * D.lo) (F.weight i * D.hi)

variable [L.WindowLaws]
variable {y : r → W.Val (fun _ => 𝓞 K)}

theorem Form.flag {f : Form K r} (σ : Gal(K/ℚ)) {F : Flag K r}
    (hk : 0 < κ)
    (hy : ∀ i, W.HasTapMod c (t + F.weight i) 0 (fun j ω => ∑ k, F.basis i k * y k j ω))
    (h : Admissible v σ F D f) : f.reads W c (D.scale κ hk) t (σ • y) := by
  obtain ⟨a,ha,hb⟩ := h
  refine combine a _ _ (fun _ => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (NeutralSubstitution.tapped_conj σ (hy i)) _)
    ?_ ?_
  · intro j ω
    change ∑ k, f.value k * σ (y k j ω) = ∑ i, a i * σ ((∑ k, F.basis i k * y k j ω : 𝓞 K) : K)
    simp only [ha,Finset.sum_mul,map_sum,map_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  intro i hi u hu
  rw [(D.scale κ hk).up_of_mem _ _ hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..)
    ((D.scale κ hk).pos.le.trans hu.1))
  rw [add_mul]
  refine add_le_add le_rfl ?_
  obtain ⟨hl,hr⟩ := le_min_iff.mp (hb i hi)
  rcases le_total 0 (F.weight i) with hp|hp
  · exact le_trans (mul_le_mul_of_nonneg_left hl hk.le) (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hu.1 hp)
  exact le_trans (mul_le_mul_of_nonneg_left hr hk.le) (by
    rw [mul_left_comm]; exact mul_le_mul_of_nonpos_left hu.2.le hp)

variable [DecidableEq r]
theorem recover (hκ : κ = 0)
    (f : r → Form K r) (g : Matrix r r K) (hg : g * Matrix.of (fun i => (f i).value) = 1)
    (hf : ∀ i, (f i).reads W c D t y) (k : r) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [Form.reads,zero_mul,Band.lid_zero] at hf
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => g k i / ((f i).den : K)) (fun i _ => hf i) ?_
    (fun _ _ => (D.window_up ..).toRadial) (D.window_up ..).toRadial (by simp)
  intro j ω
  let z : r → K := fun i => y i j ω
  have h := congrFun (Matrix.mulVec_mulVec z g (Matrix.of (fun i => (f i).value))) k
  rw [hg,Matrix.one_mulVec] at h
  refine h.symm.trans ?_
  change ∑ i, g k i * ∑ m, (f i).value m * z m = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Form.clear (f i) (fun m => y m j ω)]
  have hn : ((f i).den : K) ≠ 0 := by exact_mod_cast (f i).ne
  dsimp only [z]
  field_simp

#print axioms Form.flag
#print axioms recover
end ErdosWoods.Comparison.Orders.Discount
