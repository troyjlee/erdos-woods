import SpectralMatchedTotal
import SpectralPoolReady
import SpectralQuoteHistory

/-!
# A sweep quote from the disjoint candidate slots and all auxiliary places
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset Width
open scoped Classical
open ErdosWoods.Comparison.Orders.Metric
open Sweep.Bands
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {I : Sector} {R : Type} [Fintype R] [LinearOrder R] {M : Matrix R R (𝓞 K)}
  {A C : Type} [Fintype A] [Fintype C]
  {S : R → ℝ} {q : A → R → ℕ} {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {h : R → ℝ} {H ε θ t : ℝ} {G j : ℕ}
  {Y : Auxiliary.Pool R G}
  (D : ∀ c : Fin (G^2), Opposite M S q f B h H ε G (fun r => (Y.Q (c,r)).val))
  (place : (Fin (G^2) × A) ↪ (C × Gal(K/ℚ)))
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
  (hH : 0 ≤ H) (hθ : 0 ≤ θ)

def jetDepth (θ : ℝ) (i : R) (a : C) (l : Gal(K/ℚ)) (n : ℕ) :=
  Function.extend place (fun x => θ * (D x.1).jetGain x.2 n i) (fun _ => 0) (a,l)

omit [Fintype A] [Fintype C] in
theorem depth_at (c : Fin (G^2)) (x : A) (i : R) (n : ℕ) :
    jetDepth D place θ i (place (c,x)).1 (place (c,x)).2 n =
      θ * (D c).jetGain x n i :=
  place.injective.extend_apply (fun z => θ * (D z.1).jetGain z.2 n i) (fun _ => 0) (c,x)

omit [Fintype A] [Fintype C] in
theorem unused {a : C} {l : Gal(K/ℚ)} (ha : (a,l) ∉ Set.range place) (i : R) (n : ℕ) :
    jetDepth D place θ i a l n = 0 :=
  Function.extend_apply' _ _ (a,l) ha

def resDepth (θ : ℝ) (i : R) (r : Y.Places K) :=
  θ * (D r.1.1).resGain Y r.1.1 hh r.1.2 r.2 i

omit [Fintype R] [LinearOrder R] in
include hr hθ in
theorem extra_range (i : R) (e : R ≃ R) (s : Finset R) :
    θ * gain h (promote h H s) e i ∈ Set.Icc (0:ℝ) (t+θ*(H/2)-t) := by
  have ha := gain_bounds hr s e i
  rw [add_sub_cancel_left]
  exact ⟨mul_nonneg hθ ha.1,mul_le_mul_of_nonneg_left ha.2 hθ⟩

def offer (j : ℕ) (t : ℝ) (i : R) :
    Quote C Gal(K/ℚ) (Y.Places K) j t (t+θ*(H/2)) where
  main a l n := jetDepth D place θ i a l (n.val+1)
  aux := resDepth D hh θ i
  main_range a l n := by
    by_cases he : (a,l) ∈ Set.range place
    · obtain ⟨⟨c,x⟩,he⟩ := he
      have he' := depth_at (θ:=θ) D place c x i (n.val+1)
      rw [he] at he'
      rw [he']
      exact extra_range hr hθ i _ _
    · rw [unused D place he]
      exact ⟨le_rfl,sub_nonneg.mpr (le_add_of_nonneg_right (mul_nonneg hθ (by linarith [hH])))⟩
  aux_range r := extra_range hr hθ i _ _

omit [Fintype C] in
theorem vacant (n : C → Gal(K/ℚ) → ℕ)
    (hz : ∀ c x, n (place (c,x)).1 (place (c,x)).2 = 0) (i : R) :
    Vacant (offer D place hh hr hH hθ j t i) n := by
  intro a l ha u
  refine unused D place ?_ i (u.val+1)
  rintro ⟨⟨c,x⟩,e⟩
  have h₀ := hz c x
  rw [e] at h₀
  exact ha.ne' h₀

#print axioms vacant

end ErdosWoods.Comparison.Orders.Tree.Polar
