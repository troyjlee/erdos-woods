import SpectralBasisWitness
import SpectralTranslatedMatrix
import SpectralReverseFlag
import SpectralOpposite

/-!
# Uniform tests for fixed integral matrices as the clock grows
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R (𝓞 E)} {i k : R} {s : Finset R} {t : ℝ}

variable (σ : Gal(E/ℚ)) (W : Matrix R R (𝓞 E)) (S : R → ℝ)

variable {L : Type} [Fintype L] (req : L → R → ℕ)
    (f : L → R ≃ R) (D : L → Matrix R R (𝓞 E))
    (a : R → ℝ) (H ε : ℝ)

structure Admissible (G : ℕ) : Prop where
  det : W.det = 1
  positive : ∀ i, 0 < S i
  bounded : ∀ i, |log (S i)| ≤ G
  sshort : Short W (exp ((G:ℝ)^4))
  large : 1 ≤ (G:ℝ)
  size : Fintype.card (R ⊕ R) ≤ (G:ℝ)
  discr : (NumberField.discr E).natAbs ≤ G
  basis : ∀ x, PivotBasis W (req x) (f x) (D x)
  diagonal : ∀ x i, |(Algebra.norm ℤ (D x i i):ℝ)| < exp ((G:ℝ)^6)
  ordered : Antitone a
  available : ∀ Y : Auxiliary.Pool R G, ∀ c : Fin (G^2),
    Nonempty (Opposite W S req f D a H ε G (fun i => (Y.Q (c,i)).val))

omit [LinearOrder R] in
theorem short_eventually :
    ∀ᶠ G : ℕ in atTop, Short W (exp ((G:ℝ)^4)) := by
  obtain ⟨t,_,ht⟩ := short_exists W
  have hh : Tendsto (fun G : ℕ => (G:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop t)] with G hG
  exact fun τ i j => (ht τ i j).trans (exp_le_exp.mpr hG)

theorem admissible_eventually (hm : W.det = 1) (hs : ∀ i, 0 < S i)
    (hb : ∀ x, PivotBasis W (req x) (f x) (D x)) (ha : Antitone a) (hε : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, Admissible W S req f D a H ε G := by
  have hv := opposite_exists H hm hs hb ha hε
  have hh : Tendsto (fun G : ℕ => exp ((G:ℝ)^6)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop)
  have hl : ∀ᶠ G : ℕ in atTop, ∀ i, |log (S i)| ≤ G :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hd : ∀ᶠ G : ℕ in atTop, ∀ x i, |(Algebra.norm ℤ (D x i i):ℝ)| < exp ((G:ℝ)^6) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => hh.eventually (eventually_gt_atTop _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hv,short_eventually W,hl,hd,
    eventually_ge_atTop (discr E).natAbs,eventually_ge_atTop (Fintype.card (R ⊕ R)),
    eventually_ge_atTop 1] with G hg hshort hv' hd' hdisc hsize h1
  refine ⟨hm,hs,hv',hshort,by exact_mod_cast h1,by exact_mod_cast hsize,hdisc,hb,hd',ha,?_⟩
  exact fun Y c => hg _ (fun i => by exact_mod_cast Y.large (c,i)) (fun i =>
    (log_le_iff_le_exp (by exact_mod_cast (Y.Q (c,i)).property.pos)).mp (Y.upper (c,i)))

#print axioms admissible_eventually

end ErdosWoods.Comparison.Orders.Metric
