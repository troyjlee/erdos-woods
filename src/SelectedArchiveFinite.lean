import SelectedArchiveThrough
import OrdersPrefixReady
import SpectralAvailable

/-! # One common prefix modulus bound for all the small places -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)


open Tree.Polar
variable {S : Finset ℕ} {b : P.plan.In → ℝ} (R : P.Rigged b)
  {u : ℝ} (hu : 0 ≤ u) (t₀ : Index P.plan.process.grade → ℝ)
  (D : ∀ v : FinPlace E, DualPair v.resPrime r.coeff.val.toRingHom)
  {cuts : FinPlace E → Finset ℝ}
  (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

attribute [local instance] slotOrder

def Reserves (H : ℕ) (S : Finset ℕ) (D₀ G : ℕ) : Prop :=
  ∀ v ∈ points E S, ∃ h : P.Credit R H hu t₀ v (D v) (Y v),
    h.price ≤ G ∧ v.resPrime.val ^ h.digits ∣ Tree.Tuning.extension D₀ G

variable {D₀ G : ℕ}

theorem reserves_eventually {a : 𝓞 E} (ha : a ≠ 0)
    (hc : ∀ x, Nonempty ((P.augmented R x).Integral 1 a R.Y))
    (hw : ∀ x i, P.loadAt x i ≤ H)
    (hD : ∀ p ∈ S, p ∣ D₀)
    (hs : ∀ v ∈ points E S, ∀ B ∈ (Y v).parts,
      Nonempty (P.Session v (D v) B hu t₀ (1*a))) :
    ∀ᶠ G : ℕ in atTop, P.Reserves R hu t₀ D Y H S D₀ G := by
  apply (points E S).eventually_all.mpr
  intro v hv
  obtain ⟨h⟩ := P.report (Y v) R ha hc hw (hs v hv)

  filter_upwards [eventually_ge_atTop h.digits,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop h.price)] with G hd hp
  have hd' : h.digits ≤ G ^ 8 := hd.trans (Nat.le_self_pow (by decide) G)
  exact ⟨h,hp,(pow_dvd_pow v.resPrime.val hd').trans
    (pow_dvd_pow_of_dvd (hD _ (mem_points.mp hv)) _)⟩

lemma depth_extra {x y w : ℝ} (hg : 2 ≤ (G:ℝ)) (hH : (H:ℝ) ≤ G)
    (hx : x+y ≤ (G:ℝ)^110) (hw : w ≤ (G:ℝ)^45) :
    y + H*w ≤ (G:ℝ)^250 - x := by
  have hg' : 1 ≤ (G:ℝ) := by linarith
  have hz : (H:ℝ)*w ≤ (G:ℝ)^110 :=
    calc
      _ ≤ (G:ℝ)*G^45 := (mul_le_mul_of_nonneg_left hw (by positivity)).trans
        (mul_le_mul_of_nonneg_right hH (by positivity))
      _ = (G:ℝ)^46 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hg' (by decide)

  have h₀ : 2*(G:ℝ)^110 ≤ (G:ℝ)^250 := calc
    _ ≤ (G:ℝ)*G^110 := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (G:ℝ)^111 := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hg' (by decide)
  linarith only [h₀,hz,hx]

#print axioms reserves_eventually
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
