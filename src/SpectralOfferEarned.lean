import SpectralExpose
import SpectralOfferTotal

/-!
# The list of extra readings earned by one candidate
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
  {A C : Type} [Fintype A]
  {S : R → ℝ} {q : A → R → ℕ} {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {h : R → ℝ} {H ε θ t : ℝ} {G j : ℕ}
  {Y : Auxiliary.Pool R G}
  (D : ∀ c : Fin (G^2), Opposite M S q f B h H ε G (fun r => (Y.Q (c,r)).val))
  (place : (Fin (G^2) × A) ↪ (C × Gal(K/ℚ)))
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
  (hH : 0 ≤ H) (hθ : 0 ≤ θ)

open Sweep
variable (Z : Bands v.resPrime C) (T : Frame L.series P b)
  {U : Type} [Fintype U] [Nonempty U] {E : Env U} {x : R → U → 𝓞 K}
  {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {y : R → X → 𝓞 K}
  {V : Reading L.series A₀} {F W : Reading L.series (E.prod A₀)}
  {c : Fin (G^2)}

def bonuses (I : Sector) (j : ℕ) (t : ℝ) (y : R → X → 𝓞 K) (A₀ : Env X)
    (c : Fin (G^2)) (θ : ℝ) : Reading L.series A₀ :=
  (univ.sup fun a => univ.sup fun n : Fin j => univ.sup fun i =>
    jetBonus T (Z.shift (place (c,a)).1,emb v (place (c,a)).2)
      ((D c).jet a (n.val+1)) I (Z.band (place (c,a)).1) t y A₀ i θ) ⊔
  (univ.sup fun k => univ.sup fun u => univ.sup fun i =>
    residueBonus ((D c).reductions Y c hh k u) L t y A₀ i θ)

include hr in
theorem adjust_bonus (ht : 0 ≤ t) (he : ∀ a, (Z.band a).hi*(t+H) ≤ b.energy)
    (hy : ∀ i, A₀.Typed I (y i)) (hb : ∀ i, y i ∈ visible (𝓞 K) V (t+H/2)) :
    Adjustable V (bonuses D place hh Z T I j t y A₀ c) := by
  refine Adjustable.both ?_ ?_
  · refine Adjustable.list univ _ (fun a _ => Adjustable.list univ _ (fun n _ =>
      Adjustable.list univ _ (fun i _ => ?_)))
    exact adjust_jet T _ _ ht hr (he _) hy hb i
  · refine Adjustable.list univ _ (fun k _ => Adjustable.list univ _ (fun u _ =>
      Adjustable.list univ _ (fun i _ => ?_)))
    exact adjust_residue _ hb i

def Marked (q : A → R → ℕ) (I : Sector) (j : ℕ) (t : ℝ) (c : Fin (G^2)) (r : R → U → 𝓞 K)
    (F : Reading L.series E) : Prop :=
  ∀ a, ∀ n : Fin j, ∀ i, n.val+1 ≤ q a i →
    r i ∈ jetVisible T I (Z.shift (place (c,a)).1,emb v (place (c,a)).2) (n.val+1)
      (Z.band (place (c,a)).1) F t

theorem earn_bonus (ht : 0 ≤ t) (he : ∀ a, (Z.band a).hi*(t+H) ≤ b.energy)
    (hx : ∀ i, E.Typed I (x i)) (hy : ∀ i, A₀.Typed I (y i))
    (hz : ∀ a, (B a).det ≠ 0) (hp : (G:ℝ)^6 < Real.log v.resPrime.val)
    (ha : Endpoints M (D c).T h t H (fromLeft X x) (fromRight U y) F W)
    (hm : Marked place Z T q I j (t+H) c (fromLeft X x) F) :
    Earned F W (bonuses D place hh Z T I j t y A₀ c 1) := by
  refine Earned.both ?_ ?_
  · refine Earned.list univ _ (fun a _ => Earned.list univ _ (fun n _ =>
      Earned.list univ _ (fun i _ => ?_)))
    simp only [jetBonus,one_mul]
    exact earn_jet T _ ha _ ht (he _) hx hy
      (cancel_short T hp (hz a) ((D c).unit a)) (hm a n) i
  · refine Earned.list univ _ (fun k _ => Earned.list univ _ (fun u _ =>
      Earned.list univ _ (fun i _ => ?_)))
    simp only [residueBonus,one_mul]
    exact earn_residue ha _ i

#print axioms earn_bonus
#print axioms adjust_bonus

end ErdosWoods.Comparison.Orders.Tree.Polar
