import SpectralTestFloor

/-!
# The explicit product tests realize the interpolation endpoints
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {I : Sector} {R : Type} [Fintype R]
  {α m : Type} [Fintype α] [Fintype m]
  {U : Type} [Fintype U] [Nonempty U] {E : Env U}
  {xa : α → m → R → U → 𝓞 K} {V₀ : Reading L.series E}
  {d : α → ℝ} {h : R → ℝ} {H t : ℝ} {Y₀ : Test K E}
  (hx : ∀ a k i, E.Typed I (xa a k i))

variable {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {Y₁ : Test K A₀}
  {ya : α → m → R → X → 𝓞 K}
  (hy : ∀ a k i, A₀.Typed I (ya a k i))
  (M N : Matrix R R (𝓞 K))

omit [Fintype R] in
theorem visible_left {V : Reading L.series (E.prod A₀)} {i : R} {x : R → U → 𝓞 K}
    (hle : V₀.left (fun _ => A₀) ≤ V)
    (hv : x i ∈ visible (𝓞 K) V₀ t) :
    fromLeft X x i ∈ visible (𝓞 K) V t := by
  refine mem_visible.mpr (le_trans ?_ hle)
  rw [Read.left]
  have e := Read.comap_mono (.of_forall fun _ => Env.local_fst (B:=A₀)) (mem_visible.mp hv)
  rw [see,Read.comap_tap (.of_forall fun _ => Env.local_fst)] at e
  exact e

omit [Fintype R] in
theorem visible_right {V : Reading L.series (E.prod A₀)}
    {V' : Reading L.series A₀} {i : R} {x : R → X → 𝓞 K}
    (hle : V'.right (fun _ => E) ≤ V)
    (hv : x i ∈ visible (𝓞 K) V' t) :
    fromRight U x i ∈ visible (𝓞 K) V t := by
  refine mem_visible.mpr (le_trans ?_ hle)
  rw [Read.right]
  have e := Read.comap_mono (.of_forall fun _ => Env.local_snd (A:=E)) (mem_visible.mp hv)
  rw [see,Read.comap_tap (.of_forall fun _ => Env.local_snd)] at e
  exact e

variable [LinearOrder R]

theorem test_endpoints (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
    (hn : N.IsLowerTriangular) (h₁ : lights L A₀ d 0 ya ≤ Y₁.read L) (a : α) (k : m) :
    Endpoints M N h (d a) H (fromLeft X (xa a k)) (fromRight U (ya a k))
      ((paired hx hy M Y₀ Y₁ d h H).read L)
      ((reverseTest hx hy M N Y₀ Y₁ d h H).read L) := by
  refine ⟨hh,hr,hn,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [apply_left,paired,separate_read,outbound,Test.read_add]
    exact visible_left le_sup_left ((posted _).mp le_sup_right a k i)
  · rw [paired,separate_read,read_raised]
    exact visible_right le_sup_right (lit.mp le_sup_right a k i)
  · rw [reverseTest,Test.read_add,separate_read]
    have hy' := lit.mp h₁ a k i
    rw [add_zero] at hy'
    exact visible_right (le_trans le_sup_right le_sup_left) hy'
  · rw [reverseTest,Test.read_add]
    exact (posted _).mp le_sup_right a k i

#print axioms test_endpoints

end ErdosWoods.Comparison.Orders.Tree.Polar
