import SpectralOfferBill

/-!
# Reading the tensor sweep by histories and selected position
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

open Sweep
variable (Z : Bands v.resPrime C) (T : Frame L.series P b)
  {U : Type} [Fintype U] [Nonempty U] {E : Env U} {x : R → U → 𝓞 K}
  {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {y : R → X → 𝓞 K}
  {V : Reading L.series A₀} {F W : Reading L.series (E.prod A₀)}
  {c : Fin (G^2)}

variable {α m : Type} [Fintype α] [Fintype m]
   {xa : α → m → R → U → 𝓞 K} {ya : α → m → R → X → 𝓞 K}
   {V₀ : Reading L.series E} {d : α → ℝ}

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (e : Ω ≃ α × R)
    {p : Ω → Finset Ω} {idx : Ω → ℕ}
    {N : Matrix Ω Λ (𝓞 K)} {z : m → X → Λ → 𝓞 K}
    {logs : Ω → Sweep.Emb K → ℝ} {weights : Λ → ℝ}
    {level lower base : ℝ} {ℓ : ℕ}
    (n : C → Gal(K/ℚ) → Ω → ℕ)

def block (N : Matrix Ω Λ (𝓞 K)) (z : m → X → Λ → 𝓞 K) (a : α) (k : m) (i : R) :=
  form N (z k) (e.symm (a,i))

omit [NumberField K] [Fintype Ω] [Fintype α] [Fintype m] [Fintype R] [LinearOrder R]
  [Fintype X] [Nonempty X] in
theorem block_at (k : m) (o : Ω) :
    block e N z (e o).1 k (e o).2 = form N (z k) o := by
  simp [block]

omit [LinearOrder R] in
theorem voices_eq (d : α → ℝ) (H : ℝ) :
    voices L.series A₀ N z (fun o => d (e o).1 + H) = lights L A₀ d H (block e N z) := by
  apply le_antisymm
  · simp only [voices,Finset.sup_le_iff,mem_univ,forall_const]
    intro o k
    rw [← block_at e k o]
    exact mem_visible.mp (lit.mp le_rfl (e o).1 k (e o).2)
  · refine lit.mpr fun a k i => mem_visible.mpr ?_
    have hr := le_refl (voices L.series A₀ N z (fun o => d (e o).1 + H))
    simp only [voices,Finset.sup_le_iff,mem_univ,forall_const] at hr
    simpa only [Equiv.apply_symm_apply,block,voices] using hr (e.symm (a,i)) k

omit [LinearOrder R] in
theorem voices_upper (d : α → ℝ) (H : ℝ) (G : ℕ) :
    voices L.series A₀ N z (upperAt e d H G) =
      lights L A₀ d (H/2 + rate G * (H/2)) (block e N z) := by
  rw [←voices_eq]
  congr 1
  ext o
  exact add_assoc ..

#print axioms voices_upper

end ErdosWoods.Comparison.Orders.Tree.Polar
