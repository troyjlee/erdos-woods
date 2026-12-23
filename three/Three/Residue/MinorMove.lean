import Three.Residue.ThreeAxis
import Three.Residue.Contraction
import P.M72875

/-!
# Transfer of a perturbed shear through interpolation
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w357961.w560388.v362312
open w439130.E.w999802
open w357961.w080701.w849039 w357961.w080701.w502244 w357961.w080701.w551233
namespace Table
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {k : ℕ}
  {c : Fin k → ℤ} {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ]

variable {X : (w131897 → Γ) → ℤ → W.M.F}
  {Z : w131897 → Δ} {f : w131897 → Γ} {y : Fin k → W.M.F}

theorem Major.transfer (m : Major c X) (hc : Function.Injective fun a => (c a : ZMod p))
    (hf : w704569 f Z) (hy : ∀ a, v050344 Z (y a)) {δ : ℝ}
    (step : ∀ E, w369767 E → Indep E Z → ∀ a, dist
      (X (fun ω => E ω + f ω) (c a) ⊞₂ y a) (X E (c a) ⊞₂ y a) ≤ δ)
    (E : w131897 → Γ) (hE : w369767 E) (hi : Indep E Z) :
    dist (((k:ℝ≥0)-4) • X (fun ω => E ω + f ω) 0 ⊞₂ w512847 p c y 0)
      (((k:ℝ≥0)-4) • X E 0 ⊞₂ w512847 p c y 0) ≤ (k:ℝ)*δ := by
  have hC : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hz : v050344 Z (w512847 p c y 0) := w118409 hC hy 0
  obtain ⟨good,Y,g,lower,comp⟩ := m
  obtain ⟨φ,hφ⟩ := w181844.w493493 hf
  have move : w074979 ((k:ℝ)*δ) Y Z φ (w512847 p c y 0) := by
    intro A hA hiA
    have sh := w181844.shift hA hiA hf
    have eq : (fun ω => A ω + φ (Z ω)) = fun ω => A ω + f ω := by
      funext ω; rw [hφ]
    rw [eq,← comp sh.1 sh.2 hy,← comp hA hiA hy]
    refine (w511303 p hC _ _ 0).trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ δ (fun a _ => step A hA hiA a)
  have desc := descent ((good 0).eqv.smul _) g lower hz move E hE hi
  have eq : (fun ω => E ω + φ (Z ω)) = fun ω => E ω + f ω := by
    funext ω; rw [hφ]
  rw [eq] at desc
  exact desc

end Table
end ErdosWoods.Three.Residue
