import Three.Residue.Paired
import P.M80285
import P.M23321

/-!
# Minors of the two elementary box shears

The additional independent input is the third coordinate. It is
unseen at position zero and supplies the unchanged first layer
at position one.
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
open w967288
namespace Table
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {k : ℕ}
  {c : Fin k → ℤ} {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem Major.comp [Fintype Δ] [AddCommGroup Δ]
    {X : (w131897 → Γ) → ℤ → W.M.F}
    (h : Major c X) (e : Δ ≃+ Γ) :
    Major c fun E v => X (e ∘ E) v := by
  obtain ⟨good,Y,g,lower,prod⟩ := h
  refine ⟨fun v => ⟨(good v).eqv.comp (w546029 e.toEquiv),
    fun E hE => (good v).w252960 _ (hE.comp (w546029 e.toEquiv))⟩,
    fun E => Y (e ∘ E),⟨g.eqv.comp (w546029 e.toEquiv),
    fun E hE => g.w252960 _ (hE.comp (w546029 e.toEquiv))⟩,
    w250391 (x:=fun A => ((k:ℝ≥0)-4) • X A 0) (x':=Y) e lower,?_⟩
  intro Θ E Z y hE hZ hy
  exact prod (E:=e ∘ E) (hE.comp (w546029 e.toEquiv)) (hZ.mono (fun _ _ he => congrArg (fun x => e x) he) (fun _ _ he => he)) hy

def pick0 (A : Type) [AddCommGroup A] : (Fin 3 → A) ≃+ ((A × A) × A) where
  toFun x := ((x 0,x 1),x 2)
  invFun a := ![a.1.1,a.1.2,a.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def pick1 (A : Type) [AddCommGroup A] : (Fin 3 → A) ≃+ ((A × A) × A) where
  toFun x := ((x 1,x 2),x 0)
  invFun a := ![a.2,a.1.1,a.1.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {D : v873289 W} {η : ℝ} {l : ℝ≥0} (L : w057328 D η l)
  (h : w080701.w478944 p η l) (hk : 6 ≤ k)
  (hc : Function.Injective fun a => (c a : ZMod p))
variable (hn : ∀ a, (c a : ZMod p) ≠ 0)
def strand (i : Fin 2) (E : w131897 → Fin 3 → ZMod (p^2)) (v : ℤ) := w078492 L 2 (w927146 E i v)

include h in
private theorem split {E : w131897 → Fin 2 → ZMod (p^2)} (hE : w369767 E) :
    w078492 L 2 E = w170394 η l • (L.G 2).up 2 (fun ω => E ω 0) ⊞₂
        w170394 η l • (L.G 1).up 2 (fun ω => E ω 1) := by
  obtain ⟨each,ind⟩ := (w834876 (E:=fun a ω => E ω a)).1 hE
  let J := fun a : Fin 2 => w170394 η l • (L.G (2-a.val)).up 2 (fun ω => E ω a)
  have hm : ∀ a, w521195 (J a) ∧ v050344 (fun ω => E ω a) (J a) := fun a =>
    w951780 L h (Nat.sub_le _ _) (each a)
  change w381257 Finset.univ J = _
  rw [w919462 ind hm (Finset.mem_univ 0), show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
  simp only [w381257,Finset.toList_singleton,List.map_singleton,List.foldr_cons,List.foldr_nil,w360789]
  rfl

theorem Major.replace {X X' : (w131897 → Γ) → ℤ → W.M.F}
    (g : Major c X) (e : ∀ E, w369767 E → ∀ v, X E v = X' E v) :
    Major c X' := by
  obtain ⟨good,Y,g,lower,comp⟩ := g
  refine ⟨fun v => ⟨fun σ E hE => ?_,fun E hE => ?_⟩,Y,g,?_,?_⟩
  · rw [← e _ hE, ← e _ (hE.w205776 σ)]
    exact (good v).eqv σ _ hE
  · rw [← e _ hE]
    exact (good v).w252960 _ hE
  · intro E F hEF
    dsimp only
    rw [← e _ hEF.v206528, ← e (fun ω => E ω + F ω) (hEF.w153800 id).v206528]
    exact lower E F hEF
  intro Θ E Z y hE hZ hy
  simpa only [e _ hE] using comp hE hZ hy

variable (α : ℝ≥0) (ha : (1:ℝ)/2 ≤ α) (hb : α ≤ 1)
include h hc hk hn ha hb in
theorem shear (i : Fin 2) : Major c (fun E v => α • strand L i E v) := by
  fin_cases i
  · have a := paired L h hk hc α (show 1 < 2 by decide) hn ha hb
    have b := stationary L h hc (show 2 ≤ 2 by decide) 0
    refine ((Major.product hc a b).comp (pick0 _)).replace ?_
    intro E hE v
    rw [strand,split L h (w009163 hE _ _)]
    dsimp only [w357961.w560388.v362312.v224196,pick0,coupled,Function.comp_apply]
    rw [w903466.v720974,w360789]
    simp only [w927146,w658576,smul_smul,mul_comm α (w170394 η l)]
    rfl
  · have a := paired L h hk hc α (show 0 < 2 by decide) hn ha hb
    have b := stationary L h hc (show 2 ≤ 2 by decide) (w170394 η l * α)
    refine ((Major.product hc a b).comp (pick1 _)).replace ?_
    intro E hE v
    rw [strand,split L h (w009163 hE _ _),w661912]
    dsimp only [w357961.w560388.v362312.v224196,pick1,coupled,Function.comp_apply]
    simp only [L.zero,w583508.up,w903466.v171606,w360789]
    simp only [w927146,w658576,smul_smul,mul_comm α (w170394 η l)]
    rfl

end Table
end ErdosWoods.Three.Residue
