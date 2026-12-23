import Three.Residue.FlatHigh
import P.M93595
import P.M98555
import P.M42762
import P.M31879

/-! # Stability of exact splitting under prefix concatenation, via P.M98555 and P.M93595 -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w439130.E.w999802 w357961 w357961.w080701 w357961.w080701.w849039 w903466
open scoped NNReal BigOperators

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

private theorem w628255 {x : w583508 W j} (hx : w762319 x) : w762319 (x.up (j + 1)) :=
  ⟨hx.eqv.comp (w884073 (Nat.le_succ j)), fun _ hE => hx.w252960 _ (hE.comp (w884073 (Nat.le_succ j)))⟩

private theorem w984390 (x : w583508 W j) : w419586 x = pre 1 x := funext fun L => by simp [w419586, pre]

private theorem w559243 (x : w583508 W j) : (w419586 x).up (j + 1 + 1) = w419586 (x.up (j + 1)) := funext fun L => by
  have low : w117678 p 0 ∘ v040221 p (j + 1) ∘ L = w117678 p 0 ∘ L := funext fun ω => w480008 (by omega) (by omega) _
  have high : w467582 p j ∘ v040221 p (j + 1) ∘ L = v040221 p j ∘ w467582 p (j + 1) ∘ L :=
    funext fun ω => (w368836.w612643 (Nat.le_succ j) _).symm
  simp only [w583508.up, w419586, low, high]

theorem flat_prefix (w569152 : w566130) (w135702 : w561869) : ExactPre := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨w733626, w871309, w770535⟩, ⟨lx, w056214, lq⟩, split⟩ := h
  have one : ∀ {k} {y : w583508 W k}, Le y (w851296 W) → Le y fun E => (1 : ℝ≥0) • w851296 W E := fun hy => by simpa using hy
  have w148394 := w135702 w733626 (one lx)
  have w697094 := w135702 w871309 (one w056214)
  have w751525 := w135702 w770535 lq
  have nu := w628255 w871309
  refine ⟨⟨w984390 x ▸ w148394.1, w984390 x' ▸ w697094.1, w751525.1⟩, ⟨?_, ?_, w751525.2.1⟩, ?_⟩
  · rw [w984390]
    simpa using w148394.2.1
  · rw [w984390]
    simpa using w697094.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : w369767 (v908891 (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂))) :=
    (w368836.w879404 hA ((w660867 (j + 1)).prodMap (w660867 (j + 1)))).comp
      (w546029 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := w250976.1 all
  have w761243 : Indep (v908891 (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂))) Z :=
    hi.mono (w368836.w733382 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((w117678 p 0 a.1, w117678 p 0 a.2), (w467582 p (j + 1) a.1, w467582 p (j + 1) a.2))) (v908891 A₁ A₂)) fun _ _ e => e
  have w449987 := w426155 hNB w761243
  have w182151 := w181844.w838602 w761243 (w181844.w240671 _ _)
  have w690815 : w704569 (w467582 p (j + 1) ∘ A₁) (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have w998671 : w704569 (w467582 p (j + 1) ∘ A₂) (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have w657079 : ∀ (y : w583508 W (j + 1)), w762319 y → ∀ s : ℤ,
      v050344 (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z) (y (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.v062926 (w250976.1 (w926828 hB s)).1).mono (w373903 w690815 w998671 s)
  have w670251 := (nu.eqv.v062926 (w250976.1 hB).2.1).mono w998671
  have w986581 : ∀ v, v050344 (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (w181844.w240671 _ _)
  have w028713 : ∀ v : Fin 3, v050344 (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z)
      ((l • x (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) (w074350 v)) ⊞₂ l • x'.up (j + 1) (w467582 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => w005887 (w005887 (w979112 (w657079 x w733626 _) l) (w979112 w670251 l)) (w986581 v)
  have label : ∀ v : Fin 3, (l • w419586 x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (w419586 x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) ⊞₂
        ((l • x (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) (w074350 v)) ⊞₂ l • x'.up (j + 1) (w467582 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [w559243, w984390, w984390, ← w658576, w569152 w733626 (one lx) nu A₁ A₂ hA, one_smul, w658576, w658576]
    exact (w408906 w449987 ((w386961 hN.1).smul l) (w979112 (w866599 hN.1) l)
      (w005887 (w979112 (w657079 x w733626 _) l) (w979112 w670251 l)) (w986581 v)).2.symm
  have w873784 : (w136360 θ fun v => (l • w419586 x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (w419586 x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) ⊞₂ w136360 θ fun v =>
        (l • x (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) (w074350 v)) ⊞₂ l • x'.up (j + 1) (w467582 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have w433116 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [w136360, w896687 (w085346 hp) hN w449987 w028713 l 6, Nat.cast_ofNat,
      w051627 hN w449987 (w118409 (w085346 hp) w028713 6) weight, w433116]
  have w926001 : (pre R q (v642264 A₁ A₂ 6) ⊞₂ R • (w419586 x').up (j + 1 + 1) A₂) ⊞₂ w136360 θ c =
      R • w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) ⊞₂
        ((q (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (w467582 p (j + 1) ∘ A₂)) ⊞₂ w136360 θ c) := by
    have w836529 : R • w419586 (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [w419586, pre, w658576]
    rw [w559243, w836529, w569152 w770535 lq (w352282.w238697 nu R) A₁ A₂ hA 6]
    exact (w408906 w449987 ((w386961 hN.1).smul R) (w979112 (w866599 hN.1) R)
      (w005887 (w657079 q w770535 6) (w979112 w670251 R)) (w604824 hp w449987.2.1 w986581 θ)).2.symm
  rw [w873784, w926001]
  exact (pow_le_pow_left₀ dist_nonneg (w849039.w834225 _ _ _) 2).trans (split _ _ Z c hB w182151 hc)


open w578497 in
theorem flat_steps (w528064 : ExactHigh) (w135702 : w561869)
    (w528371 : ExactPre) (w275306 : w364306) : ExactSteps := by
  intro p _ _ W _ n i j l ρ t J η D L hN w484628 hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, w528064 L hN w484628 hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (w999028 η l) q, w528371 hN.w023496 hN.sum hq, ?_⟩
    have eq := w275306 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.w228972.2.2
    have hu := w035409 w135702 w484628 L i (j + 1)
    have h := w135702 hm (w050165 (hq.w228972.2.2.eqv.smul ρ) l)
    refine ⟨w883080 eq h.1, w995287 eq ?_⟩
    have := h.2.2 _ (w238697 hu.1 l) hle
    rwa [w153544] at this

end ErdosWoods.Three.Residue
