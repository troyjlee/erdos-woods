import P.M80661
import P.M26091
import P.M59184
import P.M16751
import P.M50245

/-!
# A linear bound for two approximately ordered rules

Conjugating the two shears by a third one exchanges the two variables,
up to one sign. Projection to the variable we kept recovers the distance
between the rules directly. The possible nonzero invariant part of the
second rule is charged just once.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466
open scoped NNReal

section
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {x y z : (w131897 → Γ) → W.M.F} {d e f ν : ℝ}

omit [AddCommGroup Γ] in
private theorem projected {F D : w131897 → Γ} (uniform : w369767 (v908891 F D))
    (hx : w762319 x) (hy : Eqv y) :
    w831599 F (x F ⊞₂ y D) = x F ⊞₂ w962033 (y D) := by
  have hh := w680648 uniform.v255836
    (show w704569 (fun _ => ()) D from fun _ _ _ => rfl)
    (hx.w252960 _ uniform.v206528) (hx.eqv.v062926 uniform.v206528) (hy.v062926 uniform.snd)
  rw [w487753] at hh
  refine Eq.trans (w542026 ?_ ?_ _) hh
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun _ _ h => Prod.ext h rfl

/-- The three elementary shears send `(D,F)` to `(F,-D)`. -/
theorem three_shears (hx : w762319 x) (hy : Eqv y)
    (h₁ : w838105 d x y) (h₂ : w838105 e y z)
    (hz : ∀ E, w369767 E → dist (x E) (z E) ≤ f)
    (hν : ∀ E, w369767 E → w225675 (w962033 (y E)) ≤ ν)
    (F : w131897 → Γ) (hF : w369767 F) :
    dist (y F) (x F) ≤ 2*d + e + 2*f + ν := by
  obtain ⟨D, hD, hi⟩ := w264918 Γ hF.1
  have pair := w250976.2 ⟨hD,hF,hi⟩
  let N := fun ω => -D ω
  let U := fun ω => D ω + F ω
  have n : w369767 (v908891 N F) := pair.w381272 (fun _ => Equiv.neg _)
  have middle : w369767 (v908891 N U) := by
    have uu := n.swap.w153800 (fun a => -a)
    have up : (fun ω => F ω + -N ω) = U := by ext ω; simp [N,U,add_comm]
    rw [up] at uu
    exact uu.swap
  have first : dist (x D ⊞₂ y F) (x U ⊞₂ y F) ≤ d :=
    (dist_comm _ _).trans_le (h₁ D F pair)
  have second : dist (x U ⊞₂ y F) (x U ⊞₂ y N) ≤ e + 2*f := by
    have h := h₂ N U middle
    rw [show (fun ω => N ω + U ω) = F by ext ω; simp [N,U],
      w661912 (y F), w661912 (y N)] at h
    have p := (w181844.w834225 (x U) (z U) (y F)).trans (hz _ middle.snd)
    have q := (w181844.w834225 (x U) (z U) (y N)).trans (hz _ middle.snd)
    exact (dist_triangle4 _ (z U ⊞₂ y F) (z U ⊞₂ y N) _).trans (by linarith only [h,p,q,dist_comm (x U ⊞₂ y N) (z U ⊞₂ y N)])
  have third : dist (x U ⊞₂ y N) (x F ⊞₂ y N) ≤ d := by
    have h := h₁ U N middle.swap
    rw [show (fun ω => U ω + N ω) = F by ext ω; simp [N,U]] at h
    rwa [dist_comm]
  have all : dist (x D ⊞₂ y F) (x F ⊞₂ y N) ≤ 2*d+e+2*f :=
    (dist_triangle4 _ (x U ⊞₂ y F) (x U ⊞₂ y N) _).trans (by linarith only [first,second,third])
  have base := (w181844.w207485 F _ _).trans all
  rw [w106827 hi (w181844.w656511 F) (hx.w252960 D hD) (hx.eqv.v062926 hD)
    (hy.v062926 hF),w181844.w845051 (hy.v062926 hF),projected n.swap hx hy] at base
  exact (dist_triangle _ (x F ⊞₂ w962033 (y N)) _).trans (add_le_add base
    ((dist_comm _ _).trans_le ((w809199 _ _).trans_le (hν N n.v206528))))

end
/-- For nested intervals the square of the distance is at most the
difference of the squared norms. -/
theorem nested_distance {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]
    {D : v873289 W} {η η' : ℝ} {l : ℝ≥0}
    (L : w057328 D η l) (L' : w057328 D η' l)
    (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l)
    (he : η ≤ η') (j : ℕ) (E : w131897 → ZMod (p^j)) (hE : w369767 E) :
    dist (l • L.G j E) (l • L'.G j E) ^ 2 ≤
      (l : ℝ)^2 * ((j : ℝ) * (v489123 η' - v489123 η)) := by
  have sub : w247121 η l ⊆ w247121 η' l := by
    intro a ha
    simp only [w247121,lo,v579514,Set.mem_Ioo] at ha ⊢
    exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [he]) l.2) ha.1,
      lt_of_lt_of_le ha.2 (mul_le_mul_of_nonneg_left (by linarith only [he]) l.2)⟩
  have le := w560388.v707039 h' h sub L' L j
  have hip := w504155 (ϱ := 1) (L.good j).w228972
    (by simpa only [one_smul] using (L.good j).w963061 h) hE.1
    (f := id) hE ((L'.good j).w228972.eqv.v062926 hE) (w405072.1 (v171196.1 le) E hE)
  have hd := w439130.E.w999802.w827872.w999721 hip
  simp only [Function.id_comp] at hd
  rw [w903466.v039638, mul_pow, dist_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith only [hd, (L.good j).w803044 h hE, (L'.good j).w803044 h' hE]

end ErdosWoods.Three.Residue
