import Three.Residue.Major

/-!
# A minor lifted from a pair of truncated residue rings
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
variable {D : v873289 W} {η : ℝ} {l : ℝ≥0} (L : w057328 D η l)
  (h : w080701.w478944 p η l) (hk : 6 ≤ k)
  (hc : Function.Injective fun a => (c a : ZMod p))

variable (α : ℝ≥0)
def coupled (j n : ℕ) (E : w131897 → ZMod (p ^ n) × ZMod (p ^ n)) (v : ℤ) :=
  (w170394 η l * α) • (L.G (j+1)).up n
    (v642264 (fun ω => (E ω).1) (fun ω => (E ω).2) v) ⊞₂
  (w170394 η l * α) • (L.G j).up n (fun ω => (E ω).2)

variable {j n : ℕ} (hj : j < n)
include hj in
theorem coupled_good (v : ℤ) : w762319 (fun E => coupled L α j n E v) := by
  have good := w285264 (w352282.w238697 (w990687 hj (L.good (j+1)).w228972) ((w170394 η l * α)))
    (w352282.w238697 (w990687 hj.le (L.good j).w228972) ((w170394 η l * α)))
  refine ⟨fun σ E hE => ?_,fun E hE => ?_⟩
  · have joint : w369767 (v908891 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
    have a := w502244.w926828 joint v
    dsimp only [coupled]
    rw [w497732,(w352282.w238697 (w990687 hj (L.good (j+1)).w228972)
      ((w170394 η l * α))).eqv σ _ a.v206528,
      (w352282.w238697 (w990687 hj.le (L.good j).w228972)
      ((w170394 η l * α))).eqv σ _ joint.snd]
    rfl
  · have joint : w369767 (v908891 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
    have n := good.w252960 _ (w502244.w926828 joint v)
    simp only [w357961.w560388.v362312.v224196] at n
    exact n

abbrev trunc (p j : ℕ) {n : ℕ} [Fact p.Prime] (E : w131897 → ZMod (p^n) × ZMod (p^n)) :=
  v908891 (v040221 p j ∘ fun ω => (E ω).1) (v040221 p j ∘ fun ω => (E ω).2)

def probe (j n : ℕ) (c : Fin k → ℤ) (E : w131897 → ZMod (p^n) × ZMod (p^n)) :=
  let r := (w170394 η l * α)
  let q := w583508.mul r (L.G (j+1))
  assay (G:=L.G j) q r (v259673 p c) (trunc p (j+1) E)

variable (hn : ∀ a, (c a : ZMod p) ≠ 0)
include h hj hc in
theorem probe_eq {E : w131897 → ZMod (p^n) × ZMod (p^n)} {Θ : Type} {Z : w131897 → Θ}
    {y : Fin k → W.M.F} (hE : w369767 E) (hi : Indep E Z) (hy : ∀ a, v050344 Z (y a)) :
    w512847 p c (fun a => coupled L α j n E (c a) ⊞₂ y a) 0 =
      probe L α j n c E ⊞₂ w512847 p c y 0 := by
  obtain ⟨O,hG',-⟩ := L.step j
  have hG := L.good j
  have hj' : j+1 ≤ n := hj
  have join : w369767 (v908891 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  have low : ((L.G j).up (j + 1)).up n = (L.G j).up n := w204390 j.le_succ hj' _
  have shift : w229237 (w583508.mul ((w170394 η l * α)) ((L.G (j + 1)).up n))
      (w583508.mul ((w170394 η l * α)) ((L.G j).up n)) := by
    refine w229237.smul (fun L₁ L₂ hL => ?_) _
    rw [← low]
    exact w365471 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have source : ∀ a, w501155 (w583508.mul ((w170394 η l * α)) ((L.G (j + 1)).up n))
      (w583508.mul ((w170394 η l * α)) ((L.G j).up n)) (fun ω => (E ω).1)
      (fun ω => (E ω).2) (v272779 p (c a)) = coupled L α j n E (c a) :=
    fun a => shift.w372104 join (c a)
  have ext := (w224038 hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (w170394 η l * α)
  rw [mul_one] at hq
  rw [w024930 (w:=fun v => _ ⊞₂ _) (fun v => congrArg₂ (· ⊞₂ ·) (source v) (ext v)) 0, w024930 ext 0]
  have loweq : w501155 (w583508.mul (w170394 η l * α) ((L.G (j+1)).up n))
      (w583508.mul (w170394 η l * α) ((L.G j).up n)) (fun ω => (E ω).1) (fun ω => (E ω).2) =
      w501155 (w583508.mul (w170394 η l * α) (L.G (j+1)))
        (w583508.mul (w170394 η l * α) ((L.G j).up (j+1)))
        (v040221 p (j + 1) ∘ fun ω => (E ω).1) (v040221 p (j + 1) ∘ fun ω => (E ω).2) := by
    rw [← w628150 hj', ← low]
  rw [loweq]
  have sm : w704569 (trunc p (j + 1) E) E :=
    fun _ _ e => by simp only [trunc,v908891,Function.comp_apply,e]
  simp only [v272779,Int.cast_zero]
  refine hq.w487303 h hG (w289219 hj' hj' join) _ (hi.mono sm fun _ _ e => e) _ (fun v hv => ?_) _
  obtain ⟨a,rfl⟩ : ∃ a, v272779 p (c a) = v := by simpa [v259673] using hv
  exact (ext a).symm ▸ hy a

variable (ha : (1:ℝ)/2 ≤ α) (hb : α ≤ 1)
include h hj hc hk hn ha hb in
theorem paired : Major c (coupled L α j n) := by
  have zero : ((0:ZMod p) : OnePoint (ZMod p)) ∉ v259673 p c := by
    simpa [v259673,v272779] using hn
  have n₃ : 6 ≤ (v259673 p c).card := (w612760 hc).symm ▸ hk
  obtain ⟨good,minor⟩ := at_origin h L ha hb j _ n₃ zero
  have red : ∀ E : w131897 → ZMod (p^n) × ZMod (p^n),
      w369767 E → w369767 (trunc p (j+1) E) := fun E hE =>
    w289219 hj hj (show w369767 (v908891 (fun ω => (E ω).1) fun ω => (E ω).2) from hE)
  refine ⟨coupled_good L α hj,probe L α j n c, ⟨fun σ E hE => good.eqv σ _ (red _ hE),
    fun E hE => good.w252960 _ (red _ hE)⟩, ?_, ?_⟩
  · have lo : ((L.G j).up (j + 1)).up n = (L.G j).up n := w204390 j.le_succ hj _
    intro E F hEF
    have joined : w369767 (v908891 (trunc p (j+1) E) (trunc p (j+1) F)) :=
      w250976.mpr ⟨red _ hEF.v206528, red _ hEF.snd,
        hEF.v255836.mono (fun _ _ e => by simp only [trunc,v908891,Function.comp_apply,e])
          (fun _ _ e => by simp only [trunc,v908891,Function.comp_apply,e])⟩
    have ok := minor _ _ joined
    rw [w612760 hc] at ok
    have zero : ∀ (A : w131897 → ZMod (p^n) × ZMod (p^n)), coupled L α j n A 0 =
        phys (G:=L.G j) (w583508.mul ((w170394 η l * α)) (L.G (j+1))) ((w170394 η l * α))
          (trunc p (j+1) A) := by
      intro A
      have e : ∀ A B : w131897 → ZMod (p^n), v642264 A B 0 = A :=
        fun A B => by funext w; simp [v642264]
      unfold coupled
      rw [e,←lo]
    have t : trunc p (j+1) (fun ω => E ω + F ω) =
        fun ω => trunc p (j+1) E ω + trunc p (j+1) F ω := by
      funext ω
      exact Prod.ext (w315292 (show j+1 ≤ n from hj) _ _) (w315292 (show j+1 ≤ n from hj) _ _)
    dsimp only
    rw [zero,zero,t]
    exact ok
  intro Θ E Z y hE hz hy
  exact probe_eq L h hc α hj hE hz hy

end Table
end ErdosWoods.Three.Residue
