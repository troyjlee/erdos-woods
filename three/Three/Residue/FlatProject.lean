import Three.Residue.NormalShift

/-!
# Exact product projection with one semistable coordinate

Strengthening the estimate in Project 11, P.M80661, by keeping
the normal component orthogonal under the invariant translation.
No control of the second coordinate's invariant component is needed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open scoped NNReal BigOperators
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ Γ' Δ' : Type}

private theorem normal_lower {I I' : Finset v642603} (hd : Disjoint I I') {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (w512847 : DependsOn Z (I : Set v642603)) (hZ' : DependsOn Z' (I' : Set v642603)) {x y u : W.M.F} (hx : w964890 I x)
    (hy : w964890 I' y) (hN : w521195 x) (hN₀ : w521195 (w831599 Z x)) (hu : v050344 (v908891 Z Z') u) :
    dist x (w831599 Z x) ≤ dist (x ⊞₂ y) u := by
  have cc := (w140289 (X := W.M.F) Z).1.w014900 (w140289 Z).2
  have w994276 := (w576907 ((w070183 (X := W.M.F) I).1.w014900 (w070183 I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (w497544 I _) (w497544 I _) ≤ _ at w994276
  rw [w766637 hd hN hx hy, w149863 hd w512847 hZ' hu, NNReal.coe_one, one_mul] at w994276
  have fx : v050344 Z (w831599 Z x) := w441289 cc _
  exact (normal_shift (Z:=Z) (u:=w962033 y) (v:=w831599 Z u)
    ⟨I,hx⟩ ⟨I,fx.w658189 w512847⟩ hN hN₀
    (w441289 (w070370.1.w014900 w070370.2) y) (w441289 cc u)).trans w994276

theorem product_projection_sq {I I' : Finset v642603} (hd : Disjoint I I') {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : DependsOn Z (I : Set v642603))
    (hZ' : DependsOn Z' (I' : Set v642603)) {x y : W.M.F} (hx : w964890 I x) (hy : w964890 I' y) (hN : w521195 x)
    (hN₀ : w521195 (w831599 Z x)) : dist (w831599 (v908891 Z Z') (x ⊞₂ y)) (w831599 Z x ⊞₂ w831599 Z' y) ^ 2 ≤
      0 := by
  obtain ⟨cone, closed⟩ := w140289 (X := W.M.F) (v908891 Z Z')
  obtain ⟨fx, w986635, -⟩ := w304560 (w140289 Z).1 (w140289 Z).2 x
  obtain ⟨w971534, w419095, -⟩ := w304560 (w140289 Z').1 (w140289 Z').2 y
  have w322294 := w172433 (w140289 Z).1 (w140289 Z).2 x
  change v050344 Z (w831599 Z x) at fx
  change v050344 Z' (w831599 Z' y) at w971534
  change w530770 x (w831599 Z x) = w225675 (w831599 Z x) ^ 2 at w986635
  change w530770 y (w831599 Z' y) = w225675 (w831599 Z' y) ^ 2 at w419095
  change _ = w225675 (w831599 Z x) ^ 2 + dist x (w831599 Z x) ^ 2 at w322294
  generalize hx₀ : w831599 Z x = x₀ at *
  generalize hy₀ : w831599 Z' y = y₀ at *
  have w520134 := fx.w658189 w512847
  have w165576 := w971534.w658189 hZ'
  have step₁ : w225675 (w831599 (v908891 Z Z') (x ⊞₂ y)) ≤ w225675 (w831599 (v908891 Z Z') (x ⊞₂ y₀)) :=
    w336074 cone closed fun u hu => hy₀ ▸ w968396 hd hZ' hN hx hy fun g J hg r w513829 =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.w238273 r w513829 w512847) ω) (congrFun hg ω))
  have w278090 := normal_lower hd w512847 hZ' hx w165576 hN (hx₀.symm ▸ hN₀) (w441289 (cone.w014900 closed) (x ⊞₂ y₀))
  have w978985 := w172433 cone closed (x ⊞₂ y₀)
  rw [hx₀] at w278090
  rw [w909958, w450247 hd hN hx w165576] at w978985
  have step₂ : w225675 (w831599 (v908891 Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      w225675 x₀ ^ 2 + w225675 y₀ ^ 2 := by
    rw [w831599]
    linarith only [pow_le_pow_left₀ dist_nonneg w278090 2,w978985,w322294]
  have w440857 : w225675 x₀ ^ 2 + w225675 y₀ ^ 2 ≤ w530770 (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := w828581 (x ⊞₂ y) x₀ y₀
    have h₂ := w828581 x₀ x y
    have h₃ := w828581 y₀ x y
    rw [w450247 hd hN₀ w520134 hy, w044525 x₀, w044525 x₀] at h₂
    rw [w044525 y₀, w044525 y₀, w044525 y₀, w450247 hd hN hx w165576] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | v050344 (v908891 Z Z') v} :=
    cone.box _ (fx.mono (w918754 Z Z')) _ (w971534.mono (w240671 Z Z'))
  have w305471 := (w304560 cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [w909958, w450247 hd hN₀ w520134 w165576, dist_comm] at w305471
  have sq := pow_le_pow_left₀ (w603083 _) step₁ 2
  rw [w831599] at sq ⊢
  linarith
theorem independent_projection_sq {Z₁ : w131897 → Γ'} {Z₂ : w131897 → Δ'} (h : Indep Z₁ Z₂) {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w704569 Z Z₁)
    (hZ' : w704569 Z' Z₂) {x y : W.M.F} (hx : v050344 Z₁ x) (hy : v050344 Z₂ y) (hN : w521195 x) (hN₀ : w521195 (w831599 Z x)) :
    dist (w831599 (v908891 Z Z') (x ⊞₂ y)) (w831599 Z x ⊞₂ w831599 Z' y) ^ 2 ≤
      0 := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := w731748 h
  have := product_projection_sq hd (w601567 h₁ (w276712 w512847 g)) (w601567 h₂ (w276712 hZ' g))
    ((hx.smul g).w658189 h₁) ((hy.smul g).w658189 h₂) (hN.g g) (w622988 g Z x ▸ hN₀.g g)
  rwa [← w497732, ← w622988, ← w622988, ← w497732,
    show v908891 (w205776 g Z) (w205776 g Z') = w205776 g (v908891 Z Z') from rfl, ← w622988, _root_.dist_smul g] at this


theorem independent_projection {Z₁ : w131897 → Γ'} {Z₂ : w131897 → Δ'} (h : Indep Z₁ Z₂)
    {Z : w131897 → Γ} {Z' : w131897 → Δ} (h₁ : w704569 Z Z₁) (h₂ : w704569 Z' Z₂)
    {x y : W.M.F} (hx : v050344 Z₁ x) (hy : v050344 Z₂ y) (hN : w521195 x)
    (hN₀ : w521195 (w831599 Z x)) :
    w831599 (v908891 Z Z') (x ⊞₂ y) = w831599 Z x ⊞₂ w831599 Z' y :=
  dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (independent_projection_sq h h₁ h₂ hx hy hN hN₀) (sq_nonneg _)))

end ErdosWoods.Three.Residue
