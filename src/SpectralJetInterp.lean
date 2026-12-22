import SpectralJetReading

/-!
# Interpolate the tops of typed jet and literal readings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep (see)
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X} {I : Sector}
  {t a d h : ℝ} {g : Band} {W : World L.series} {r : X → 𝓞 K}
  (T : Frame L.series P b) (s : Jets.Slot v.resPrime K) (j : ℕ)

theorem watch_interp (hr : E.Typed I r) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : h = (1-t)*a + t*d)
    (ea : g.hi*a ≤ b.energy) (ed : g.hi*d ≤ b.energy) :
    Read.Interp t (watch T I s j g E a r) (watch T I s j g E d r)
      (watch T I s j g E h r) := by
  let F (i : L.ι) (x : X) := T.global i (r x)
  have hf : ∀ᶠ i in L.U, E.Local (Env.atom I (T.X i)) (F i) :=
    .of_forall fun i => Env.local_atom.mpr (hr.post (T.global i))
  have hg : ∀ᶠ i in L.U, (Env.atom I (T.X i)).Typed I id :=
    .of_forall fun _ => Env.typed_atom
  have hw := (T.curved_jet I s j (rect_chord ht ha hd he ea ed) (fun _ => id)).comap
    (B:=fun _ => E) hf
  rw [Read.comap_read hf hg,Read.comap_read hf hg,Read.comap_read hf hg] at hw
  exact hw

omit [NumberField K] in
theorem see_interp {ι : Type} {u : Ultrafilter ι} (L : Series u) {Z : Type}
    (w : X → Z) (he : h = (1-t)*a + t*d) :
    Read.Interp t (see L E a w) (see L E d w) (see L E h w) :=
  Read.interp_tap _ (by rw [he,up_add,up_mul,up_mul])

#print axioms watch_interp
#print axioms see_interp

end ErdosWoods.Comparison.Orders.Tree.Polar
