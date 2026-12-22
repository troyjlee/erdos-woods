import OrdersReceipt


set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe Transport
variable {α γ J : Type} {R : Panels (v := v) P α}
open SpectralBound
open FlagOverlap (Gets gets_bot gets_sup gets_pull gets_all)
variable {c : Cut} {d H : ℝ}
variable {r : Type} [Fintype r] [Fintype γ]
variable {q m M N : ℕ} [NeZero q] [NeZero m] [NeZero M] [NeZero N]

/-- Coordinates on the mark side after undoing the difference transform. -/
def joined (E : γ → r → 𝓞 K) (x : Inputs K γ r) (j : γ) : 𝓞 K :=
  x.1 j + ∑ i, E j i * x.2 i

omit [NumberField K] [Fintype γ] in
theorem graph_samples {ι : Type} (N : ℕ) (i : ι) (E : γ → r → 𝓞 K)
    (x : Inputs K γ r) :
    graph (packet N E) i (samples N x) = residue N (joined E x) := by
  funext j
  change modO N (x.1 j) + (∑ k, modO N (E j k) * modO N (x.2 k)) =
    modO N (x.1 j + ∑ k, E j k * x.2 k)
  rw [map_add,map_sum]
  simp only [map_mul]

variable {x : W.Val (fun _ => Inputs K γ r)}

theorem signal_received (ht : W.Typed c.I x) (ha : W.At 0 x) (hd : 0 ≤ d)
    (hx : accepts W c d 0 x) (h : M ∣ N) (E : γ → r → 𝓞 K)
    {U : BProbe Z.series c.J (fun _ => γ → ModO K M)}
    (hu : Gets W c d U (fun i ω => residue M (joined E (x i ω)))) :
    Gets W c d (signal h E U) (fun i ω => samples N (x i ω)) := by
  rw [signal_lower,gets_pull hd (accepts_basal ht ha hx)]
  simp_rw [shrink_samples]
  rw [gets_pull hd (accepts_basal ht ha hx)]
  simp_rw [graph_samples]
  exact hu

/-- The first group of taps is on differences. The second is in a
unimodular basis of the independent local flag. -/
def basisTaps (W : World Z.series) (c : Cut) (d : ℝ) (D : ℝ)
    (F : Matrix r r (𝓞 K)) (δ : r → ℝ)
    (x : W.Val (fun _ => Inputs K γ r)) : Prop :=
  Tapped W c (d+D) 0 (fun i ω => (x i ω).1) ∧
  ∀ j, W.HasTapMod c (d+δ j) 0 (fun i ω => ∑ k, F j k * (x i ω).2 k)

theorem flag_received (ht : W.Typed c.I x) (ha : W.At 0 x) (hd : 0 ≤ d)
    (hx : accepts W c d 0 x)
    {D : ℝ} (hD : 0 ≤ D) {F : Matrix r r (𝓞 K)}
    {δ : r → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hf : basisTaps W c d D F δ x) :
    Gets W c d (attend c.J γ N F δ D) (fun i ω => samples N (x i ω)) := by
  rw [attend,linked,gets_sup,gets_pull hd (accepts_basal ht ha hx),
    gets_pull hd (accepts_basal ht ha hx)]
  constructor
  · rw [Gets,raw_tap hD,Probe.shift_tap,add_comm,← up_add]
    exact (tapped_iff (ht.map (fun _ => Prod.fst)) (ha.map (fun _ => Prod.fst))).mp
      hf.1.dvd
  · have hb : Gets W c d ⊥ (fun i ω => residue N (x i ω).2) :=
      gets_bot.mpr ((tapped_iff (ht.map (fun _ => Prod.snd)) (ha.map (fun _ => Prod.snd))).mp
        hx.2.dvd)
    refine gets_all hb fun j _ => ?_
    change Gets W c d ((BProbe.tap (δ j)).pull fun _ => form N (F j))
      (fun i ω => residue N (x i ω).2)
    rw [gets_pull hd hb,Gets,raw_tap (hδ j),Probe.shift_tap,add_comm,← up_add]
    have eq (u : r → 𝓞 K) : form N (F j) (residue N u) = modO N (∑ k, F j k * u k) := by
      rw [map_sum]
      simp only [map_mul]
      rfl
    simp_rw [eq]
    exact (hf.2 j).send_exact (fun _ => (modO N).toAddMonoidHom)

omit [Fintype γ] [NeZero m] in
theorem accepts.add {y : W.Val (fun _ => Inputs K γ r)}
    (h : accepts W c d m x) (k : accepts W c d m y) :
    accepts W c d m (x+y) :=
  ⟨fun j => (h.1 j).add (k.1 j),fun j => (h.2 j).add (k.2 j)⟩

/-- A common prefix, the mark windows on the first summand and the
flagged readings on the sum reveal the portal on the second summand. -/
theorem portal_received {y : W.Val (fun _ => Inputs K γ r)}
    (ht : W.Typed c.I x) (ha : W.At 0 x) (ht' : W.Typed c.I y) (ha' : W.At 0 y)
    (hd : 0 ≤ d) (hh : 0 ≤ H)
    (hx : accepts W c d 0 x) (hy : accepts W c d 0 y)
    (hx' : accepts W c (d+H) q x) (hy' : accepts W c (d+H) q y)
    (h : M ∣ N) (e : m ∣ M) (E : γ → r → 𝓞 K)
    {U : BProbe Z.series c.J (fun _ => γ → ModO K M)}
    (hu : Gets W c d U (fun i ω => residue M (joined E (x i ω))))
    {D : ℝ} (hD : 0 ≤ D) {F : Matrix r r (𝓞 K)}
    {δ : r → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hf : basisTaps W c d D F δ (x+y)) :
    Gets W c d (portal q h e E F δ H D U) (fun i ω => samples (q*N) (y i ω)) := by
  have left : Gets W c d (portal q h e E F δ H D U)
      (fun i ω => samples (q*N) (x i ω)) :=
    Gets.mono (gets_sup.mpr
      ⟨(accepts_hear ht ha hd hh hx (dvd_mul_right q N)).mpr hx',
        signal_received ht ha hd hx (h.trans (dvd_mul_left N q)) E hu⟩)
      (inf_le_left.trans inf_le_left)
  have both : Gets W c d (portal q h e E F δ H D U)
      (fun i ω => samples (q*N) ((x+y) i ω)) :=
    Gets.mono (gets_sup.mpr
      ⟨(accepts_hear (ht.add ht') (ha.add ha') hd hh (hx.add hy) (dvd_mul_right q N)).mpr
         (hx'.add hy'),
       flag_received (ht.add ht') (ha.add ha') hd (hx.add hy) hD hδ hf⟩)
      (inf_le_left.trans inf_le_right)
  unfold Gets at *
  convert both.sub left using 1
  funext i ω
  simp only [Pi.sub_apply,Pi.add_apply,map_add,add_sub_cancel_left]

#print axioms portal_received
#print axioms signal_received
#print axioms flag_received
end ErdosWoods.Comparison.Orders.Jet
