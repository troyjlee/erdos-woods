import OrdersScalarNominal

/-! # Recovering nominal intervals, including their endpoints, from the scalar packet -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Haar
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) {C : Finset ℝ}
    (Y : Division (base v.resPrime) C) (f : Weight A E)

open Cone ProbeCalculus WindowPrice Jet.Scalar
variable {Q : Prism v.resPrime E} {b : Budget v.resPrime} {κ t : ℝ}
  {Z : ScaledModel v κ}
  {X : Type} [Finite X] [Nonempty X] {M : Env X}
  {W : World Z.series} {I : Sector} {x : X → 𝓞 E} {S : Test E M}
  {T : Frame Z.series Q b}

variable {c : ℝ} {v A Y f}
open Profile

omit [IsGalois ℚ E] in
theorem board_cover (hk : 0 < κ) (hc : 0 < c) (I : A.Piece)
    (sub : A.panelCuts v.resPrime ⊆ C) (Y : Division (Haar.base v.resPrime) C)
    {z : ℝ} (hz : z ∈ (I.val.scale κ hk).scale c hc) :
    ∃ D ∈ Y.parts, ∃ m ∈ A.hits v.resPrime (sample D) I, z/freq v κ m ∈ D.scale c hc := by
  rw [Band.mem_scale,Band.mem_scale] at hz
  have hh : 1 ≤ z/c/κ := by simpa [A.start] using (A.cells.under _ I.property hz).1
  have hp := prime_gt v.resPrime
  obtain ⟨m,hm,hu⟩ := exists_nat_pow_near hh hp
  let u := z/c/κ/(v.resPrime.val:ℝ)^m
  have ht := pow_pos (one_pos.trans hp) m
  have hu' : u ∈ Haar.base v.resPrime :=
    ⟨(le_div_iff₀ ht).mpr ((one_mul _).trans_le hm),
      (div_lt_iff₀ ht).mpr (by simpa [pow_succ',Haar.base] using hu)⟩
  obtain ⟨D,hD,h⟩ := Y.cover u hu'
  refine ⟨D,hD,m,?_,?_⟩
  · rw [A.hits_const (Y.clean D hD) sub (sample_mem D) h,A.hits_iff hu'.1,show (v.resPrime.val:ℝ)^m * u = z/c/κ from mul_div_cancel₀ _ ht.ne']
    exact hz
  · rw [Band.mem_scale]
    simpa only [u,freq,div_mul_eq_div_div,div_right_comm] using h


theorem yields_one {x : W.Val (fun _ => 𝓞 E)} (hc : 0 < c)
    (g : Gal(E/ℚ)) (J : A.Piece) (hj : f g J = 1)
    (hp : W.Has (leafProbe v A T I Y f hc t).raw (fun i a => modO _ (x i a)))
    {D : Band} (hd : D ∈ Y.parts) {m : ℕ} (hm : m ∈ A.hits v.resPrime (sample D) J) :
    W.Supplies (.full I) (T.jet I (m,emb v g⁻¹) 1 (Strip.rect b (D.scale c hc) t)) (T.push W x) := by
  apply World.supplies_full.mpr
  let L := enumerate v A f (sample D)
  have he : L.count (location v m g) = 1 := (enumerate_at v A g f hm).trans hj
  have hl := List.count_pos_iff.mp (show 0 < L.count (location v m g) from he.symm ▸ one_pos)
  have hle := Finset.le_sup (f:=fun B => joint T I (enumerate v A f (sample B))
      (Strip.rect b (B.scale c hc) t)) hd
  rw [leafProbe,BProbe.raw_pull,World.has_pull] at hp
  refine hp.2.mono (BProbe.raw_mono (le_trans ?_ hle))
  have hw := Finset.le_sup (f:=fun i => T.jet I i (L.count i) (Strip.rect b (D.scale c hc) t))
    (List.mem_toFinset.mpr hl)
  rw [he] at hw
  exact hw

theorem contains_leaf [Profiles] (hc : 0 < c) (hk : 0 < κ) (ht : 0 ≤ t)
    (sub : A.panelCuts v.resPrime ⊆ C) (hr : Ready T) (h : Enough v A Y f b hc t)
    (g : Gal(E/ℚ)) (J : A.Piece) (hj : f g J = 1)
    (hx : M.Typed I x) :
    (Jet.leaf g⁻¹ hx ((J.val.scale κ hk).scale c hc) t).read Z ≤
        Jet.Scalar.reading I M x (leafProbe v A T I Y f hc t) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ha,hp⟩ := (sees I hx).mp hz
  have ht' := ha.typed (f:=fun _ => x) (Filter.Eventually.of_forall fun _ => hx)
  have hz' := ha.zero.map (fun _ => x)
  rw [Jet.leaf,Test.read_win,Win.slope_one (w := Win.marker _ _ _) rfl,
    Win.sees_read,Band.lid_zero]
  refine ⟨ha,?_⟩
  let D₀ := (J.val.scale κ hk).scale c hc
  let F (B : Band) := Strip.rect b (B.scale c hc) t
  let y : W.Val (fun _ => 𝓞 E) := fun i e => x (z i e)
  change Z.RealizesProfile W (.full I) (D₀.up 0 t) ((g⁻¹)⁻¹ • y)
  refine ScaledModel.RealizesProfile.of_cover
    (s:=Y.parts.sigma (fun B => A.hits v.resPrime (sample B) J))
    (f:=fun i r => F i.1 (r / freq v κ i.2)) ?_
    (fun _ _ => (scaled_win hk _ _).toRadial) (D₀.window_up ..).toRadial ?_
  · rintro ⟨B,m⟩ h₁
    obtain ⟨hd,hm⟩ := mem_sigma.mp h₁
    have hs' : m ≤ b.shifts := (h B hd).2.1 (location v m g)
      (List.count_pos_iff.mp (by rw [enumerate_at v A g f hm,hj];exact one_pos))
    apply (hr.iff_realizesProfile (W:=W) (x:=y) (τ:=g⁻¹) (c:=.full I) (g:=F B) hs' ht' hz').mp
    exact yields_one (T:=T) (x:=y) (W:=W) (Y:=Y) (I:=I) (f:=f) (D:=B) (m:=m)
      hc g J hj hp hd hm
  · intro r _
    by_cases h₁ : r ∈ D₀
    · obtain ⟨B,hB,m,hm,he⟩ := board_cover hk hc J sub Y h₁
      refine ⟨⟨B,m⟩,mem_sigma.mpr ⟨hB,hm⟩,?_⟩
      rw [D₀.up_of_mem _ _ h₁,max_eq_right ht]
      exact ((h B hB).1.of_mem he).symm.le
    obtain ⟨B,hB,m,hm,_⟩ := board_cover hk hc J sub Y D₀.lo_mem
    refine ⟨⟨B,m⟩,mem_sigma.mpr ⟨hB,hm⟩,?_⟩
    rw [D₀.up_of_notMem _ _ h₁]
    exact (F B).nonneg _

#print axioms contains_leaf
end ErdosWoods.Comparison.Orders.Radicals
