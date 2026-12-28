import P.M81368

/-!
# Comparison with an independent orbit

Lift symmetrization as in Project 11, M87571, but keep a second row. The first
row must respect the prescribed coordinates. The second doubles independently,
so its centered norm grows by exactly √2. At a good residue prime the two
approximants agree up to a permutation, which suffices to compare norms once
after all the doublings.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped NNReal BigOperators
noncomputable section
namespace w403962.v288354
open w357961 w357961.w075803 w903466

variable {A : v746865} {d : v622112 A} {n : ℕ}

def Paired (S : w361980 d n) (I : Finset v642603) (y z : A.M.F) (e m : ℝ) : Prop :=
  S.w992336 m fun P => ∃ (Γ : Type) (E : w131897 → Γ) (w : (A.res P).M.F) (h : w354531),
    Indep E (w080701.w886509 I) ∧ (∀ k : w354531, w205776 k E = E → k • w = w) ∧
    dist (A.w420401 P y) w ≤ e ∧ dist (A.w420401 P z) (h • w) ≤ e

theorem paired_self {S : w361980 d n} {I : Finset v642603} {y : A.M.F} {e m : ℝ}
    (h : w672840 S I y e m) : Paired S I y y e m := by
  obtain ⟨B,hB,hy⟩ := h
  refine ⟨B,hB,fun P hP hbad => ?_⟩
  obtain ⟨Γ,E,w,ind,fix,le⟩ := hy P hP hbad
  exact ⟨Γ,E,w,1,ind,fix,le,by rwa [one_smul]⟩

private theorem centered_reduction (P : Nat.Primes) (y : A.M.F) :
    w225675 (A.w420401 P y).w219048 = w225675 y.w219048 := by
  rw [← A.w466093 P y.w219048, w560912.w219048, w560912.w219048, A.w997375, A.w194888]

private theorem centered_smul (P : Nat.Primes) (w : (A.res P).M.F) (k : w354531) :
    w225675 (k • w).w219048 = w225675 w.w219048 := by
  have eq : (k • w).w219048 = (A.res P).v481252 k w.w219048 := by
    change ((A.res P).v481252 k w).w219048 = _
    rw [w560912.w219048, (A.res P).w882102]; rfl
  rw [eq, w903466.w225675, w903466.w225675,
    ← ((A.res P).w342734 k).dist_eq w.w219048 0, (A.res P).w396783]

theorem Paired.bound {S : w361980 d n} {I : Finset v642603} {y z : A.M.F} {e m : ℝ}
    (h : Paired S I y z e m) (hm : m < S.w473136.card) :
    w225675 y.w219048 ≤ w225675 z.w219048 + 2 * e := by
  obtain ⟨B,hB,hgood⟩ := h
  obtain ⟨P,hP,hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B.card < S.w473136.card by exact_mod_cast hB.trans_lt hm)
  obtain ⟨Γ,E,w,k,_,_,h₁,h₂⟩ := hgood P hP hbad
  have l := dist_triangle (A.w420401 P y).w219048 w.w219048 0
  have r := dist_triangle (k • w).w219048 (A.w420401 P z).w219048 0
  rw [dist_comm (k • w).w219048 (A.w420401 P z).w219048] at r
  have t := centered_smul (A := A) P w k
  have hm₁ : w357961.v296260 ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
  have h₃ := (w560912.w473092 hm₁ _ _).trans h₁
  have h₄ := (w560912.w473092 hm₁ _ _).trans h₂
  rw [← centered_reduction P y, ← centered_reduction P z]
  unfold w903466.w225675 at t ⊢
  linarith

private theorem move_fixed {Γ : Type} (E : w131897 → Γ) {X : Type} [MulAction w354531 X]
    {w : X} (fix : ∀ g : w354531, w205776 g E = E → g • w = w)
    {g k : w354531} (h : w205776 g E = w205776 k E) : g • w = k • w := by
  have ht := fix (k⁻¹ * g) <| by
    change w205776 k⁻¹ (w205776 g E) = E
    rw [h]; exact funext fun ω => congrArg E (k.1.symm_apply_apply ω)
  simpa [mul_smul] using congrArg (k • ·) ht

open w080701 in
private theorem match_pair {Γ : Type} (E : w131897 → Γ) {X : Type} [MulAction w354531 X]
    {w : X} (fix : ∀ g : w354531, w205776 g E = E → g • w = w)
    (g h k : w354531) (ig : Indep (w205776 g E) E)
    (ik : Indep (w205776 k (w205776 h E)) (w205776 h E)) :
    ∃ f : w354531, f • w = h • w ∧ f • g • w = k • h • w := by
  have law : w294322 (w205776 g E) (w205776 k (w205776 h E)) := fun c =>
    (w063112.w846984 ig.2.1 g c).trans (w063112.w846984 ig.2.1 (k*h) c).symm
  obtain ⟨f,h₁,h₂⟩ := w063112.w058781 (ig.1.v908891 ig.2.1) (ik.1.v908891 ik.2.1)
    (w063112.w083852 ig ik law fun c => (w063112.w846984 ig.2.1 h c).symm)
  refine ⟨f, move_fixed E fix h₂, ?_⟩
  rw [← mul_smul, ← mul_smul]
  exact move_fixed E fix h₁

private theorem box_error (P : Nat.Primes) (y : A.M.F) (v : (A.res P).M.F)
    (g : w354531) {e δ : ℝ} (hy : dist (A.w420401 P y) v ≤ e)
    (h : dist (A.w420401 P (y ⊞₂ g • y)) (A.w420401 P y ⊞₂ A.w420401 P (g • y)) ≤ δ) :
    dist (A.w420401 P (y ⊞₂ g • y)) (v ⊞₂ g • v) ≤ 2 * e + δ := by
  have hr : A.w420401 P (g • y) = g • A.w420401 P y := A.w925127 P g y
  rw [hr] at h
  refine (dist_triangle _ _ _).trans (add_le_add h (w933315 _ _ _ _) |>.trans ?_)
  rw [dist_smul]; linarith

private theorem support_of_finite {ι : Type} (W : Finset ι) (q : ι → Finset v642603 → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset v642603, ∀ i ∈ W, q i N := by
  classical
  choose! J hJ using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (hJ i hi)⟩

theorem orbit_sq (g : w354531) (y : A.M.F) :
    w225675 (y ⊞₂ g • y).w219048 ^ 2 = 4 * w225675 y.w219048 ^ 2 - dist y (g • y) ^ 2 := by
  have mass : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have eq : w225675 (g • y).w219048 = w225675 y.w219048 := w010284.w225110 g y
  have mean : (g • y).v463997 = y.v463997 := w058570.w882102 A.tow058570 g y
  have add := w903466.w909958 y.w219048 (g • y).w219048
  have hd := w903466.v758105 y.w219048 (g • y).w219048
  have hh : dist y (g • y) ^ 2 = dist y.w219048 (g • y).w219048 ^ 2 := by
    rw [w560912.w633724 mass y (g • y), mean]
    ring
  rw [← w403962.v767908.w333656]
  rw [eq] at add hd
  linarith

private theorem smul_small {S : w361980 d n} {y : A.M.F} (h : S.w623600 y)
    (g : w354531) : S.w623600 (g • y) := by
  exact ⟨h.1.v481252 g, w352097.w028290 h.2.1 g, (d.w316874 g h.1).le.trans h.2.2⟩

theorem Paired.double (hR : w982958.w357733) {S : w361980 d n} {I : Finset v642603}
    {y z : A.M.F} {e m : ℝ} (h : Paired S I y z e m)
    (hy : S.w623600 y) (hz : S.w623600 z) :
    ∃ g k : w354531, w286576 I g ∧
      w225675 (z ⊞₂ k • z).w219048 = Real.sqrt 2 * w225675 z.w219048 ∧
      Paired S I (y ⊞₂ g • y) (z ⊞₂ k • z) (2 * e + S.w675907) (m + 2 * S.w068945) := by
  classical
  obtain ⟨B,hB,good⟩ := h
  obtain ⟨N,hN⟩ := support_of_finite S.w473136 (fun P J => P ∉ B → ∃ (Γ : Type)
      (E : w131897 → Γ) (w : (A.res P).M.F) (f : w354531),
      DependsOn E (J : Set v642603) ∧ DependsOn (w205776 f E) (J : Set v642603) ∧
        Indep E (w080701.w886509 I) ∧ (∀ h : w354531, w205776 h E = E → h • w = w) ∧
        dist (A.w420401 P y) w ≤ e ∧ dist (A.w420401 P z) (f • w) ≤ e)
    (fun P J J' sub h hbad => by
      obtain ⟨Γ,E,w,f,hE,hf,rest⟩ := h hbad
      exact ⟨Γ,E,w,f,hE.mono (Finset.coe_subset.2 sub),hf.mono (Finset.coe_subset.2 sub),rest⟩)
    (fun P hP => by
      by_cases hp : P ∈ B
      · exact ⟨∅, fun hn => (hn hp).elim⟩
      obtain ⟨Γ,E,w,f,ind,rest⟩ := good P hP hp
      obtain ⟨J,hE,hf⟩ := w080701.w063112.w334028 ind.1 (ind.1.w205776 f)
      exact ⟨J,fun _ => ⟨Γ,E,w,f,hE,hf,ind,rest⟩⟩)
  set K := N \ I
  have hIK : I ∪ K = I ∪ N := Finset.union_sdiff_self_eq_union
  obtain ⟨g,K',hK',hg⟩ := w080701.w070184 K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have disj : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  obtain ⟨k,N',dis,eq,move⟩ := w491259 z hz.1 N
  refine ⟨g,k,⟨K ∪ K',disj,(w080701.w617952.renaming hg).1⟩,?_,?_⟩
  · refine (sq_eq_sq₀ (w603083 _) (mul_nonneg (Real.sqrt_nonneg _) (w603083 _))).mp ?_
    rw [orbit_sq, eq, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  obtain ⟨B₁,h₁,g₁⟩ := hR.2.2.2.1 S y (g • y) hy (smul_small hy g)
  obtain ⟨B₂,h₂,g₂⟩ := hR.2.2.2.1 S z (k • z) hz (smul_small hz k)
  refine ⟨B ∪ (B₁ ∪ B₂), ?_, fun P hP hp => ?_⟩
  · have le : ((B ∪ (B₁ ∪ B₂)).card : ℝ) ≤ B.card + (B₁.card + B₂.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le B (B₁ ∪ B₂)).trans (Nat.add_le_add_left (Finset.card_union_le B₁ B₂) _)
    linarith
  simp only [Finset.mem_union, not_or] at hp
  obtain ⟨Γ,E,w,f,hE,hf,ind,fix,dy,dz⟩ := hN P hP hp.1
  have dep : DependsOn E ((I ∪ K : Finset v642603) : Set v642603) := by
    rw [hIK]; exact hE.mono (Finset.coe_subset.2 Finset.subset_union_right)
  obtain ⟨ig,ind'⟩ := w097722 E I K K' g disj hKK' dep hg ind
  have ik := w080701.w188743 (move _ hf) hf dis.symm
  obtain ⟨l,hl,hl'⟩ := match_pair E fix g f k ig ik
  refine ⟨Γ × Γ,w080701.v908891 (w205776 g E) E,w ⊞₂ g • w,l,ind',fun h hh => ?_,
    box_error P y w g dy (g₁ P hP hp.2.1).2.1,?_⟩
  · have hw : h • w = w := fix h (congrArg (fun F ω => (F ω).2) hh)
    have hw' : h • g • w = g • w := by
      rw [← mul_smul]; exact move_fixed E fix (congrArg (fun F ω => (F ω).1) hh)
    exact (w058570.w648701 (A.res P) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw hw')
  · have eq' : l • (w ⊞₂ g • w) = f • w ⊞₂ k • f • w :=
      (w058570.w648701 (A.res P) l w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hl hl')
    rw [eq']
    exact box_error P z (f • w) k dz (g₂ P hP hp.2.2).2.1

end w403962.v288354
