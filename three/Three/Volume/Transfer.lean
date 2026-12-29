import Three.Volume.Scale
import Three.Volume.Window

/-!
# From normalized volume to the length comparison

The last step of Project 11, P.M26061, asks only for three numerical
bounds on m. In particular the normalization F need only occur once
in m. This separation lets the two box scales be chosen independently.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961 w357961.w075803 w439130.E

/-- The lower and upper polynomial tests with normalization F. -/
def Law {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (s : Scale) (e : ℝ) (k : ℕ) (F : ℝ) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
      (X : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    w560388.v307400 ζ (σ ^ 2) → w080701.w369767 (fun ω α => X α ω) → m ≤ σ → σ ^ 3 ≤ p →
    w877795 p dep ((1 - e) * (s.base.N * σ)) e k y fun x x' => F *
      w919496.rel (realize s ζ X σ y (x.map (w300223 e))) (realize s ζ X σ y (x'.map (w300223 e)))

/-- The lower and upper polynomial tests with normalization F. -/
def StrictLaw {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (s : Scale) (e : ℝ) (k : ℕ) (F : ℝ) (m : ℕ) (r : ℝ := 2)
    (cuts : List (Finset ι × ℝ) := []) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
      (X : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    w560388.v307400 ζ (σ ^ 2) → w080701.w369767 (fun ω α => X α ω) → m ≤ σ → σ ^ 3 ≤ p →
    Tuned p dep ((1 - e) * (s.base.N * σ)) e k y (fun x x' => F *
      w919496.rel (realize s ζ X σ y (x.map (w300223 e))) (realize s ζ X σ y (x'.map (w300223 e)))) r cuts

theorem StrictLaw.original {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    {s : Scale} {e : ℝ} {k : ℕ} {F : ℝ} {m : ℕ} (law : StrictLaw dep n s e k F m)
    (he : 0 ≤ e) (small : e ≤ 1/4) : Law dep n s e k F m := by
  intro p _ _ W ζ σ X V y ex un floor bound
  exact (law p W ζ σ X y ex un floor bound).original
    (mul_nonneg (by linarith) (mul_nonneg s.base.w161285.le
      ((Nat.cast_nonneg _).trans floor))) he

theorem transfer {T : w673368} {start : T.V → ℝ} {s : Scale} {e F : ℝ} {k m J₀ Q : ℕ}
    (tk : T.k = k) (hk : 0<k) (he : 0≤e) (he' : e≤1/4) (hf : 0≤F)
    (hn : s.base.N ≤ 1) (km : k+1 ≤ m)
    (low : (k:ℝ) ≤ (1-e)*(s.base.N*m)) (high : F*k ≤ (1-e)*m)
    (law : Law T.dep T.n s e k F m)
    (cmp : ∀ J : ℝ, J₀≤J → Comparison (w405816 e T) (fun v => (1-e)*start v-e) s m Q J) :
    w123803 T start e J₀ Q := by
  subst k
  have pk : (0:ℝ)<T.k := by exact_mod_cast hk
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  intro J hJ M hM hM'
  obtain ⟨q,hq,hqM,cap,hy⟩ := cmp J hJ M hM hM'
  refine ⟨q,hq,hqM,cap,fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, away, ex, un, floor, bound, rules⟩ :=
    hy y a (w407216 hV)
  have pσ : 0<σ := pm.trans_le floor
  have σ1 : 1≤σ := (show (1:ℝ) ≤ m from by exact_mod_cast (show 1 ≤ m by omega)).trans floor
  have eq : (1-e)*(s.base.N*σ)≤σ :=
    (mul_le_of_le_one_left (mul_nonneg s.base.w161285.le pσ.le) (by linarith)).trans
      (mul_le_of_le_one_left pσ.le hn)
  refine ⟨p,hp,(1-e)*(s.base.N*σ),away,?_,?_,?_,fun y' hy' => ?_⟩
  · exact_mod_cast (show (T.k:ℝ)+1 ≤ m by exact_mod_cast km).trans
      (floor.trans ((le_self_pow₀ σ1 (by norm_num : (3:ℕ)≠0)).trans bound))
  · exact low.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left floor s.base.w161285.le)
      (by linarith))
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (mul_nonneg s.base.w161285.le pσ.le)) eq 3).trans bound
  have tests := law p W ζ σ X y' ex un floor bound
  refine ⟨_,tests,w106077 he he' hf ?_ tests.nonneg (rules y' hy')⟩
  rwa [mul_one_div,mul_one_div,div_le_div_iff₀ pm pk]

end ErdosWoods.Three.Volume
