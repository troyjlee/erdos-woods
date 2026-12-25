import Three.Charts.Order
import Three.Charts.Mapping

/-!
# Split-error lattice data and local rule transfer

Separating the per-leaf slope errors (`ε_up`, `ε_low`), the submodular defect (`ε_add`),
the single translated-factor error (`ε_fac`), the single Liouville step error (`ε_liou`),
and the finite-field reduction tolerance (`δ_red`) prevents `ε_fac` and `ε_liou` from
being multiplied by the grid leaf count, and weights `δ_red` by `max(f.g, r.γ)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom OriginBound sites costs)
open w403962.w300987 (w440872 w303583)

structure SplitLatticeData (T : w673368) (s : w816080) (k : ℕ)
    (dp : T.V → T.ι → ℝ) (w_single : ℕ)
    (ε_up ε_low ε_add ε_fac ε_liou : ℝ) : Type 1 where
  𝔏 : Type
  [rk : w694147 𝔏]
  val : Atom T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  w899098 : v922959 T.ι T.V → w793557 T.ι T.V → 𝔏 → 𝔏 → ℝ
  w599941 : ∀ x x' : w689164 (Atom T), 0 ≤ io (x.eval val) (x'.eval val)
  w101339 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    w899098 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * w919496.rel S S'
  w699220 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    w899098 r f S S'' ≤ w899098 r f S S' + w899098 r f S' S''
  w315026 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : w689164 (Atom T)) S,
    w899098 r f (x.eval val ⊔ x'.eval val) S ≤
      w899098 r f (x.eval val) S + w899098 r f (x'.eval val) S +
        io (x.eval val) (x'.eval val)
  w144267 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : w689164 (Atom T)) S,
    w899098 r f S (x.eval val ⊓ x'.eval val) ≤
      w899098 r f S (x.eval val) + w899098 r f S (x'.eval val) +
        io (x.eval val) (x'.eval val)
  top : ∀ v (x : w689164 (Atom T)), x.v783589 (Allowed T k) → w756867 x ≤ w_single →
    Ψ v (x.eval val) ≤ ε_up
  w853319 : ∀ v (x x' : w689164 (Atom T)),
    Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
      Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε_add
  w983705 : ∀ v a, Allowed T k a → w541061.w588642.v561655 T v a →
    -ε_low ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    w899098 r f
      (val (G.w816080.w305471 T.dep s ((r.z, true) : w541061.w300491 T) {f.ϖ} r.θ))
      (val (G.w816080.w305471 T.dep s (0 : w541061.w300491 T) {f.ϖ} (f.g + r.θ))) ≤ ε_fac
  w060706 : ∀ r ∈ T.rules, ∀ x x' : w689164 (Atom T),
    x.v783589 (Allowed T k) → x'.v783589 (Allowed T k) →
    x.v783589 (w541061.w588642.v561655 T (some r.z)) →
    x'.v783589 (w541061.w588642.v561655 T none) →
    w756867 x + w756867 x' ≤ w_single →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.w816080.v036057 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        w919496.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => w899098 r f (x.eval val) (x'.eval val)).sum -
        Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε_liou

attribute [instance] SplitLatticeData.rk

namespace SplitLatticeData
variable {T : w673368} {s : w816080} {k w_single : ℕ} {dp : T.V → T.ι → ℝ}
variable {ε_up ε_low ε_add ε_fac ε_liou : ℝ}
variable (L : SplitLatticeData T s k dp w_single ε_up ε_low ε_add ε_fac ε_liou)

def FitsMod (𝒲 : List (w689164 (Atom T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} (ζ : w075803.w745122 W T.n) (σ : ℝ)
    (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n))
    (st : T.V → T.ι → ZMod (p ^ T.n)) (δ_red : ℝ) : Prop :=
  ∀ x ∈ 𝒲, |w919496.val (x.eval L.val) -
    w919496.val ((x.map (G.v995607.map fun v : w541061.w300491 T => st v.1)).eval
      (G.w616971 ζ E σ))| ≤ (w756867 x : ℝ) * δ_red

theorem slope_lower (v : Option T.V) (x : w689164 (Atom T))
    (hx : x.v783589 (Regular T k v)) (hw : w756867 x ≤ w_single) :
    -((w756867 x : ℝ) * ε_low + ((w756867 x : ℝ) - 1) * (ε_up + ε_add)) ≤
      L.Ψ v (x.eval L.val) := by
  induction x with
  | atom a =>
    have h0 := L.w983705 v a hx.1 hx.2
    simp only [w756867, w689164.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 x + w756867 y ≤ w_single := hw
    have htop := L.top v (x ⊓ y) ⟨hx.mono fun _ h => h.1, hy.mono fun _ h => h.1⟩ hw'
    have hsub := L.w853319 v x y
    have hnn := L.w599941 x y
    have hx' := ihx hx (by omega)
    have hy' := ihy hy (by omega)
    simp only [w756867, w689164.eval, w689164.w148012] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 x + w756867 y ≤ w_single := hw
    have htop := L.top v (x ⊔ y) ⟨hx.mono fun _ h => h.1, hy.mono fun _ h => h.1⟩ hw'
    have hsub := L.w853319 v x y
    have hnn := L.w599941 x y
    have hx' := ihx hx (by omega)
    have hy' := ihy hy (by omega)
    simp only [w756867, w689164.eval, w689164.w325544] at *
    push_cast
    linarith

theorem io_upper (hadd : 0 ≤ ε_add) (v : Option T.V) (x x' : w689164 (Atom T))
    (hx : x.v783589 (Regular T k v)) (hx' : x'.v783589 (Regular T k v))
    (hw : w756867 x + w756867 x' ≤ w_single) :
    L.io (x.eval L.val) (x'.eval L.val) ≤
      ((w756867 x : ℝ) + w756867 x') * (ε_up + ε_low + ε_add) := by
  have hsup := L.top v (x ⊔ x') ⟨hx.mono fun _ h => h.1, hx'.mono fun _ h => h.1⟩ hw
  have hinf := L.top v (x ⊓ x') ⟨hx.mono fun _ h => h.1, hx'.mono fun _ h => h.1⟩ hw
  have hsub := L.w853319 v x x'
  have h1 := L.slope_lower v x hx (by omega)
  have h2 := L.slope_lower v x' hx' (by omega)
  simp only [w689164.w325544, w689164.w148012] at hsup hinf
  linarith

end SplitLatticeData

namespace Test
variable {T : w673368} {s : Scale} {k w w_single D : ℕ} {J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}
variable {ε_up ε_low ε_add ε_fac ε_liou δ_red : ℝ}
variable (a : Test T w)
variable (L : SplitLatticeData T s.base k dp w_single ε_up ε_low ε_add ε_fac ε_liou)

private theorem free_split {U V : L.𝔏} (h : U ≤ V) :
    L.w899098 a.r a.f U V ≤ 0 := by
  simpa [w919496.rel, inf_eq_left.mpr h] using L.w101339 a.r a.mem a.f a.fmem U V

theorem translated_split (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (hadd : 0 ≤ ε_add) (hw82 : 82 ≤ w_single) :
    L.w899098 a.r a.f (value s L.val true a.flag) (value s L.val false a.shifted) ≤
      115 * (ε_up + ε_low + ε_add) + ε_fac := by
  let M : w689164 (Atom T) := G.w816080.M T.dep s.base
  let O : w689164 (Atom T) := Scale.v129527 T.dep s
  let Y : w689164 (Atom T) :=
    .atom (G.w816080.w305471 T.dep s.base (a.r.z, true) {a.f.ϖ} a.r.θ)
  let Z : w689164 (Atom T) :=
    .atom (G.w816080.w305471 T.dep s.base 0 {a.f.ϖ} (a.f.g + a.r.θ))
  have ok : ((M ⊓ Y) ⊔ O).v783589 (Regular T k (some a.r.z)) := a.flag_ok h hd
  have oz : ((M ⊓ Z) ⊔ O).v783589 (Regular T k none) := a.shift_ok h hd
  have eq1 : w756867 (M ⊓ Y) + w756867 O = 82 := by
    change w756867 (expand T s true a.flag) = 82
    rw [count a.card, show w756867 a.flag = 1 from rfl, mul_one]
  have eq2 : w756867 M + w756867 Z = 33 := by
    rw [blocks a.card, show w756867 Z = 1 from rfl]
  have c₁ := L.io_upper hadd (some a.r.z) (M ⊓ Y) O ok.1 ok.2 (by omega)
  have c₂ := L.io_upper hadd none M Z oz.1.1 oz.1.2 (by omega)
  have c₁' : L.io ((M ⊓ Y).eval L.val) (O.eval L.val) ≤ 82 * (ε_up + ε_low + ε_add) := by
    have ec : ((w756867 (M ⊓ Y) : ℝ) + w756867 O) = 82 := by exact_mod_cast eq1
    rwa [ec] at c₁
  have c₂' : L.io (M.eval L.val) (Z.eval L.val) ≤ 33 * (ε_up + ε_low + ε_add) := by
    have ec : ((w756867 M : ℝ) + w756867 Z) = 33 := by exact_mod_cast eq2
    rwa [ec] at c₂
  have direct : L.w899098 a.r a.f (Y.eval L.val) (Z.eval L.val) ≤ ε_fac :=
    L.con _ a.mem _ a.fmem
  let R := M.eval L.val ⊓ Y.eval L.val
  let S := M.eval L.val ⊓ Z.eval L.val
  let P := S ⊔ O.eval L.val
  have join := L.w315026 _ a.mem _ a.fmem (M ⊓ Y) O P
  have meet := L.w144267 _ a.mem _ a.fmem M Z R
  have tri := L.w699220 _ a.mem _ a.fmem R S P
  have via := L.w699220 _ a.mem _ a.fmem R (Y.eval L.val) (Z.eval L.val)
  have f₁ := a.free_split L (show O.eval L.val ≤ P from le_sup_right)
  have f₂ := a.free_split L (show S ≤ P from le_sup_left)
  have f₃ := a.free_split L (show R ≤ M.eval L.val from inf_le_left)
  have f₄ := a.free_split L (show R ≤ Y.eval L.val from inf_le_right)
  change L.w899098 a.r a.f (R ⊔ O.eval L.val) P ≤ _
  simp only [w689164.w148012] at c₁' join
  dsimp only [R, S] at *
  linarith only [join, meet, tri, via, f₁, f₂, f₃, f₄, c₁', c₂', direct]

theorem charged_split (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (hadd : 0 ≤ ε_add) (hws : 82 * (w756867 a.f.P + 3) ≤ w_single) (X : L.𝔏) :
    L.w899098 a.r a.f X (value s L.val false a.target) ≤
      dp a.r.z a.f.ϖ * (a.f.g * s.base.N) *
        (w919496.rel X (value s L.val false a.f.P) +
         w919496.rel X (value s L.val true a.flag)) +
      ((82 * (w756867 a.f.P + 1) + 115 : ℕ) : ℝ) * (ε_up + ε_low + ε_add) + ε_fac := by
  let P := value s L.val false a.f.P
  let O := value s L.val false a.shifted
  let K := value s L.val false a.target
  let Y := value s L.val true a.flag
  let c := dp a.r.z a.f.ϖ * (a.f.g * s.base.N)
  have eqPO : w756867 (expand T s false a.f.P) + w756867 (expand T s false a.shifted) =
      82 * (w756867 a.f.P + 1) := by
    rw [count a.card, count a.card, show w756867 a.shifted = 1 from rfl]
    ring
  have bound0 := L.io_upper hadd none (expand T s false a.f.P) (expand T s false a.shifted)
    (a.body_ok h hd) (a.shift_ok h hd) (by omega)
  have bound : L.io P O ≤ ((82 * (w756867 a.f.P + 1) : ℕ) : ℝ) * (ε_up + ε_low + ε_add) := by
    have ec : ((w756867 (expand T s false a.f.P) : ℝ) +
        w756867 (expand T s false a.shifted)) = ((82 * (w756867 a.f.P + 1) : ℕ) : ℝ) := by
      exact_mod_cast eqPO
    rw [ec] at bound0
    exact bound0
  have trans := a.translated_split L h hd hadd (by omega)
  have sub := L.w699220 _ a.mem _ a.fmem X (P ⊓ O) K
  have free := L.w101339 _ a.mem _ a.fmem (P ⊓ O) K
  have inc : P ⊓ O ≤ K := a.body_le L.val s
  rw [show w919496.rel (P ⊓ O) K = 0 by simp [w919496.rel, inf_eq_left.mpr inc], mul_zero] at free
  have meet := L.w144267 _ a.mem _ a.fmem (expand T s false a.f.P) (expand T s false a.shifted) X
  change L.w899098 a.r a.f X (P ⊓ O) ≤ L.w899098 a.r a.f X P + L.w899098 a.r a.f X O + L.io P O
    at meet
  have tri := L.w699220 _ a.mem _ a.fmem X Y O
  have below := L.w101339 _ a.mem _ a.fmem X P
  have above := L.w101339 _ a.mem _ a.fmem X Y
  change L.w899098 a.r a.f X K ≤ c * (w919496.rel X P + w919496.rel X Y) +
    ((82 * (w756867 a.f.P + 1) + 115 : ℕ) : ℝ) * (ε_up + ε_low + ε_add) + ε_fac
  dsimp only [c]
  rw [mul_add]
  push_cast at bound ⊢
  linarith only [sub, free, meet, tri, below, above, bound, trans]

theorem relative_split (h : Bounded T s.base k) (hd : s.δ ≤ 1) (ho : OriginBound T a₀)
    (hup : 0 ≤ ε_up) (hadd : 0 ≤ ε_add) (hws : 82 * (w756867 a.f.P + 3) ≤ w_single) :
    (dp a.r.z a.f.ϖ * a.f.g - a.r.γ) *
      w919496.rel (value s L.val true (a.src a₀)) (value s L.val false a.target) ≤
    dp a.r.z a.f.ϖ * a.f.g *
      (w919496.rel (value s L.val true (a.src a₀)) (value s L.val false a.f.P) +
       w919496.rel (value s L.val true (a.src a₀)) (value s L.val true a.flag)) +
      (((82 * (2 * w756867 a.f.P + 4) + 115 : ℕ) : ℝ) * (ε_up + ε_low + ε_add) +
        ε_fac + ε_liou) / s.base.N := by
  have hx := a.src_ok h hd ho
  have hy := a.target_ok h hd
  have eqST : w756867 (expand T s true (a.src a₀)) + w756867 (expand T s false a.target) =
      82 * (w756867 a.f.P + 3) := by
    rw [count a.card, count a.card, a.target_count h.wf, show w756867 (a.src a₀) = 1 from rfl]
    ring
  have sum_le : w756867 (expand T s true (a.src a₀)) + w756867 (expand T s false a.target) ≤
      w_single := eqST.trans_le hws
  have liouville := L.w060706 _ a.mem (expand T s true (a.src a₀)) (expand T s false a.target)
    (hx.mono fun _ v => v.1) (hy.mono fun _ v => v.1)
    (hx.mono fun _ v => v.2) (hy.mono fun _ v => v.2) sum_le
    (fun β => (le_box L.val s true (a.src a₀)).trans
      (w403962.w300987.w005712 T s.base L.val β)) (a.cap L.val s a₀)
  simp only [a.factor, List.map_singleton, List.sum_singleton] at liouville
  have sx := L.slope_lower (some a.r.z) (expand T s true (a.src a₀)) hx (by omega)
  have sy := L.slope_lower none (expand T s false a.target) hy (by omega)
  have eqST_r : ((w756867 (expand T s true (a.src a₀)) : ℝ) +
      w756867 (expand T s false a.target)) = 82 * ((w756867 a.f.P : ℝ) + 3) := by
    exact_mod_cast eqST
  have hslopes : -L.Ψ (some a.r.z) (value s L.val true (a.src a₀)) -
      L.Ψ none (value s L.val false a.target) ≤
      82 * ((w756867 a.f.P : ℝ) + 3) * (ε_up + ε_low + ε_add) := by
    have eq1 := congrArg (· * ε_low) eqST_r
    have eq2 := congrArg (· * (ε_up + ε_add)) eqST_r
    have hnn : 0 ≤ ε_up + ε_add := by
      have : 0 ≤ (w756867 (expand T s true (a.src a₀)) : ℝ) := Nat.cast_nonneg _
      linarith
    change -L.Ψ _ ((expand T s true (a.src a₀)).eval L.val) -
      L.Ψ _ ((expand T s false a.target).eval L.val) ≤ _
    linarith
  have ch := a.charged_split L h hd hadd hws (value s L.val true (a.src a₀))
  change (dp a.r.z a.f.ϖ * (a.f.g * s.base.N) - a.r.γ * s.base.N) *
      w919496.rel (value s L.val true (a.src a₀)) (value s L.val false a.target) ≤
    L.w899098 a.r a.f (value s L.val true (a.src a₀)) (value s L.val false a.target) -
      L.Ψ (some a.r.z) (value s L.val true (a.src a₀)) -
      L.Ψ none (value s L.val false a.target) + ε_liou at liouville
  rw [← sub_le_iff_le_add', le_div_iff₀ s.base.w161285]
  push_cast at ch ⊢
  linear_combination liouville + hslopes + ch

section Realize
variable {p q : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
variable {ζ : w075803.w745122 W T.n} {σ : ℝ}
variable {X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)}
variable {y y' : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}

theorem distance_split (low : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (fit : L.FitsMod (a.list s a₀) (@ζ) σ X (sites T p y') δ_red)
    (b : Bool) (x : Expr T)
    (hx : (expand T s true (a.src a₀) ⊓ expand T s b x) ∈ a.list s a₀) :
    |w919496.rel (value s L.val true (a.src a₀)) (value s L.val b x) -
      w919496.rel (Volume.realize s (@ζ) X σ y' (a.src a₀))
        (Volume.realize s (@ζ) X σ y' x)| ≤
      ((82 * (w756867 x + 2) : ℕ) : ℝ) * δ_red := by
  have hs : expand T s true (a.src a₀) ∈ a.list s a₀ := List.mem_cons_self
  have eq1 : w756867 (expand T s true (a.src a₀)) = 82 := by
    rw [count a.card, show w756867 (a.src a₀) = 1 from rfl, mul_one]
  have eq2 : w756867 (expand T s true (a.src a₀) ⊓ expand T s b x) = 82 * (w756867 x + 1) := by
    change w756867 (expand T s true (a.src a₀)) + w756867 (expand T s b x) = _
    rw [eq1, count a.card]
    ring
  have e₁ := fit _ hs
  have e₂ := fit _ hx
  rw [eq1] at e₁
  rw [eq2] at e₂
  rw [realized low true (a.src a₀), realized low b x]
  refine (w403962.w402382 (value s L.val true (a.src a₀)) (value s L.val b x) _ _
    ((82 : ℕ) * δ_red) (((82 * (w756867 x + 1) : ℕ) : ℝ) * δ_red) e₁ e₂).trans_eq ?_
  push_cast
  ring

private theorem perturb_split {c γ g_max u₁ u₂ u₃ v x y z x' y' z' : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ g_max) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ g_max)
    (hx : |x - x'| ≤ u₁) (hy : |y - y'| ≤ u₂) (hz : |z - z'| ≤ u₃)
    (h : (c - γ) * x ≤ c * (y + z) + v) :
    (c - γ) * x' ≤ c * (y' + z') + (v + g_max * (u₁ + u₂ + u₃)) := by
  have hg0 : 0 ≤ g_max := hc0.trans hc1
  have shift (p q b : ℝ) (hp : |p| ≤ g_max) (hq : |q| ≤ b) : p * q ≤ g_max * b := by
    have hq0 : 0 ≤ b := (abs_nonneg q).trans hq
    calc p * q ≤ |p * q| := le_abs_self _
      _ = |p| * |q| := abs_mul p q
      _ ≤ g_max * b := mul_le_mul hp hq (abs_nonneg _) hg0
  have h1 := shift (γ - c) (x - x') u₁ (abs_le.mpr ⟨by linarith, by linarith⟩) hx
  have h2 := shift c (y - y') u₂ (by rwa [abs_of_nonneg hc0]) hy
  have h3 := shift c (z - z') u₃ (by rwa [abs_of_nonneg hc0]) hz
  linarith only [h, h1, h2, h3]

theorem transferSplit {η g_max : ℝ} (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (ho : OriginBound T a₀) (hj : 0 < J)
    (hup : 0 ≤ ε_up) (hadd : 0 ≤ ε_add) (hws : 82 * (w756867 a.f.P + 3) ≤ w_single)
    (hfg : a.f.g ≤ g_max) (hrγ : a.r.γ ≤ g_max)
    (adm : w077423 T D J q y e)
    (lift : ∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v))
    (L : SplitLatticeData T s.base k (costs T y J) w_single ε_up ε_low ε_add ε_fac ε_liou)
    (fit : L.FitsMod (a.list s a₀) (@ζ) σ X (sites T p y') δ_red)
    (pay : (((82 * (2 * w756867 a.f.P + 4) + 115 : ℕ) : ℝ) * (ε_up + ε_low + ε_add) +
        ε_fac + ε_liou) / s.base.N +
      g_max * (((82 * (2 * w756867 a.f.P + 9) : ℕ) : ℝ) * δ_red) ≤ η) :
    w903476 T a₀ (fun x x' => w919496.rel (Volume.realize s (@ζ) X σ y' x)
      (Volume.realize s (@ζ) X σ y' x')) (costs T y J) 0 η := by
  have low := w403962.w300987.w732879 T D J q y e p y' h.wf adm lift
  have close := a.distance_split L low fit
  obtain ⟨_, _, _, gp, _, _, weights⟩ := w303583 T h.wf k h.k _ a.mem
  obtain ⟨pos, le⟩ := w403962.w300987.w308184 T D J q y e h.wf hj adm _ a.mem _ a.fmem
  have fp := (weights _ a.fmem).1
  have d_tgt := close false a.target (by simp [list])
  rw [a.target_count h.wf] at d_tgt
  have d_body := close false a.f.P (by simp [list])
  have d_flag := close true a.flag (by simp [list])
  rw [show w756867 a.flag = 1 from rfl] at d_flag
  have main := perturb_split (mul_nonneg pos fp) ((mul_le_of_le_one_left fp le).trans hfg)
    gp hrγ d_tgt d_body d_flag (a.relative_split L h hd ho hup hadd hws)
  have eq_sum : (((82 * (w756867 a.f.P + 2 + 2) : ℕ) : ℝ) * δ_red +
      ((82 * (w756867 a.f.P + 2) : ℕ) : ℝ) * δ_red +
      ((82 * (1 + 2) : ℕ) : ℝ) * δ_red) =
      ((82 * (2 * w756867 a.f.P + 9) : ℕ) : ℝ) * δ_red := by
    push_cast
    ring
  rw [eq_sum] at main
  intro r hr
  rw [a.single, List.mem_singleton] at hr
  subst r
  simp only [a.factor, List.map_singleton, List.sum_singleton, sub_zero]
  exact main.trans (add_le_add le_rfl pay)

end Realize
end Test
end ErdosWoods.Three.Charts
