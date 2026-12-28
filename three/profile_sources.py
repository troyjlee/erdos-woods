"""Specialize the Project 11 distance and height bounds for three terms.

The inputs are unchanged. The build script checks every source digest before
writing a separate tree, and Lean checks all proofs in the tree.

M44363 asks that each factor have logarithmic height at most J, which is
the hypothesis used in M72925. The local admissibility proofs supply it.
M32193 distinguishes the frequency bound from the standard deviation scale.
M13860 and M56624 carry that distinction through the entropy and moment estimates.
M11504, M62188 and M06879 track the Gaussian translation error through
the mesh and its transport. M14276, M20073 and M88351 support two ways
to obtain local error Q^(-22). The coupled case uses a Gaussian tail and
the bound 792·256 D ≤ Λ/Q^22 for Q ≤ 2^960. M44105, M54083 and M04019 check the translations,
with distance Λ/(512 Q^11) on large rows and Λ/(512 Q^33) on small rows. M97351 records
these bounds, n ≤ 2, the label count and a logarithmic factor. M92248,
M98938, M39455 and M24522 pass the label count through the construction.
M17789, M38777, M21430, M61457 and M79862 propagate the distance errors.
M60317 and M38777 bound the norm with a logarithmic factor and 2^96 saved.
M78515 counts at most 44 Q^11 steps and budgets 512 Q^11 / 9 for their distance cost.
M19756 reduces the error multiplier to Q^6 / 2^96 when Q ≥ 2^230.
M21430, M70656 and M79862 save 2^192 in the height losses.
M72146, M86149, M11911 and M40186 propagate the local comparison and its
square-root estimate. M70656, M98575 and M99090 use the small rows.
M42109, M90801 and M74046 use a grid with step J/Q^11.
M14276 and M93290 keep the logarithmic size bound c R log(2R) directly.
M96521, M38777 and M86149 apply that bound. M19756 separately uses 2 c R² ≤ D₀.
No target theorem is supplied as an input.
"""
from hashlib import sha256

# Original SHA-256, then replacements of inclusive one-based line ranges.
# A range ending one before its start inserts lines at the start.
CHANGES = {
    "M04019": ("f318c845ba09df7ac2c2c26eccd22100db842ef339a4b5990522b76a07f52b62", [
        (169, 170, r'''        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have a1 : K.w717789 60 + 1 + (S.lam : ℝ) * √((n : ℝ) / K.k) ≤ 2 * K.w717789 60 :=
          w444176.w560985 hN w262862 w942730
        have a2 : K.w717789 60 ≤ K.rowRadius 33 := hN.radius_high (by decide)
        linarith only [a1,a2]
'''),
    ]),
    "M06879": ("de46b53b521708f2b21bedf99cf55cbf938eee02c672f137b3302b30c976392b", [
        (87, 86, r'''  gap : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → GaussianGap (ζ' E a) (ζ E a)
'''),
        (99, 99, r'''  refine ⟨ζ', w870895, exact, fun E a hE => (w305471 E a hE).1,
    fun E a hE => le_of_sq_le_sq ((w305471 E a hE).2.trans ?_) (by positivity)⟩
'''),
    ]),
    "M11504": ("4bab63e2e94158420f766f89d8a017427367a44b7d2d54b50383637f6023cd49", [
        (11, 10, r'''import all P.M33960
import all P.M91256
import P.M58306
'''),
        (27, 26, r'''/-- The error is a Gaussian summand on the same space as the original variable. -/
def GaussianGap {L : Type} [w694147 L] (x y : w560912 L) : Prop :=
  ∃ z : w560912 L, v645707 z ∧ x = y ⊞₂ z

namespace w911996
variable {D : v873289 W} (S : w911996 D) [W.IsDense] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod (p ^ n)}

private theorem splitGram {f g k l : ℝ → ℝ≥0} (hf : w727035 p f) (hg : w727035 p g)
    (hk : w727035 p k) (hl : w727035 p l) (e : f = g + k) (hE : w369767 fun ω α => E α ω)
    (a : σ × Fin n → ℝ≥0) :
    w530770 (S.v248192 l n E a) (S.v248192 f n E a) =
      w530770 (S.v248192 l n E a) (S.v248192 g n E a) +
      w530770 (S.v248192 l n E a) (S.v248192 k n E a) := by
  rw [S.w538123 hl hf hE, S.w538123 hl hg hE, S.w538123 hl hk hE,
    e, w298957 hg.1 hk.1 hl.1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w075803.v376252]
  split_ifs <;> ring

theorem gaussianGap {f g : ℝ → ℝ≥0} (hf : w727035 p f) (hg : w727035 p g)
    (hle : g ≤ f) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    GaussianGap (S.v248192 f n E a) (S.v248192 g n E a) := by
  let k := f - g
  have eq : f = g + k := (add_tsub_cancel_of_le hle).symm
  have hk : w727035 p k := by
    refine ⟨⟨hf.1.1.sub hg.1.1, ?_⟩, fun x hx => ?_⟩
    · obtain ⟨b,hb⟩ := hf.1.2
      refine ⟨b, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact le_trans (show f x - g x ≤ f x from tsub_le_self) (hb (Set.mem_image_of_mem _ hx))
    · simp [k, Pi.sub_apply, hf.2 x hx]
  refine ⟨S.v248192 k n E a,S.w826521 hk hE a,?_⟩
  have A := S.splitGram hf hg hk hf eq hE a
  have B := S.splitGram hf hg hk hg eq hE a
  have C := S.splitGram hf hg hk hk eq hE a
  rw [w206583] at A
  rw [w044525, w206583] at B
  rw [w044525, w044525 (S.v248192 k n E a) (S.v248192 g n E a), w206583] at C
  apply eq_of_dist_eq_zero
  have key := w828581 (S.v248192 f n E a) (S.v248192 g n E a) (S.v248192 k n E a)
  apply sq_eq_zero_iff.mp
  rw [v758105,w909958]
  have nonneg := sq_nonneg (dist (S.v248192 f n E a) (S.v248192 g n E a ⊞₂ S.v248192 k n E a))
  rw [v758105,w909958] at nonneg
  linarith only [key, A, B, C, nonneg]
end w911996

open w478601 in
theorem mesh_le_identity (h : w695525.w733118 p η Λ) :
    (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) ≤ w868153 (⋃ l ∈ Λ, w247121 η l) := by
  intro μ
  by_cases ex : ∃ l ∈ Λ, μ ∈ w247121 η l
  · obtain ⟨l,hl,hm⟩ := ex
    rw [w585685 h.w821279 (fun l => (lo η l).toNNReal) hl hm]
    have e : μ ∈ ⋃ l ∈ Λ, w247121 η l := Set.mem_iUnion₂.mpr ⟨l,hl,hm⟩
    rw [w868153, Set.indicator_of_mem e]
    exact Real.toNNReal_mono hm.1.le
  · push Not at ex
    rw [w119406 (fun l => (lo η l).toNNReal) ex]
    exact zero_le

theorem GaussianGap.image (c : Core W) (x y : c.W'.M.F) (h : GaussianGap x y) :
    GaussianGap (c.v133105 x) (c.v133105 y) := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨c.v133105 z,?_,c.w046540 _ _⟩
  unfold v645707
  rwa [(c.w823708 z).1, (c.w870966 z z).2]

'''),
        (32, 31, r'''      GaussianGap (ζ E a) (w075803.w158275 𝒥 E a) ∧
'''),
        (83, 83, r'''  exact ⟨S.gaussianGap ok.pf steps (mesh_le_identity h) hE a,
    (S.w343521 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left w305471 (by positivity))⟩
'''),
        (93, 93, r'''  exact ⟨GaussianGap.image c _ _ (w305471 E a hE).1,
    (congrArg (· ^ 2) (c.w188693.dist_eq _ _)).trans_le (w305471 E a hE).2⟩
'''),
    ]),
    "M11911": ("c91a6c76dd78874cfef32d664675c6b1831b1b36bbef9e6adcd5681d5bd32271", [
        (30, 33, r'''    (h : K.w919035) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 9 / (K.Q : ℝ) ^ 22) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.w717789 5 * K.J := by
  have hs : √δ ≤ 3 / (K.Q : ℝ) ^ 11 := by
'''),
        (35, 35, r'''    rwa [div_pow, show (3:ℝ)^2 = 9 by norm_num, ← pow_mul]
'''),
        (37, 37, r'''  have hQ := (h.w108856 5).ne'
'''),
        (39, 42, r'''    _ ≤ 3 / (K.Q : ℝ) ^ 11 * ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / 3) :=
        mul_le_mul hs (hr.trans (div_le_div_of_nonneg_left
          (by have := h.w355061; have := h.w705503; positivity) (by norm_num)
          (by exact_mod_cast (show 3 ≤ logFactor K.Q by unfold logFactor;omega))))
          (mul_nonneg w463900 hr0) (by positivity)
    _ = K.w717789 5 * K.J := by
        rw [K.w057680, show (K.Q : ℝ) ^ 11 = (K.Q : ℝ) ^ 6 * (K.Q :     ℝ) ^ 5 by ring]
'''),
        (48, 49, r'''    {U : w539527 A n (w536022 dep)} (hT : a.w122264 T U (1 / (K.Q : ℝ) ^ 22) 3)
    (hT' : a.w122264 T' U (1 / (K.Q : ℝ) ^ 22) 3) : w919496.v560712 T T' ≤ 9 / (K.Q : ℝ) ^ 22 := by
'''),
        (54, 58, r'''  have w264636 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 22 :=
    one_div_le_one_div_of_le (h.w108856 22) (h.w360916 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 22 := by positivity
  rw [show (9:ℝ) / (K.Q:ℝ)^22 = 9 * (1 / (K.Q:ℝ)^22) by ring]
  linarith only [hpos,w264636,hT.w624164 h hs hT' hc]
'''),
        (74, 74, r'''  have w800729 : v288354.w836350 K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 10) (10 * K.π)
'''),
        (80, 80, r'''  have htop := a.topOld h _ _ (hy.smul h g⁻¹) (by positivity) w800729
'''),
        (91, 91, r'''  have e₂ : (K.Q : ℝ) ^ 6 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 10) = K.w717789 4 * K.J := by
'''),
        (93, 93, r'''    rw [K.w057680, show (K.Q : ℝ) ^ 10 = (K.Q : ℝ) ^ 6 * (K.Q : ℝ) ^ 4 by ring]
'''),
        (127, 128, r'''  have hsum : K.w717789 4 + K.w717789 5 + K.w717789 10 ≤ K.w717789 2 := by
    linarith [h.w216088 (i := 4) (j := 5) (by norm_num),
'''),
        (132, 132, r'''  have h7 := mul_pos (h.w978070 5) w513829
'''),
    ]),
    "M13860": ("b64c570e606c0095f5723acd1f3f38b6d9cb9088b01bfff5d3cc58c854a61c84", [
        (105, 105, r'''    rw [w361980.w565653,hS.same]
'''),
    ]),
    "M14276": ("4f2624ea2c113ecdd789a4d38fd5b677b8411a71642199508e64a8834f3de886", [
        (46, 46, r'''def tight (i : ℕ) : ℝ := K.w717789 i / 6277101735386680763835789423207666416102355444464034512896

def normRate : ℝ := (K.Q : ℝ)^6 / 79228162514264337593543950336

def rowRadius (i : ℕ) : ℝ := K.w717789 i / 512

def w861225 : ℝ := K.J / (K.Q : ℝ) ^ 11
'''),
        (67, 66, r'''  largeQ : 1099511627776 ≤ K.Q
  savingQ : 2^230 ≤ K.Q
  short : n ≤ 2
'''),
        (73, 73, r'''  w598881 : 0 ≤ K.level.w199728 ∧
    (K.level.w199728 * 704 ≤ K.w717789 33 ∨
      K.level.w199728 * 792 * 256 ≤ K.w717789 22 ∧ K.Q ≤ 2^960 ∧
      ∀ P ∈ K.level.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
        (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
        w369767 (fun ω α => E α ω) →
        w560388.GaussianGap (K.level.w530544 P E a) (K.level.w515110 P E a))
'''),
        (75, 75, r'''  w194281 : 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60 ∨
    (K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037) ≤ K.J / (K.Q : ℝ)^60 ∧
      2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ K.D₀)
'''),
        (87, 87, r'''    ∀ i : ℕ, i ≤ K.Q ^ 11 + 1 → K.w070873 + i * K.w861225 ∈ K.level.sizes
'''),
        (99, 99, r'''    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (r : ℕ := 33) : Prop where
'''),
        (106, 106, r'''  rep : K.w876224 Z a y (K.rowRadius r) 100 1
'''),
        (112, 112, r'''    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.w325583 Z z α γ a y 11 → ∃ h : ℕ → A.M.F,
'''),
        (114, 114, r'''      K.w876224 (w626543 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.rowRadius 11)) 98 2)
'''),
        (124, 124, r'''        (K.k * (2 * K.rowRadius 33)) 98 2) ∧
'''),
        (141, 142, r'''  insert (t ^ 2) ((Finset.range (Q ^ 11 + 2)).image
    fun i : ℕ => w227886 J t Q + i * (J / (Q : ℝ) ^ 11))
'''),
        (165, 164, r'''  largeQ : 1099511627776 ≤ Q
  savingQ : 2^230 ≤ Q
  short : n ≤ 2
'''),
    ]),
    "M17789": ("03370a2bf4ff46f5ce1f1ce3cdcc10dc659cc45ef456e36f09d4570b12d84cb5", [
        (21, 21, r'''  have h2 := hK.w402796 hK.w705503.le (show 11 < 60 by norm_num)
'''),
        (29, 28, r'''  have soften {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370}
      {a : σ × Fin n → ℝ≥0} {y : A.M.F} (h : K.w876224 Z a y (K.w717789 60) 100 1) :
      K.w876224 Z a y (K.rowRadius 11) 100 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, mono, -⟩ := w982958.w485728
    exact ⟨h.1, mono _ _ _ _ _ _ _ _ _ _ h.2 (hN.radius_high (by decide)) le_rfl le_rfl⟩
'''),
        (73, 77, r'''    w370594 := soften hy₀
    w595336 := (soften hy₀).v290810 hN Sum.inl_injective (fun _ _ => rfl) hw
    w377796 := ⟨w181829, soften hyp⟩
    w000284 := fun ω => soften (hΘ ω).2.1
    w801304 := fun ω => (soften (hΘ ω).2.1).v290810 hN (w779453 hs)
'''),
        (83, 85, r'''      (w717301 K dep τ) R.yp 11 := by
  have hi1 : i + 1 ≤ K.Q ^ 11 + 1 := hi.trans (w614258 hs _).2.1
  have w802658 : i ≤ K.Q ^ 11 + 1 := i.le_succ.trans hi1
'''),
        (119, 119, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * (9 * K.rowRadius 11)))
'''),
        (159, 159, r'''  have w065034 : K.w861225 ≤ K.J := div_le_self hN.w705503.le (hN.w429866 11)
'''),
        (170, 170, r'''  have hi1 : i < K.Q ^ 11 + 1 := Nat.lt_of_succ_le (hi.trans (w614258 hs _).2.1)
'''),
    ]),
    "M19756": ("772890a855cb61b1cb1eccffc0291aed25c6c70d79bf673b941b701a5988400c", [
        (48, 51, r'''  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 10 * K.Q := by
    have b : ∀ j : ℕ, 5 ≤ j → 4 * (j+1) ≤ 2 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    have hQ2 := h.w118401
    by_cases h5 : 5 ≤ Nat.log 2 K.Q
    · have := (b _ h5).trans (Nat.pow_log_le_self 2 (by omega : K.Q ≠ 0))
      omega
    · omega
  have hslog : 8 * (2 * (19 * (Nat.log 2 K.Q + 1))) * 79228162514264337593543950336 = logFactor K.Q := by
    unfold logFactor
    ring
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃ hslog
'''),
        (54, 54, r'''  have w792315 : ((2 * k : ℕ) : ℝ) ≤ 10 * K.Q := by exact_mod_cast hk₃
'''),
        (67, 69, r'''    calc _ ≤ K.D₀ := h.rankHeight
'''),
        (83, 83, r'''    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.w068945 ≤ 2 * (10 * K.Q) * K.μ := by
'''),
        (88, 88, r'''  have ha : 0 ≤ (K.Q : ℝ) ^ 6 * K.w014017 * K.J := by
'''),
        (90, 91, r'''  have ha' : 0 ≤ K.w717789 22 * K.J := mul_nonneg (h.w978070 22).le h.w705503.le
  have hp := logFactor_pos K.Q
  have hpos := div_nonneg ha hp.le
  have main := w797374 K.level R.I _ _ _ _ (hg.v739766 h hs) hpos ha'
'''),
        (102, 103, r'''      32 * K.w717789 11 * K.J * w225675 y.w219048 :=
    calc _ ≤ Real.log (q : ℕ) * (w225675 y.w219048 * (m * (2 * 16 * K.w014017))) := by
'''),
        (105, 106, r'''      _ = (m * Real.log (q : ℕ)) * (2 * 16 * K.w014017) * w225675 y.w219048 := by ring
      _ ≤ K.w861225 * (2 * 16 * K.w014017) * w225675 y.w219048 := by
'''),
        (110, 110, r'''      _ = 32 * K.w717789 11 * K.J * w225675 y.w219048 := by
'''),
        (113, 114, r'''          linear_combination (32 * w225675 y.w219048) * h₁
'''),
        (124, 124, r'''          div_le_div_of_nonneg_left (by have := h.w355061; have := h.w705503; positivity) (h.w108856 19) w107816
'''),
        (129, 130, r'''  have c₁ : ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q / 2 ^ k + 2 * (K.w717789 22 * K.J) +
      32 * K.w717789 11 * K.J) * w225675 y.w219048 ≤ K.tight 10 * K.J * w225675 y.w219048 := by
    have ht : (K.Q : ℝ) ^ 6 * K.w014017 * K.J ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.w360916 (by decide)) h.w355061.le) h.w705503.le
    have htt := (div_le_self ha ((by norm_num : (1:ℝ) ≤ 2).trans (logFactor_two K.Q))).trans ht
    have c₀ := (div_le_div_of_nonneg_right htt (by positivity : (0:ℝ) ≤ 2^k)).trans c₀
'''),
        (132, 132, r'''    linarith [hE (i := 11) (j := 22) (by norm_num), mul_le_mul_of_nonneg_right (h.tight_room (by decide : 10 < 11)) w513829.le,
'''),
        (134, 153, r'''  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q +
      2 * (K.w717789 22 * K.J)) ≤ K.normRate * K.w014017 * K.J := by
    have small : 8 * ((2 * k : ℕ) : ℝ) * 79228162514264337593543950336 = logFactor K.Q := by exact_mod_cast hslog
    have dlo := h.w057182 (i := 0) (j := 22) (by decide)
    rw [K.w346492] at dlo
    have d := mul_le_mul_of_nonneg_right dlo h.w705503.le
    have e := (logFactor_le h).trans (le_self_pow₀ h.w521076 (by decide : 6 ≠ 0))
    have ee : 2 * (K.w717789 22 * K.J) ≤ (K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q := by
      rw [le_div_iff₀ hp,mul_assoc ((K.Q : ℝ)^6),mul_comm ((K.Q : ℝ)^6)]
      exact mul_le_mul (by linarith only [d,ha']) e hp.le (mul_pos h.w355061 h.w705503).le
    calc _ ≤ (4 * ((2 * k : ℕ) : ℝ)) * (2 * ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ee]) (by positivity)
         _ = (8 * ((2 * k : ℕ) : ℝ)) * ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q) := by ring
         _ = K.normRate * K.w014017 * K.J := by
            unfold w444176.normRate
            have zz : 8 * ((2 * k : ℕ) : ℝ) = (logFactor K.Q:ℝ) / 79228162514264337593543950336 := (eq_div_iff (by norm_num)).mpr small
            rw [zz]
            field_simp
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q +
      2 * (K.w717789 22 * K.J)) * K.level.w675907 ≤ K.w717789 54 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q +
          2 * (K.w717789 22 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
'''),
        (155, 157, r'''      _ ≤ (K.Q : ℝ) ^ 6 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hB.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h.rate_le h.w355061.le) w513829.le)) (by positivity)
      _ = K.w717789 54 * K.J := by
'''),
        (161, 161, r'''  have c₃ : K.w717789 54 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.w717789 40 * K.J := by
'''),
        (166, 166, r'''    linarith [hE (i := 41) (j := 54) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
'''),
    ]),
    "M20073": ("e522f5a1ddb9b7d02dcf34b8e864838744b215b9a82b16792f21885347ccc1f9", [
        (116, 115, r'''      largeQ := h.largeQ
      savingQ := h.savingQ
      short := h.short
'''),
        (124, 124, r'''      w194281 := Or.inl ?_
'''),
        (136, 136, r''''''),
        (138, 138, r'''    refine ⟨e0, Or.inl ?_⟩
    change S.w199728 * 704 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 33
'''),
        (142, 144, r'''    have w895711 : 64 * (Q : ℝ) ^ 41 ≤ t ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht _)
      rw [← pow_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith : (64:ℝ) ≤ Q) (by positivity)).trans
        (by rw [← pow_succ']; exact pow_le_pow_right₀ w094685 (by decide))
    have hq100 : (100:ℝ) ≤ Q := by exact_mod_cast h.w118401
    have e0' : 0 ≤ S.w199728 := e0
    refine le_trans (b := S.w199728 * (Q : ℝ) * 32) (by
      linarith only [e0',mul_le_mul_of_nonneg_left hq100 e0']) ?_
    refine le_trans (b := (S.lam : ℝ) / (Q : ℝ) ^ 39) ?_
      (div_le_div_of_nonneg_left S.lam.2 (by positivity) (pow_le_pow_right₀ w094685 (by decide)))
    calc S.w199728 * (Q : ℝ) * 32 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) * 32 := by
'''),
        (146, 148, r'''      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 39 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * Q * 32 * (Q : ℝ) ^ 39 = S.lam * (64 * (Q : ℝ) ^ 41) := by
'''),
        (274, 275, r'''    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 11 + 1 →
      w227886 J t Q + i * (J / (Q : ℝ) ^ 11) ∈ S.sizes
'''),
    ]),
    "M21430": ("d911ad200420b1cbd8446e9dd74c5541e938e1e5fcec08bf92eaefd0842f7318", [
        (18, 19, r'''    ℓ * (N * K.w717789 33 * X₀ + K.rowRadius 11 * (w974918 + 2 * (N * K.w717789 33)) + 1) ≤
      N * ((K.tight 9 - 2 * K.w717789 10) * K.w014017 * K.J) := by
'''),
        (25, 30, r'''  have w406841 : (K.Q : ℝ) ^ 8 * K.w717789 33 = K.w717789 25 := h.w257874 rfl
  have w776187 : (K.Q : ℝ) ^ 4 * K.rowRadius 22 ≤ K.w717789 18 :=
    (mul_le_mul_of_nonneg_left (h.radius_le 22) (h.w108856 4).le).trans_eq (h.w257874 rfl)
  have eL : K.w861225 * K.rowRadius 11 = K.rowRadius 22 * K.J := K.rowCost 11
  have w502008 := (h.w978070 33).le
  have w264636 := (h.radius_pos 11).le
  have b₁ : ℓ * (N * K.w717789 33 * X₀) ≤ K.w717789 25 * P / 2 := by
'''),
        (33, 34, r'''    calc ℓ * (N * K.w717789 33 * X₀) = N * K.w717789 33 * (ℓ * X₀) := by ring
      _ ≤ N * K.w717789 33 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2) :=
'''),
        (36, 40, r'''      _ = K.w717789 25 * P / 2 := by rw [← w406841]; ring
  have b₂ : ℓ * (K.rowRadius 11 * (w974918 + 2 * (N * K.w717789 33))) ≤ K.w717789 18 * P := by
    have w356648 : K.w717789 33 ≤ K.w014017 := K.w346492 ▸ h.w216088 (by norm_num)
    have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 4 := by
      have := h.w473987 (i := 1) (j := 4) (by norm_num)
'''),
        (42, 43, r'''    calc ℓ * (K.rowRadius 11 * (w974918 + 2 * (N * K.w717789 33)))
        ≤ K.w861225 * (K.rowRadius 11 * (N * (K.Q * K.w014017) + 2 * (N * K.w014017))) :=
'''),
        (47, 47, r'''      _ = K.rowRadius 22 * ((K.Q : ℝ) + 2) * P := by
'''),
        (49, 54, r'''      _ ≤ K.rowRadius 22 * (K.Q : ℝ) ^ 4 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 (h.radius_pos 22).le) hP0
      _ ≤ K.w717789 18 * P := by rw [mul_comm (K.rowRadius 22)];exact mul_le_mul_of_nonneg_right w776187 hP0
  have b₃ : ℓ ≤ K.w717789 18 * P := by
    have w065034 : K.w861225 ≤ K.J := div_le_self w513829.le (h.w429866 11)
    have h1 : 1 ≤ K.w717789 18 * N * K.w014017 :=
'''),
        (58, 64, r'''      _ ≤ K.w717789 18 * N * K.w014017 * K.J := le_mul_of_one_le_left w513829.le h1
      _ = K.w717789 18 * P := by ring
  have hm : 2 * K.w717789 10 + 3 * K.w717789 18 ≤ K.tight 9 := by
    have c₁ := h.tight_room (i := 9) (j := 10) (by norm_num)
    have c₂ := h.w057182 (i := 17) (j := 18) (by norm_num)
    have c₃ := h.tight_lower (i := 9) (j := 17) (by norm_num)
    linarith [h.w978070 10, h.w978070 18]
'''),
        (66, 66, r'''  have w325837 := mul_nonneg (h.w978070 18).le hP0
  have hb := mul_le_mul_of_nonneg_right (h.w216088 (by decide : 18 ≤ 25)) hP0
'''),
        (104, 104, r'''  have hya : K.w876224 R.Z a y (N * K.w717789 33) 10 (K.Q ^ 10) :=
'''),
        (152, 152, r'''  have w040182 : dist (w327204 • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.rowRadius 11) :=
'''),
        (166, 166, r'''    have w341140 : K.w861225 * (16 * K.w014017) = 16 * K.w717789 11 * K.J := by
'''),
        (168, 172, r'''      rw [zero_add, K.w346492] at h1
      linear_combination 16 * h1
    have w776187 := K.rowCost 11
    have w153027 : K.rowRadius 22 ≤ K.w717789 11 := (h.radius_le 22).trans (h.w216088 (by decide))
'''),
        (174, 176, r'''    have hB : 0 ≤ 4 * (16 * K.w014017) + 3 * K.rowRadius 11 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h.w355061.le))
        (mul_nonneg (by norm_num) (h.radius_pos 11).le)
'''),
        (178, 179, r'''        ≤ Real.log (q : ℕ) * (2 * (m * (2 * 16 * K.w014017)) +
            m * (3 * K.rowRadius 11)) :=
'''),
        (181, 181, r'''      _ = (m * Real.log (q : ℕ)) * (4 * (16 * K.w014017) + 3 * K.rowRadius 11) := by
'''),
        (183, 183, r'''      _ ≤ K.w861225 * (4 * (16 * K.w014017) + 3 * K.rowRadius 11) :=
'''),
        (185, 185, r'''      _ = (64 * K.w717789 11 + 3 * K.rowRadius 22) * K.J := by
'''),
    ]),
    "M24522": ("4781903ec39eabdeda86ceca7266ea3a410f9f92a9d3d0ae7bec08f1aa4440e0", [
        (328, 328, r'''    (pre : w403962.w816080.w062365 S b C J t (100 * m ^ 3)) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22) (hH : w541061.v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k)
'''),
        (331, 331, r'''  w807575 hH hl w632629 (w363199 pre narrow hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)
'''),
    ]),
    "M32193": ("4dd5e4e46412549ee21ac1e651b192bd524e402ba5b982fd5c3fb7f40d5d3100", [
        (22, 21, r'''  /-- Upper bound on a frequency. Can exceed the scale of the variance. -/
  rawLam : ℝ≥0 := lam
'''),
        (29, 29, r'''  w026591 : ∀ P ∈ w473136, w216828 (w515110 P) κ κ₁ rawLam
'''),
        (68, 68, r'''def w565653 (p : ℝ) : ℝ := 4 * S.rawLam * √(Real.binEntropy p + p * (n * S.w768481))
'''),
        (83, 82, r'''  same : S.rawLam = S.lam := by rfl
'''),
    ]),
    "M38777": ("f7cdf08adfa509be1ec72f26a31aaa5ba96d4519cfa1cfacdaa5b592466ec86c", [
        (26, 32, r''''''),
        (52, 52, r'''      m * (7 / 10 * 16 * K.w014017 + (K.rowRadius 11 + K.rowRadius 11 + 1)) := by
'''),
        (56, 58, r'''  have hp : (K.Q : ℝ) ^ 12 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.w889977 K.π (a := 12) (i := 8) (j := 20) rfl]
    have := h.w473987 (i := 0) (j := 8) (by norm_num)
'''),
        (61, 62, r'''  have e1 : (512 * (K.Q : ℝ) ^ 11 / 9) * (m * (9 * K.rowRadius 11)) = m * K.w717789 0 := by
    rw [← h.w257874 (a := 11) (i := 0) (j := 11) rfl, w444176.rowRadius]
    ring
'''),
        (64, 69, r'''  have w264636 := (h.radius_le 11).trans (h.w216088 (i := 0) (by decide))
  rw [K.w346492] at w264636
  have hunit : K.w717789 0 +
      2 * (7 / 10 * 16 * K.w014017 + (K.rowRadius 11 + K.rowRadius 11 + 1)) ≤
      2 * 16 * K.w014017 := by
    rw [K.w346492]
'''),
        (72, 72, r'''    (mul_nonneg hm (mul_nonneg (by norm_num) (h.radius_pos 11).le)) hg.step).w340776 (R.v922057 q m)).mono hp ?_
'''),
        (79, 79, r'''    dist (g • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.rowRadius 11) := by
'''),
        (87, 88, r'''  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.rowRadius 11 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.radius_one (i := 11) (by decide)]
'''),
        (102, 106, r'''  have hp := logFactor_pos K.Q
  have w153027 : K.rowRadius 22 * K.J ≤
      (K.Q : ℝ) ^ 6 * K.w014017 * K.J * (1/4) / logFactor K.Q := by
    rw [le_div_iff₀ hp]
    have h1 := (h.radius_le 22).trans (h.w216088 (i := 0) (by decide))
    rw [K.w346492] at h1
    have h2 : 4 * (logFactor K.Q : ℝ) ≤ (K.Q : ℝ)^6 :=
      le_trans (by nlinarith only [logFactor_small h,logFactor_two K.Q]) (le_self_pow₀ h.w521076 (by decide : 6 ≠ 0))
    calc _ ≤ K.w014017 * K.J * ((K.Q : ℝ)^6 / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 h.w705503.le)
              (by linarith only [h2]) hp.le (mul_pos h.w355061 h.w705503).le
         _ = _ := by ring
'''),
        (110, 110, r'''    _ ≤ K.w861225 * (w982958.w530450 K.level (w507064 K dep τ) 0 + K.rowRadius 11) :=
'''),
        (115, 115, r'''    _ = K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 + K.rowRadius 22 *
'''),
        (117, 119, r'''        rw [mul_add, K.rowCost]
    _ ≤ (K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q := by
        refine (add_le_add (short_norm h hs) w153027).trans_eq ?_
        ring
'''),
        (123, 123, r'''      ((K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q) (K.w717789 22 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
'''),
        (129, 130, r'''    linarith [h.rankEntropy]
'''),
        (147, 147, r'''      have := h.w473987 (i := 0) (j := 11) (by norm_num)
'''),
        (151, 151, r'''        ≤ K.w717789 22 * K.J * w225675 y.w219048 := by
'''),
        (154, 160, r'''          ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * (m * (3 * K.rowRadius 11))) := by gcongr
        _ = (m * Real.log ((q : ℕ) : ℝ)) * (3 * K.rowRadius 11) * w225675 y.w219048 := by ring
        _ ≤ K.w861225 * (3 * K.rowRadius 11) * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hg.hi.trans (sub_le_self _ h.w169921.1))
            (mul_nonneg (by norm_num) (h.radius_pos 11).le)) hn
        _ = (3 * K.rowRadius 22) * K.J * w225675 y.w219048 := by
          rw [mul_left_comm K.w861225, K.rowCost]; ring
        _ ≤ K.w717789 22 * K.J * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by unfold w444176.rowRadius;linarith only [h.w978070 22]) h.w705503.le) hn
    change -w620020.w680012 d q (R.v922057 q m) y - K.w717789 22 * K.J * w225675 y.w219048 ≤
'''),
        (167, 167, r'''      _ ≤ (K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q * w225675 y.w219048 :=
'''),
    ]),
    "M39455": ("0466be6edbbc9e84db26b8f73b65bd67bc84886568b0ed87857a5299b26d1bb4", [
        (39, 39, r'''theorem w753056 (K : w403962.w816080.w444176 d T.n) (hK : K.w141924) (hT : w541061.v724991 T s m) (hQ : K.Q = 100 * m ^ 3) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
'''),
        (43, 43, r'''  obtain ⟨w800729, hlen, -⟩ := w403962.w816080.w062109 (K := K) (w510588 hT) hQ narrow
'''),
        (57, 57, r'''  obtain ⟨L, hL⟩ := V.w291609 T s m Q' y e hK (w510588 hT) hQ hQ' narrow hy fun r hr =>
'''),
        (131, 131, r'''theorem w363199 {S : w403962.w361980 d T.n} {b C : ℕ} {J t : ℝ} (pre : w403962.w816080.w062365 S b C J t (100 * m ^ 3)) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
'''),
        (136, 136, r'''    hT rfl narrow tol hw hsum
'''),
    ]),
    "M40186": ("fe6797ef362af265633a7fe14112be7d1412efbe066f54850b79bd0dfccfccd1", [
        (128, 130, r'''  have w251242 : (K.k : ℝ) * (2 * K.rowRadius 33) ≤ K.k * (2 * K.rowRadius 33) := le_rfl
  have w634409 : (K.k : ℝ) * (2 * K.rowRadius 33) ≤ K.k * K.w717789 33 := by
'''),
        (132, 134, r'''    unfold w444176.rowRadius
    linarith only [hN.w978070 33]
'''),
        (178, 178, r'''      (K.k * (2 * K.rowRadius 33)) 90 2 :=
'''),
        (195, 195, r'''      (K.k * (2 * K.rowRadius 33)) 90 2 := by
'''),
        (226, 225, r'''    have hD := hD.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.tight_le 9) hN.w355061.le) hN.w705503.le))
'''),
        (238, 238, r'''  have w223115 := hN.w402796 zero_le_one (i := 4) (j := 22) (by norm_num)
'''),
    ]),
    "M42109": ("67e2213923e3ba875f1678d3a9a2342ff3b9b1789e6198d265cabf15f055e30e", [
        (101, 104, r'''  have hr' : (w183528 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by exact_mod_cast hr
  have hQ := h.w473987 (i := 0) (j := 11) (by norm_num)
  have w513829 : (K.Q : ℝ) ^ 11 * K.w861225 = K.J := h.w486559
  have hb : (K.Q : ℝ) ^ 11 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 49 :=
'''),
        (106, 106, r'''  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 49) ≤ K.w861225 :=
'''),
        (114, 114, r'''      (h.w108856 11).le w551961]
'''),
    ]),
    "M44105": ("67fd6c08cd4b778aedff0a3989d4a06f33cf2c9e7536469a5a2fc81f380cfb6a", [
        (123, 123, r'''  have w032394_small : K.w717789 60 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 60 := by
'''),
        (135, 134, r'''  have w032394 : K.rowRadius 11 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.rowRadius 11 := by
    linarith [hN.radius_high (show 11 ≤ 59 by decide)]
'''),
    ]),
    "M44363": ("58de7c06917bb34e5f211259c41301631eec93d1121749ea105d4d29ff079e20", [
        (20, 20, r'''          w439130.v023688 (y r.z f.ϖ) ≤ J) ∧
'''),
    ]),
    "M54083": ("de1a69cc617fd268f32f55ceb26801b2430e5f40f6e95857421f83182417674e", [
        (71, 71, r'''    (hc : K.w325583 Z z α γ a y 11) :
'''),
        (75, 75, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * (9 * K.rowRadius 11)) := by
'''),
        (79, 79, r'''  have w424931 := (w424931 q hqW w713750 m).trans (mul_le_mul_of_nonneg_left (hb.radius_high (show 11 ≤ 59 by decide)) m.cast_nonneg)
'''),
        (111, 111, r'''  have he1 : 1 ≤ K.rowRadius 11 := hb.radius_one (by decide)
'''),
        (120, 120, r'''  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.rowRadius 11 :=
'''),
        (123, 123, r'''      (K.k * K.rowRadius 11) 99 1 :=
'''),
        (128, 128, r'''  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.rowRadius 11 :=
'''),
        (138, 141, r'''  have w049095 : 0 ≤ (m : ℝ) * K.rowRadius 11 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.radius_pos 11).le
'''),
        (145, 146, r'''    _ ≤ m * (4 * K.rowRadius 11) + m * K.rowRadius 11 + m * (4 * K.rowRadius 11) := by gcongr
    _ ≤ m * (9 * K.rowRadius 11) := by linarith
'''),
    ]),
    "M56624": ("52ae7b8018392e57bf3464b7d05ab56c1c2db16a5d1e707757627bbba2421823", [
        (64, 64, r'''  refine w814542 (P : ℕ) (A.res P) n (S.w515110 P) S.κ S.κ₁ S.rawLam α γ a k _ e _ E N s.1 s.2
'''),
    ]),
    "M60317": ("7a7c152bb3ef2ae24a99b46de785aabc2306e00baf79d5427d4e6100d93c575b", [
        (90, 91, r'''    (K.Q : ℝ) ^ 11 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 11 := by
  have h1 := h.w473987 (i := 1) (j := 11) (by norm_num)
'''),
        (104, 105, r'''      7 / 10 * 16 * K.w014017 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
'''),
        (123, 123, r'''    have hn : (n : ℝ) ≤ 2 := by exact_mod_cast h.short
    have hκ : (n : ℝ) * K.level.κ ≤ 4 / 5 * K.w014017 ^ 2 :=
      calc _ ≤ 2 * (2 / 5 * K.w014017 ^ 2) :=
               mul_le_mul hn (h.w001460.2.1.trans h.w001460.2.2)
                 (by linarith [h.w001460.1,sq_nonneg K.w014017]) (by norm_num)
           _ = _ := by ring
    have hn' : (n : ℝ) ≤ 2 := by linarith
'''),
        (125, 127, r'''        ≤ (4 / 5 * K.w014017 ^ 2) * (22 * (2:ℝ) ^ 2) := by
          refine mul_le_mul hκ ?_ (by positivity) (by positivity)
'''),
        (129, 129, r'''      _ ≤ (7 / 10 * 16 * K.w014017) ^ 2 := by nlinarith [sq_nonneg K.w014017]
'''),
        (131, 133, r'''theorem short_norm (h : K.w919035) (hs : w554842 K dep τ) :
    K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 6 *
        K.w014017 * K.J * (3/4) / logFactor K.Q := by
'''),
        (135, 138, r'''  have hc' : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
  have hp := logFactor_pos K.Q
  have hM : (K.Q : ℝ) ^ 11 + K.Q + 1 ≤ 21 / 20 * (K.Q : ℝ) ^ 11 := by
    have t := h.w473987 (i:=1) (j:=11) (by decide)
    rw [pow_one] at t
    linarith only [t,h.w768790]
  have hn : (n:ℝ) ≤ 2 := by exact_mod_cast h.short
  have hnκ : (n:ℝ) * K.level.κ ≤ 4 / 5 * K.w014017^2 :=
    calc _ ≤ 2 * (2 / 5 * K.w014017^2) :=
          mul_le_mul hn (h.w001460.2.1.trans h.w001460.2.2) (by linarith [h.w001460.1,sq_nonneg K.w014017]) (by norm_num)
         _ = _ := by ring
  have w094685 : (K.Q : ℝ) ^ 11 + 1 ≤ 21 / 20 * (K.Q : ℝ) ^ 11 := by linarith [h.w768790]
  have hgd : w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 17 * K.w014017
      * (3/4) / logFactor K.Q := by
'''),
        (140, 140, r'''      (Sum.elim (fun _ => (K.Q : ℝ) ^ 11 + K.Q + 1) fun _ => 0) ?_
'''),
        (143, 143, r'''      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 11 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
'''),
        (154, 155, r'''          (Sum.elim (fun _ => (K.Q : ℝ) ^ 11 + K.Q + 1) (fun _ : w536022 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 11 + 1) * ((K.Q : ℝ) ^ 11 + K.Q + 1) ^ 2 := by
'''),
        (158, 163, r'''      have w405886 : 0 ≤ (K.Q : ℝ) ^ 34 * K.w014017 ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 11 + 1) *
            ((K.Q : ℝ) ^ 11 + K.Q + 1) ^ 2)
          ≤ (4 / 5 * K.w014017 ^ 2) *
              (22 * (21 / 20 * (K.Q : ℝ) ^ 11) * (21 / 20 * (K.Q : ℝ) ^ 11) ^ 2) := by
            refine mul_le_mul hnκ ?_ (by positivity) (by positivity)
'''),
        (165, 166, r'''        _ ≤ ((K.Q : ℝ) ^ 17 * K.w014017 * (3/4) / logFactor K.Q) ^ 2 := by
            rw [div_pow, le_div_iff₀ (by positivity)]
            have hu := mul_le_mul_of_nonneg_right (logFactor_small h)
              (by positivity : 0 ≤ (K.Q : ℝ)^33 * K.w014017^2)
            linarith only [hu,w405886]
'''),
        (168, 168, r'''      ≤ K.w861225 * ((K.Q : ℝ) ^ 17 * K.w014017 * (3/4) / logFactor K.Q) := by
'''),
        (170, 170, r'''    _ = (K.Q : ℝ) ^ 11 * K.w861225 * ((K.Q : ℝ) ^ 6 * K.w014017 * (3/4) / logFactor K.Q) := by ring
'''),
        (172, 171, r'''
theorem w404939 (h : K.w919035) (hs : w554842 K dep τ) :
    K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.w014017 * K.J / 2 := by
  refine le_trans ((short_norm h hs).trans
    (div_le_self (by have := h.w355061; have := h.w705503; positivity)
      (le_trans (by norm_num) (logFactor_two K.Q)))) ?_
  have hq : 100 ≤ (K.Q:ℝ)^2 := le_trans h.w768790 (le_self_pow₀ h.w521076 two_ne_zero)
  have hpos : 0 ≤ (K.Q:ℝ)^6 * K.w014017 * K.J :=
    mul_nonneg (mul_nonneg (by positivity) h.w355061.le) h.w705503.le
  rw [show (K.Q:ℝ)^8 = (K.Q:ℝ)^2 * (K.Q:ℝ)^6 by ring]
  linarith only [mul_le_mul_of_nonneg_right hq hpos,hpos]
'''),
        (178, 178, r'''  refine w403157 K.level _ _ (fun x : w536022 dep => if x.2 then (K.Q : ℝ) ^ 11 + K.Q + 1 else 0)
'''),
        (182, 182, r'''    · have hr : (w183528 K τ (G.w036615.v153197 β) : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by
'''),
        (194, 195, r'''    calc n * K.level.κ * (Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 11 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.w014017 ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 11) ^ 2) := by
'''),
        (198, 198, r'''      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.w014017) ^ 2 := by
          have h24 := mul_le_mul_of_nonneg_right (h.w360916 (by decide : 24 ≤ 28)) (sq_nonneg K.w014017)
          linarith only [h24,w809874]
'''),
        (202, 202, r'''    w982958.w530450 K.level (w520435 K dep τ ω) (((K.Q ^ 11 : ℕ) : ℝ≥0) • G.wt dep 0
'''),
        (204, 205, r'''      7 / 10 * 24 * K.w014017 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
'''),
        (225, 226, r'''    have hn : (n : ℝ) ≤ 2 := by exact_mod_cast h.short
    have hκ : (n : ℝ) * K.level.κ ≤ 4 / 5 * K.w014017 ^ 2 :=
      calc _ ≤ 2 * (2 / 5 * K.w014017 ^ 2) :=
               mul_le_mul hn (h.w001460.2.1.trans h.w001460.2.2)
                 (by linarith [h.w001460.1,sq_nonneg K.w014017]) (by norm_num)
           _ = _ := by ring
    have hn' : (2 + (n : ℝ)) ≤ 4 := by linarith
'''),
        (228, 229, r'''        ≤ (4 / 5 * K.w014017 ^ 2) * (22 * (4:ℝ) ^ 2) := by
          refine mul_le_mul hκ ?_ (by positivity) (by positivity)
'''),
        (231, 231, r'''      _ ≤ (7 / 10 * 24 * K.w014017) ^ 2 := by nlinarith [sq_nonneg K.w014017]
'''),
        (272, 271, r'''theorem label_mass (hs : w554842 K dep τ) (s t : w036615 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 44 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
  have hcard : ∑ _x : w536022 dep, (1 : ℝ) = 2 * Fintype.card (w036615 dep) := by
    simp [Fintype.card_prod]
    ring
  calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : w536022 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : w536022 dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => w899580 hst α.1 α.2 j).trans
            (w322695 zero_le_one _)
      _ = 2 * Fintype.card (w036615 dep) := hcard
      _ ≤ 44 := by linarith

'''),
    ]),
    "M61457": ("40c90af74b51dec83fdd0461299bf2374fd9b8886d0b471d349d84d840eb69eb", [
        (40, 40, r'''  have w474264 := h.radius_one (i := 11) (by norm_num)
'''),
        (51, 51, r'''    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.rowRadius 11 := by
'''),
        (55, 55, r'''    have w040236 : dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤ m * (7 * K.rowRadius 11) := by
'''),
        (63, 63, r'''    have w776187 := h.w057182 (i := 10) (j := 22) (by norm_num)
'''),
        (65, 65, r'''        ≤ (m * Real.log (q : ℕ)) * (7 * K.rowRadius 11) := by
'''),
        (67, 69, r'''      _ ≤ K.w861225 * (7 * K.rowRadius 11) := by gcongr
      _ = 7 * (K.rowRadius 22 * K.J) := by rw [mul_left_comm, K.rowCost]
      _ ≤ K.w717789 10 * K.J := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [h.radius_le 22,h.w978070 22,w776187]) h.w705503.le
'''),
    ]),
    "M62188": ("ae2a488f6ccc9ab84c6358df2c9969aa8e5b70f3f6fe4dca36b7598460a25eaa", [
        (94, 94, r'''  exact ⟨S.gaussianGap ok.pf steps (mesh_le_identity h) hE a,
    (S.w343521 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left w305471 (by positivity))⟩
'''),
        (104, 104, r'''  exact ⟨GaussianGap.image c _ _ (w305471 E a hE).1,
    (congrArg (· ^ 2) (c.w188693.dist_eq _ _)).trans_le (w305471 E a hE).2⟩
'''),
    ]),
    "M70656": ("082c691c6363f4df05b5ddd3442f76be21296c5147aa4dd74ca40a4a957d9fad", [
        (15, 15, r'''theorem topFull (h : K.w919035) (y : A.M.F) (e : ℝ) (hy : K.w410513 y) (he : 0 ≤ e)
    (hp : v288354.w836350 K.level a.frame y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)) :
    -w620020.w680012 d a.q a.Λ y ≤ K.tight 10 * K.J * w225675 y.w219048 +
      (K.Q : ℝ)^6 * K.w014017 * K.J * e + K.w717789 40 * K.J := by
  refine (a.top y e hy he hp).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.rate_le h.w355061.le) h.w705503.le) he

theorem topOld (h : K.w919035) (y : A.M.F) (e : ℝ) (hy : K.w410513 y) (he : 0 ≤ e)
    (hp : v288354.w836350 K.level a.frame y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)) :
    -w620020.w680012 d a.q a.Λ y ≤ K.w717789 10 * K.J * w225675 y.w219048 +
      (K.Q : ℝ)^6 * K.w014017 * K.J * e + K.w717789 40 * K.J := by
  refine (a.topFull h y e hy he hp).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.tight_le 10)
    h.w705503.le) (w603083 _)

theorem lowerTight (h : K.w919035) (hs : w554842 K dep τ) (N : ℕ)
'''),
        (17, 18, r'''    (hy : K.w876224 a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 33) 10 (K.Q ^ 10)) :
    N * (K.w557612 a.w683768 (G.wt dep s t) - 3 * K.tight 9 * K.w014017 * K.J) ≤
'''),
        (21, 21, r'''  have w305054 : v288354.w836350 K.level a.frame y (N * K.w717789 33) (10 * K.π)
'''),
        (24, 25, r'''  have htop := a.topFull h y _ (hy.1.w921159 h le_rfl)
    (mul_nonneg N.cast_nonneg (h.w978070 33).le) w305054
'''),
        (38, 40, r'''  have w089285 : K.Q * K.tight 10 = K.tight 9 := h.tight_step 9
  have w778871 := h.w257874 (a := 6) (i := 27) (j := 33) rfl
  have w852873 : K.w717789 33 ≤ K.w014017 := h.w216088 (Nat.zero_le 33) |>.trans_eq
'''),
        (42, 45, r'''  have w564439 := h.tight_room (show 9 < 10 by norm_num)
  have w773800 := h.tight_room (show 9 < 27 by norm_num)
  have w785064 := h.tight_room (show 9 < 40 by norm_num)
  have w564439 := (mul_le_mul_of_nonneg_left (h.tight_le 10) (by norm_num : (0:ℝ) ≤ 100)).trans w564439
  have w109661 := h.tight_pos 10
'''),
        (47, 51, r'''  have a1 : K.tight 10 * K.J * w225675 y.w219048 ≤
      9 / 10 * K.tight 9 * (N * K.J * K.w014017) +
        K.tight 10 * (N * K.J * K.w014017) :=
    calc K.tight 10 * K.J * w225675 y.w219048
        ≤ K.tight 10 * K.J * (N * (9 / 10 * K.Q * K.w014017) + N * K.w014017) := by
'''),
        (54, 55, r'''      _ = 9 / 10 * (K.Q * K.tight 10) * (N * K.J * K.w014017) +
          K.tight 10 * (N * K.J * K.w014017) := by ring
'''),
        (57, 58, r'''  have a2 : (K.Q : ℝ) ^ 6 * K.w014017 * K.J * (N * K.w717789 33) =
      K.w717789 27 * (N * K.J * K.w014017) := by
'''),
        (63, 63, r'''    mul_le_mul_of_nonneg_right w785064 hP, mul_nonneg (h.tight_pos 9).le hP]

theorem w741171 (h : K.w919035) (hs : w554842 K dep τ) (N : ℕ)
    (s t : w036615 dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.w876224 a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 33) 10 (K.Q ^ 10)) :
    N * (K.w557612 a.w683768 (G.wt dep s t) - 3 * K.w717789 9 * K.w014017 * K.J) ≤
      d.D y := by
  refine le_trans ?_ (a.lowerTight h hs N s t y hN hst hy)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.tight_le 9) (by norm_num)) h.w355061.le) h.w705503.le
'''),
        (67, 67, r'''    (hx : K.w876224 a.frame w x (K.w717789 33) 100 1) (hn : w225675 x.w219048 ≤ K.Q * K.w014017)
'''),
        (81, 81, r'''  have w305054 : v288354.w836350 K.level a.frame r (K.w717789 33) (10 * K.π)
'''),
        (87, 87, r'''  have htop := a.topOld h r _ (hr.w921159 h
'''),
        (89, 89, r'''    (h.w978070 33).le w305054
'''),
        (94, 94, r'''  have w861758 := h.w257874 (a := 6) (i := 27) (j := 33) rfl
'''),
        (103, 104, r'''  have t2 : (K.Q : ℝ) ^ 6 * K.w014017 * K.J * K.w717789 33 =
      K.w717789 27 * (K.w014017 * K.J) := by
'''),
        (108, 108, r'''  have w748634 := mul_le_mul_of_nonneg_right (h.w057182 (show 9 < 27 by norm_num)) hP
'''),
        (132, 133, r'''      K.w876224 a.frame (G.wt dep s t) y (K.rowRadius 33) 100 1 ∧
      d.D y ≤ K.w557612 a.w683768 (G.wt dep s t) + K.tight 9 * K.w014017 * K.J ∧
'''),
        (135, 135, r'''      w620020.w680012 d a.q a.Λ y ≤ 2 * K.tight 9 * K.w014017 * K.J) := by
'''),
        (157, 157, r'''  have hy' : K.w876224 a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.w717789 33) 10
'''),
        (159, 159, r'''    simpa using hy.mono hK (hK.w216088 (show 33 ≤ 60 by norm_num)) (by norm_num)
'''),
        (165, 165, r'''  have w773342 : K.w717789 60 * K.w014017 * K.J ≤ K.tight 9 * K.w014017 * K.J := by
'''),
        (169, 170, r'''    · exact hK.tight_lower (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨w181829,
    hy.mono hK (hK.radius_high (by decide : 33 ≤ 59)) le_rfl le_rfl, hD.trans (add_le_add le_rfl w773342), ?_, ?_⟩⟩
'''),
        (184, 184, r'''      have hD := hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.w322204.tight_le 9) (by norm_num : (0:ℝ) ≤ 2))
          h.w322204.w355061.le) h.w322204.w705503.le)
      obtain ⟨l, hl⟩ := a.w660632 h.w322204 hs _ _ (b * K.w338779) (hy.mono h.w322204 (h.w322204.radius_le 33) le_rfl le_rfl) hn hD
'''),
    ]),
    "M72146": ("a0e0c2579d680f68dae854df6c4b133f0ada274934ecf44ff18447699c0b9708", [
        (175, 175, r'''      ((1 : ℕ) * (2 * K.rowRadius 33)) 90 1 := by
'''),
        (177, 177, r'''    (show K.rowRadius 33 ≤ 2 * K.rowRadius 33 by linarith only [h.radius_pos 33]) (by norm_num : 90 ≤ 99) le_rfl
'''),
        (183, 183, r'''      ((1 : ℕ) * (2 * K.rowRadius 33)) 90 1) :
'''),
        (185, 185, r'''        ^ 22) 3 :=
'''),
        (193, 193, r'''        ^ 22) 3 ∧
'''),
        (195, 195, r'''        (1 / (K.Q : ℝ) ^ 22) 3) := by
'''),
        (203, 203, r'''    a.w122264 (V.w130487 x) (V.w652067 x) (1 / (K.Q : ℝ) ^ 22) 3 ∧
'''),
        (220, 220, r'''  have h32 : 1 / (K.Q : ℝ) ^ 22 ≤ 1 / (K.Q : ℝ) ^ 4 :=
'''),
    ]),
    "M74046": ("8e84f97d5a6cfc4bcc74f62b10a793e3a3069e406a9091605d387358bfa87c6a", [
        (14, 15, r'''private theorem w098414 {l : ι} (hτ : τ l ≤ 1) : w183528 K τ l ≤ K.Q ^ 11 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 11 ≤ ((K.Q ^ 11 : ℕ) : ℝ) := by
'''),
        (22, 24, r'''    1 ≤ w183528 K τ l ∧ w183528 K τ l ≤ K.Q ^ 11 + 1 ∧
      τ l * (K.Q : ℝ) ^ 11 + 1 ≤ w183528 K τ l ∧ w183528 K τ l ≤ τ l * (K.Q : ℝ) ^ 11 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 11 := by positivity
'''),
        (27, 27, r'''  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 11)]
'''),
        (31, 31, r'''private theorem w476290 (β : w036615 dep) {i : ℕ} (hi : i ≤ K.Q ^ 11) :
'''),
        (37, 37, r'''theorem w917227 {β β' : w036615 dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 11 + 1) (hi' : i' ≤ K.Q ^ 11 + 1)
'''),
        (56, 56, r'''theorem w197139 (β : w036615 dep) {i : ℕ} (hi : i ≤ K.Q ^ 11 + 1) :
'''),
        (76, 76, r'''    ∃ i : Fin (K.Q ^ 11 + 1), w183528 K τ (G.w036615.v153197 β) = (i : ℕ) + 1 ∧
'''),
        (133, 134, r'''  have h13 : K.Q ^ 11 + 3 ≤ 2 * K.Q ^ 11 := by
    have := h.w811410 (i := 0) (j := 11) (by norm_num)
'''),
        (137, 138, r'''  have key : Fintype.card (w036615 dep) * (K.Q ^ 11 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (w036615 dep) * (K.Q ^ 11 + 3) ≤ K.Q * (2 * K.Q ^ 11) :=
'''),
        (140, 140, r'''      _ = 2 * K.Q ^ 12 := by ring
      _ ≤ 2 * K.Q ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := h.w118401;omega) (by decide))
'''),
        (185, 186, r'''private theorem w407685 (h : K.w919035) {o i : ℕ} (hi : i ≤ K.Q ^ 11 + 1) :
    ∑ j : Fin n, (w646265 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 11 := by
'''),
        (188, 191, r'''  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 11 := by
    simpa using h.w360916 (i := 1) (j := 11) (by norm_num)
  linarith [h.w553468, h.w429866 11]
'''),
        (200, 200, r'''    ∑ j, (w575901 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 11 := by
'''),
        (208, 208, r'''    ∑ j, (w717301 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 11 := by
'''),
        (216, 216, r'''    (x : w536022 dep) : ∑ j, (w520435 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 11 := by
'''),
        (225, 225, r'''    (c : ℝ) * (3 * (K.Q : ℝ) ^ 11) ≤ (K.Q : ℝ) ^ 28 := by
'''),
        (227, 228, r'''  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 11) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 11) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 25 := by ring
    _ ≤ 6 * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_left (h.w360916 (by decide)) (by norm_num)
'''),
    ]),
    "M78515": ("4f054b8378f2afb30d1670795142dd7f2737aa8548867b3e131091c66d95d2e7", [
        (41, 41, r'''private theorem w945210 (β : w036615 dep) {i : ℕ} (h : i < K.Q ^ 11 + 1) :
'''),
        (47, 47, r'''    (β : w036615 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 11 + 1) :
'''),
        (58, 58, r'''    (hc : c β < K.Q ^ 11 + 1) :
'''),
        (125, 125, r'''    have hQ : c₀ β < K.Q ^ 11 + 1 := by
'''),
        (140, 142, r'''    w110946 Z pt (w078492 K dep τ u) ((K.Q : ℝ) ^ 12 * p) (512 * (K.Q : ℝ) ^ 11 / 9 * δ) := by
  have hN : ∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) ≤ 44 * K.Q ^ 11 :=
    calc ∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) ≤ ∑ _β : w036615 dep, (K.Q ^ 11 + 1) :=
'''),
        (145, 147, r'''      _ ≤ 44 * K.Q ^ 11 := by
        rw [Fintype.card_prod, Fintype.card_fin]
        have a : K.Q ^ 11 + 1 ≤ 2 * K.Q ^ 11 := by
          have := h.w811410 (i := 0) (j := 11) (by norm_num)
          rw [pow_zero] at this
          omega
        calc
          _ ≤ 22 * (2 * K.Q ^ 11) := Nat.mul_le_mul hs.narrow a
          _ = 44 * K.Q ^ 11 := by ring
  have hN' : ((∑ β : w036615 dep, w183528 K τ (G.w036615.v153197 β) : ℕ) : ℝ) ≤
      44 * (K.Q : ℝ) ^ 11 := by exact_mod_cast hN
  have hQ : (396:ℝ) ≤ K.Q := by exact_mod_cast (show 396 ≤ K.Q from le_trans (by decide) h.largeQ)
  have hc : 44 * (K.Q : ℝ)^11 ≤ 512 * (K.Q : ℝ)^11 / 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h.w108856 11]
  have hp' : 44 * (K.Q : ℝ)^11 ≤ (K.Q : ℝ)^12 := by
    rw [pow_succ' _ 11]
    linarith only [mul_le_mul_of_nonneg_right hQ (h.w108856 11).le, h.w108856 11]
'''),
        (150, 150, r'''  exact w495259.mono (mul_le_mul_of_nonneg_right (hN'.trans hp') hp) (mul_le_mul_of_nonneg_right (hN'.trans hc) hδ)
'''),
    ]),
    "M79862": ("457f88100d90730d15620df82badd43d09db3f2342786df27b792fa54bd920c5", [
        (31, 32, r'''  have w145892 : 1 + (K.Q ^ 11 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.w811410 (show 21 < 59 by norm_num)
'''),
        (34, 35, r'''    have : K.Q ^ 10 ≤ K.Q ^ 21 := Nat.pow_le_pow_right (by linarith [h.w118401]) (by norm_num)
    have : (K.Q ^ 11 + 1) * K.Q ^ 10 = K.Q ^ 21 + K.Q ^ 10 := by ring
'''),
        (40, 40, r'''  have w420811 := ((R.w000284 ω).w890664 h w002935 (hx.v246168 h (K.Q ^ 11)) (by norm_num) le_rfl w145892).1
'''),
        (54, 54, r'''  have w088604 : ((K.Q ^ 11 : ℕ) : ℝ) * K.w717789 33 = K.w717789 22 := by
'''),
        (56, 56, r'''  have w341140 : K.w861225 * (24 * K.w014017) = 24 * K.w717789 11 * K.J := by
'''),
        (58, 58, r'''  have w931234 : 100 * K.w717789 11 ≤ K.tight 10 := h.tight_room (by norm_num)
'''),
        (61, 62, r'''    linarith [(abs_le.1 hxx).2, w485201 33, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).w219048 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) ≤ 24 * K.w014017 := by
'''),
        (65, 68, r'''    linarith [(abs_le.1 w420811).2, h.radius_le 11, w485201 11, w485201 22, h.w416030]
  have ht : w225675 (R.Θ ω).w219048 ≤ (K.Q : ℝ) ^ 11 * w225675 x.w219048 + 24 * K.w014017 := by
    have h₁ : w225675 (R.Θ ω).w219048 ≤ dist (R.Θ ω).w219048 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) +
        w225675 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) := dist_triangle _ _ _
'''),
        (77, 78, r'''  have w065034 : (K.Q : ℝ) ^ 11 * K.w861225 = K.J := h.w486559
  have w180220 : 24 * K.w717789 11 * K.J ≤ K.tight 10 * K.J :=
'''),
        (91, 91, r'''      _ ≤ K.w861225 * ((K.Q : ℝ) ^ 11 * w225675 x.w219048 + 24 * K.w014017) :=
'''),
        (93, 94, r'''      _ = K.J * w225675 x.w219048 + 24 * K.w717789 11 * K.J := by rw [mul_add, w341140, ← w065034]; ring
      _ ≤ K.J * (w225675 x.w219048 + K.tight 10) := by linarith
'''),
        (122, 122, r'''        3 * (24 * K.w014017) := by
'''),
        (124, 124, r'''      have h12 : w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12 ≤ 2 * (24 * K.w014017) := by
'''),
        (126, 128, r'''        have := mul_le_mul_of_nonneg_left ha (h.w108856 11).le
        have := mul_le_mul_of_nonneg_right (h.w429866 12) h.w355061.le
'''),
        (130, 130, r'''      linarith [h.w416030]
'''),
        (134, 134, r'''          3 * (w225675 v.w219048 * (24 * K.w717789 11 * K.J)) := by
'''),
        (139, 139, r'''    have hip := w903466.w000746 v.w219048 (((K.Q ^ 11 : ℕ) : ℝ≥0) • x.w219048) (R.Θ ω).w219048
'''),
        (143, 145, r'''      hL.le).trans_eq (show _ = w225675 v.w219048 * (24 * K.w717789 11 * K.J) by rw [← w341140]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 11 - K.J| ≤ K.J / (K.Q : ℝ) ^ 49 := by
      have e : (K.Q : ℝ) ^ 11 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 49 :=
'''),
        (147, 148, r'''      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.w108856 11).le
      have h₂ := mul_le_mul_of_nonneg_left w625572 (h.w108856 11).le
'''),
        (151, 152, r'''    have hε : K.J / (K.Q : ℝ) ^ 49 * (K.Q * K.w014017) ≤ K.w717789 11 * K.J := by
      calc _ = K.w717789 48 * K.J := by rw [w444176.w057680]; field_simp
'''),
        (155, 155, r'''        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 11 - K.J) * w530770 v.w219048 x.w219048 := by
'''),
        (157, 157, r'''      calc _ ≤ K.J / (K.Q : ℝ) ^ 49 * (w225675 v.w219048 * (K.Q * K.w014017)) :=
'''),
        (160, 160, r'''        _ = w225675 v.w219048 * (K.J / (K.Q : ℝ) ^ 49 * (K.Q * K.w014017)) := by ring
'''),
    ]),
    "M86149": ("51e94d254025b50c667baad6a8756c67ef3a1ecf613019f0e4a6d71482756359", [
        (1, 0, r'''import P.M70656
'''),
        (30, 30, r'''    w * (1 / q ^ 22 + 1 / q ^ 60) ≤ (1 / q ^ 10) ^ 2 := by
'''),
        (32, 32, r'''  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 22 :=
'''),
        (34, 37, r'''  have h₂ : q * (2 / q ^ 22) = 2 / q ^ 21 := by field_simp
  have h₃ : (1 / q ^ 10) ^ 2 = q / q ^ 21 := by field_simp
  calc w * (1 / q ^ 22 + 1 / q ^ 60) ≤ q * (2 / q ^ 22) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 22 = 1 / q ^ 22 + 1 / q ^ 22 by ring])
'''),
        (39, 39, r'''    _ ≤ (1 / q ^ 10) ^ 2 := by
'''),
        (70, 71, r'''    K.tight 10 * ny +
        (K.Q : ℝ) ^ 6 * K.w014017 * (K.w717789 33 + k / (K.Q : ℝ) ^ 10 + K.level.w675907)
'''),
        (73, 74, r'''        K.w717789 40 + 2 * K.tight 9 * K.w014017 + k ^ 2 / 2 +
        K.tight 10 * (2 * w733626 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
'''),
        (78, 82, r'''  have e₁ : (K.Q : ℝ) ^ 6 * K.w717789 33 = K.w717789 27 := h.w257874 rfl
  have e₂ : (K.Q : ℝ) ^ 6 * K.w717789 14 = K.w717789 8 := h.w257874 rfl
  have e₃ : k / (K.Q : ℝ) ^ 10 ≤ 2 * K.w717789 14 := by
    rw [div_le_iff₀ (h.w108856 10)]
    have : (K.Q : ℝ) ^ 10 * K.w717789 14 = K.w717789 4 := h.w257874 rfl
'''),
        (84, 84, r'''  have e₄ : K.w014017 * K.level.w675907 ≤ K.w717789 33 := by
    refine le_trans ?_ (h.w216088 (by decide : 33 ≤ 60))
'''),
        (87, 89, r'''  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 6 * K.w014017)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.w108856 6).le
  have f₃ : (K.Q : ℝ) ^ 6 * K.w014017 * (2 * K.w717789 14) =
'''),
        (92, 92, r'''  have f₄ : (K.Q : ℝ) ^ 6 * K.w014017 * (K.w717789 33 + k / (K.Q : ℝ) ^ 10 +
'''),
        (94, 97, r'''      K.w014017 * ((K.Q : ℝ) ^ 6 * K.w717789 33) +
        (K.Q : ℝ) ^ 6 * K.w014017 * (k / (K.Q : ℝ) ^ 10) +
        (K.Q : ℝ) ^ 6 * (K.w014017 * K.level.w675907) := by ring
  have w475674 := (h.tight_pos 10).le
'''),
        (100, 101, r'''  have a₃ : K.tight 10 * (K.Q * K.w014017) = K.tight 9 * K.w014017 := by
    rw [← h.tight_step 9]; ring
'''),
        (106, 107, r'''  have c₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h.tight_le 10) (by norm_num : (0:ℝ) ≤ 100)).trans (h.w057182 (show 3 < 10 by norm_num))) hk₀
  have c₃ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h.tight_le 9) (by norm_num : (0:ℝ) ≤ 100)).trans (h.w057182 (by norm_num : 8 < 9))) w378092.le
'''),
        (109, 109, r'''  have w319233 := mul_le_mul_of_nonneg_left (h.w057182 (by norm_num : 7 < 27)) w378092.le
'''),
        (111, 111, r'''  have w114470 := h.w057182 (show 7 < 27 by norm_num)
'''),
        (126, 126, r'''        (N / (K.Q : ℝ) ^ 10) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
'''),
        (156, 155, r'''  have hrp := hrp.mono h (h.radius_le 33) le_rfl le_rfl
'''),
        (171, 171, r'''  have w074124 := w546358 K.level a.frame y _ _ _ (K.w717789 33) (10 * K.π) K.μ (hrp.w130928 h) le_rfl
'''),
        (173, 173, r'''  have w661166 := w546358 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 10) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
'''),
        (181, 182, r'''  have htop := a.topFull h _ _ hind.2
    (add_nonneg (add_nonneg (h.w978070 33).le (by positivity)) (Real.sqrt_nonneg _)) w800729
'''),
        (187, 187, r'''    h.w705503.le (h.tight_pos 10).le hdist (hb y) htop w252782
'''),
        (190, 198, r'''    rw [mul_one_div]
    exact h.rankEntropy
'''),
    ]),
    "M88351": ("f31adf03efb84246e537ef8478bf5c70f7f5c1898956cb73906bf3d1946afd26", [
        (9, 8, r'''set_option maxHeartbeats 1500000
noncomputable section
namespace w403962.w683092
open w357961 w919496 w560912 w903466 w560388
open MeasureTheory ProbabilityTheory Set
private theorem gapExp (Q : ℝ) (hq : 0 < Q ∧ Q ≤ 2^960) :
    Real.exp (-(65536:ℝ) + 65536/2) ≤ (1/12) / Q^22 := by
  have hp := hq.1
  have hl := Real.log_le_log hp hq.2
  rw [Real.log_pow] at hl
  rw [show (1/12 : ℝ) / Q^22 = 1 / (12 * Q^22) by ring,
      one_div (12 * Q^22), ← Real.exp_log (show 0 < 12 * Q^22 by positivity), ← Real.exp_neg,
      Real.exp_le_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast at hl ⊢
  linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]

variable {L : Type} [w694147 L]

private theorem gapTails {Q r : ℝ} {z : w560912 L} (hz : v645707 z) (hq : 0 < Q ∧ Q ≤ 2^960)
    (hr : 0 < r) (small : 256 * w225675 z ≤ r) :
    val (z.step r) ≤ (1/12)/Q^22 ∧ v296260 L - val (z.step (-r)) ≤ (1/12)/Q^22 := by
  let v := (w225675 z ^ 2).toNNReal
  have hd : z.v008408 = gaussianReal 0 v := hz
  rw [← w212221, ← w600026, hd]
  have hp := hq.1
  have hi : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) := ⟨aemeasurable_id, Measure.map_id⟩
  have sq : (v : ℝ) * (65536/r)^2 ≤ 65536 := by
    rw [show (v:ℝ) = w225675 z ^ 2 from Real.coe_toNNReal _ (sq_nonneg _),
      ← mul_pow, ← mul_div_assoc, mul_comm (w225675 z)]
    have hp' : 0 ≤ w225675 z := w603083 z
    exact (pow_le_pow_left₀ (by positivity) (show 65536 * w225675 z / r ≤ 256 from
      (div_le_iff₀ hr).mpr (by linarith only [small])) 2).trans (by norm_num)
  have p : -(65536/r) * r = -65536 := by field_simp
  have bound := gapExp Q hq
  constructor
  · have t := measure_ge_le_exp_mul_mgf (X:=id) r (show 0 ≤ 65536/r by positivity)
      (integrable_exp_mul_gaussianReal (μ:=0) (v:=v) (65536/r))
    rw [mgf_gaussianReal hi, ← Real.exp_add, p] at t
    exact t.trans ((Real.exp_le_exp.mpr (by linarith only [sq])).trans bound)
  · refine (measureReal_mono Iio_subset_Iic_self).trans ?_
    have t := measure_le_le_exp_mul_mgf (X:=id) (-r) (neg_nonpos.mpr (show 0 ≤ 65536/r by positivity))
      (integrable_exp_mul_gaussianReal (μ:=0) (v:=v) (-(65536/r)))
    rw [mgf_gaussianReal hi, ← Real.exp_add, neg_neg, mul_neg, ← neg_mul, p, neg_sq] at t
    exact t.trans ((Real.exp_le_exp.mpr (by linarith only [sq])).trans bound)
private theorem roundedGap {x w : w560912 L} {Q r : ℝ} (hg : GaussianGap w x)
    (hq : 0 < Q ∧ Q ≤ 2^960) (hr : 0 < r) (small : 256 * dist w x ≤ r) (a : ℝ) :
    rel (w.step a) (x.step (a - 2*r)) ≤ (1/12)/Q^22 ∧
      rel (x.step a) (w.step (a - 2*r)) ≤ (1/12)/Q^22 := by
  obtain ⟨z,hz,rfl⟩ := hg
  rw [dist_comm, w809199] at small
  obtain ⟨pos,neg⟩ := gapTails hz hq hr small
  constructor
  · have up : (x ⊞₂ z).step a ≤ x.step (a - 2*r) ⊔ z.step r := by
      rw [w823686]
      refine iInf₂_le_of_le (a-r) (show a-r ∈ Iio a by exact sub_lt_self _ hr) ?_
      refine iSup_le fun b => ?_
      rcases le_total (a-2*r) b with t | t
      · exact inf_le_left.trans ((x.anti t).trans le_sup_left)
      · exact inf_le_right.trans ((z.anti (by linarith only [t])).trans le_sup_right)
    have h := w560912.w472769 (sup_le up le_sup_left)
    have h₀ := w560912.w472769 (show (⊥ : L) ≤ x.step (a-2*r) ⊓ z.step r from bot_le)
    rw [w694147.val_bot] at h₀
    unfold rel
    linarith only [h,h₀,pos,w391512 ((x ⊞₂ z).step a) (x.step (a-2*r)),w391512 (x.step (a-2*r)) (z.step r)]
  · have le : x.step a ⊓ z.step (-r) ≤ x.step a ⊓ (x ⊞₂ z).step (a-2*r) :=
      le_inf inf_le_left ((w570824 _ _ _ _).trans ((x ⊞₂ z).anti (by linarith only [hr])))
    have h₁ := w560912.w472769 (le_top : x.step a ⊔ z.step (-r) ≤ (⊤ : L))
    unfold rel
    unfold v296260 at neg
    linarith only [w560912.w472769 le,h₁,neg,w391512 (x.step a) (z.step (-r))]

theorem coupledStep {x y w : w560912 L} {v : ℝ≥0} {Q e r : ℝ} (b : ℝ)
    (hv : 0 < v) (hr : 0 < r) (hq : 0 < Q ∧ Q ≤ 2^960) (law : w.v008408 = gaussianReal 0 v)
    (hg : GaussianGap w x) (hy : dist y x ≤ e) (small : 256 * dist w x ≤ r) :
    v560712 (y.step b) (w.step b) ≤ 2*(e/r)^2 + 2*((1/12)/Q^22) + 2*(3*r)/Real.sqrt (2 * Real.pi * v) := by
  have density : ∀ a : ℝ, rel (w.step (a - 3*r)) (w.step a) ≤ (3*r) / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have hnorm := w057476 L w v hv law
    rw [rel, inf_eq_right.2 (w.anti (by linarith)),hnorm,hnorm, mul_comm _ (v:ℝ),Real.sqrt_mul v.coe_nonneg]
    have h := w628358 (Real.sqrt v) (a-3*r) a (Real.sqrt_pos.2 (by exact_mod_cast hv))
    rw [show a - 3*r - a = -(3*r) by ring,abs_neg,abs_of_pos (by positivity : 0 < 3*r)] at h
    exact (le_abs_self _).trans h
  have bad : ∀ (p q : w560912 L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a-r)) ≤ (e/r)^2 := by
    intro p q a h
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith only [w178012 p q a hr,pow_le_pow_left₀ dist_nonneg h 2]
  have forward := (w668624 (y.step b) (x.step (b-r)) _).trans (add_le_add (bad y x b hy)
    (roundedGap hg hq hr small (b-r)).2)
  rw [show b-r-2*r = b-3*r by ring] at forward
  have left := (w668624 _ (w.step (b-3*r)) _).trans (add_le_add forward (density b))
  have reverse := (w668624 _ (x.step (b+3*r-2*r)) _).trans (add_le_add
    (roundedGap hg hq hr small (b+3*r)).1 (bad x y _ (by rwa [dist_comm])))
  rw [show b+3*r-2*r-r = b by ring] at reverse
  have right := (w668624 _ (w.step (b+3*r)) _).trans (add_le_add (density (b+3*r)) reverse)
  rw [add_sub_cancel_right] at right
  rw [w189959, mul_div_assoc]
  linarith only [left,right]

end w403962.w683092

'''),
        (30, 39, r''''''),
        (69, 69, r'''    (hy : K.w876224 (G.v099498 dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * (2 * K.rowRadius 33)) 90 c)
'''),
        (71, 71, r'''    a.w122264 (y.step l) (a.w696550 z s t b) (1 / (K.Q : ℝ) ^ 22 + 2 * δ / K.w014017)
'''),
        (98, 98, r'''      dist (A.w420401 P y) (K.level.w515110 P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * (2 * K.rowRadius 33) :=
'''),
        (120, 120, r'''  have w110546 : dist (A.w420401 P y') (K.level.w515110 P E' (G.wt dep s t)) ≤ (2 * K.rowRadius 33) := by
'''),
        (124, 124, r'''        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * (2 * K.rowRadius 33)) :=
'''),
        (126, 127, r'''      _ = (2 * K.rowRadius 33) := by push_cast; field_simp
  set e := (2 * K.rowRadius 33) + K.level.w199728 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with w768611
'''),
        (156, 157, r'''  have hr : 0 < K.w717789 22 / 6 := div_pos (h.w978070 _) (by norm_num)
  have hR := w751008 A P y' w v e (K.w717789 22 / 6) ((l : ℝ) / N) w598398 hr hnorm w469865
'''),
        (166, 187, r'''  have w062432 : 2 * (K.w717789 22 / 6) / Real.sqrt (2 * Real.pi * v) ≤ (2/3) / (K.Q : ℝ) ^ 22 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (h.w108856 22)]
    have := h.w257874 (a := 22) (i := 0) (j := 22) rfl
'''),
        (189, 190, r'''    linarith only [this,w227713]
  have direct : w919496.v560712 (A.red P (y.step l)) (w.step ((l:ℝ) / N)) ≤ 1 / (K.Q:ℝ)^22 := by
    rcases h.w598881.2 with basic | ⟨fine,upper,coupling⟩
    · have he : 15 * e ≤ K.w717789 33 := by
        have w749115 := label_mass hs s t hw.1
        have w264636 : 480 * K.rowRadius 33 ≤ K.w717789 33 := by
          unfold w444176.rowRadius
          linarith only [h.w978070 33]
        have := mul_le_mul_of_nonneg_left w749115 h.w598881.1
        rw [w768611]
        linarith only [this,w264636,basic,(h.w978070 33).le]
      have w502249 : e / (K.w717789 22 / 6) ≤ (2 / 5) / (K.Q : ℝ) ^ 11 := by
        rw [div_le_div_iff₀ hr (h.w108856 11)]
        have := h.w257874 (a := 11) (i := 22) (j := 33) rfl
        linarith only [this,(h.w978070 22).le,mul_le_mul_of_nonneg_right he (h.w108856 11).le]
      have w886000 : 2 * (e / (K.w717789 22 / 6)) ^ 2 ≤ (1/3) / (K.Q : ℝ) ^ 22 := by
        have he0 : 0 ≤ e / (K.w717789 22 / 6) := div_nonneg (dist_nonneg.trans w469865) hr.le
        have h1 := pow_le_pow_left₀ he0 w502249 2
        refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
        rw [div_pow, ← pow_mul, show 11*2 = (22:ℕ) by decide, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      refine hR.trans ?_
      refine (add_le_add w886000 w062432).trans ?_
      rw [← add_div]
      exact le_of_eq (by ring)
    · have hr' : 0 < K.w717789 22 / 18 := div_pos (h.w978070 _) (by norm_num)
      have gap : w560388.GaussianGap w (K.level.w515110 P E' (G.wt dep s t)) := by
        rw [← hunit]
        exact coupling P hP _ _ w062544
      have hq : 0 < (K.Q:ℝ) ∧ (K.Q:ℝ) ≤ 2^960 := by
        exact ⟨lt_of_lt_of_le zero_lt_one h.w521076,by exact_mod_cast upper⟩
      have small : 256 * dist w (K.level.w515110 P E' (G.wt dep s t)) ≤
          K.w717789 22 / 18 := by
        have bound := w752278.trans (mul_le_mul_of_nonneg_left (label_mass hs s t hw.1) h.w598881.1)
        linarith only [bound,fine]
      have hstep := w683092.coupledStep ((l:ℝ)/N) w598398 hr' hq hnorm gap w110546 small
      change w919496.v560712 (A.red P (y'.step ((l:ℝ)/N))) (w.step ((l:ℝ)/N)) ≤ _ at hstep
      rw [w424931, show 3 * (K.w717789 22 / 18) = K.w717789 22 / 6 by ring] at hstep
      have rat : (2 * K.rowRadius 33) / (K.w717789 22 / 18) ≤ (1/4) / (K.Q:ℝ)^11 := by
        rw [div_le_div_iff₀ hr' (h.w108856 11)]
        have d := h.w257874 (a:=11) (i:=22) (j:=33) rfl
        unfold w444176.rowRadius
        rw [show 2 * (K.w717789 33 / 512) * (K.Q:ℝ)^11 =
          ((K.Q:ℝ)^11 * K.w717789 33) / 256 by ring, d]
        linarith only [h.w978070 22]
      have c := pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (h.radius_pos 33).le) hr'.le) rat 2
      rw [div_pow ((1:ℝ)/4), ← pow_mul, show 11 * 2 = (22:ℕ) by decide] at c
      refine hstep.trans ?_
      have fee : 2 * (((1:ℝ)/4)^2 / (K.Q:ℝ)^22) + 2*((1/12)/(K.Q:ℝ)^22) +
          (2/3)/(K.Q:ℝ)^22 ≤ 1/(K.Q:ℝ)^22 := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (h.w108856 22).le
      exact le_trans (by linarith only [c,w062432] :
        2 * ((2 * K.rowRadius 33) / (K.w717789 22 / 18))^2 + 2*((1/12)/(K.Q:ℝ)^22) +
        2 * (K.w717789 22 / 6) / Real.sqrt (2 * Real.pi * v) ≤ _) fee
'''),
        (194, 194, r'''    _ ≤ 1 / (K.Q : ℝ) ^ 22 + 2 * δ / K.w014017 := by
      exact add_le_add direct hshift
'''),
    ]),
    "M90801": ("53f99448791ab36af9178cf12e52db9c07db711882335272239b0e58406ecfe9", [
        (80, 80, r'''    div_le_div_of_nonneg_left w513829 (h.w108856 11) (h.w360916 (by norm_num))
'''),
        (96, 96, r'''    have hr' : (w183528 K τ (G.w036615.v153197 β) : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by exact_mod_cast hr
'''),
        (104, 107, r'''      have w367731 : r ≤ 2 * (K.Q : ℝ) ^ 11 := by
        linarith [h.w429866 11]
      have w212397 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 49) := by
        rw [← h.w889977 K.J (a := 11) (i := 49) (j := 60) rfl, ← mul_assoc]
'''),
        (109, 109, r'''      linarith [h.w402796 w513829 (i := 12) (j := 49) (by norm_num)]
'''),
    ]),
    "M92248": ("ade08a6484dd0e9dfff7094230f96fb4d5a99513cca0eca9876a268f95afef9b", [
        (23, 23, r'''    {s : w560388.w816080} {m : ℕ} (hyp : w300987.w038599 T s m) (hQ : K.Q = 100 * m ^ 3) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22) :
'''),
        (33, 33, r'''  refine ⟨⟨hyp.w049450.dep, hyp.w992493, ?_, narrow⟩, ?_, fun r hr => ?_⟩
'''),
    ]),
    "M93290": ("6a6d2d323097b8573e16acaf7f88ec71976cc9d92110a44bd4eb37045966c175", [
        (21, 21, r'''    K.w861225 * K.w717789 i = K.w717789 (i + 11) * K.J := by
'''),
        (23, 22, r'''  ring

theorem rowCost (i : ℕ) :
    K.w861225 * K.rowRadius i = K.rowRadius (i + 11) * K.J := by
  unfold rowRadius
  rw [← mul_div_assoc, K.w760867]
'''),
        (49, 48, r'''theorem rankEntropy :
    K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037) ≤ K.J / (K.Q : ℝ)^60 := by
  refine h.w194281.elim (fun bound => ?_) (fun good => good.1)
  have c0 := K.level.w872210.nonneg
  have hr : (1 : ℝ) ≤ K.level.w128037 := by exact_mod_cast K.level.w366885
  have hl : Real.log (2 * K.level.w128037) ≤ 2 * K.level.w128037 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left hl (mul_nonneg c0 (Nat.cast_nonneg _))).trans ?_
  convert bound using 1
  ring

theorem rankHeight :
    2 * K.level.w888671 * (K.level.w128037 : ℝ)^2 ≤ K.D₀ :=
  h.w194281.elim (fun bound => bound.trans ((div_le_self h.w705503.le (h.w429866 60)).trans h.low.2.2.1))
    (fun good => good.2)

'''),
        (75, 77, r'''theorem radius_pos (i : ℕ) : 0 < K.rowRadius i :=
  div_pos (h.w978070 i) (by norm_num)

theorem radius_le (i : ℕ) : K.rowRadius i ≤ K.w717789 i :=
  div_le_self (h.w978070 _).le (by norm_num)

theorem radius_high {i : ℕ} (hi : i ≤ 59) : K.w717789 60 ≤ K.rowRadius i := by
  unfold w444176.rowRadius
  rw [le_div_iff₀ (by norm_num),mul_comm]
  have hq : (512:ℝ) ≤ K.Q := by exact_mod_cast (show 512 ≤ K.Q from le_trans (by decide) h.largeQ)
  exact (mul_le_mul_of_nonneg_right hq (h.w978070 60).le).trans
    ((h.w716782 59).le.trans (h.w216088 hi))

theorem radius_one {i : ℕ} (hi : i ≤ 59) : 1 ≤ K.rowRadius i :=
  (h.w823120 le_rfl).trans (h.radius_high hi)

theorem radius_mono {i j : ℕ} (hi : i ≤ j) : K.rowRadius j ≤ K.rowRadius i :=
  div_le_div_of_nonneg_right (h.w216088 hi) (by norm_num)

theorem tight_pos (i : ℕ) : 0 < K.tight i :=
  div_pos (h.w978070 i) (by norm_num)

theorem tight_le (i : ℕ) : K.tight i ≤ K.w717789 i :=
  div_le_self (h.w978070 _).le (by norm_num)

theorem tight_step (i : ℕ) : K.Q * K.tight (i + 1) = K.tight i := by
  unfold w444176.tight
  rw [←mul_div_assoc,h.w716782]

theorem tight_room {i j : ℕ} (hij : i < j) : 100 * K.w717789 j ≤ K.tight i := by
  have hq : (100:ℝ) * 6277101735386680763835789423207666416102355444464034512896 ≤ K.Q := by
    exact_mod_cast (show 100 * 6277101735386680763835789423207666416102355444464034512896 ≤ K.Q from le_trans (by decide) h.savingQ)
  have he := (mul_le_mul_of_nonneg_right hq (h.w978070 (i+1)).le).trans_eq (h.w716782 i)
  unfold w444176.tight
  rw [le_div_iff₀ (by norm_num),mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (h.w216088 hij) (by norm_num : (0:ℝ) ≤ 100 * 6277101735386680763835789423207666416102355444464034512896)).trans he

theorem tight_lower {i j : ℕ} (hij : i < j) : K.w717789 j ≤ K.tight i :=
  (le_mul_of_one_le_left (h.w978070 j).le (by norm_num : (1:ℝ) ≤ 100)).trans (h.tight_room hij)

theorem rate_pos : 0 < K.normRate :=
  div_pos (h.w108856 6) (by norm_num)

theorem rate_le : K.normRate ≤ (K.Q:ℝ)^6 :=
  div_le_self (h.w108856 6).le (by norm_num)

theorem w026634 : 0 < K.w861225 := div_pos h.w705503 (h.w108856 11)
theorem w486559 : (K.Q : ℝ) ^ 11 * K.w861225 = K.J :=
  mul_div_cancel₀ _ (h.w108856 11).ne'
'''),
    ]),
    "M96521": ("f69a58380c8ddb92e51b390ad8520f51d177f0d683757261574f9bd99eb4dfb8", [
        (60, 68, r'''  rw [div_one]
  calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.rankEntropy
'''),
    ]),
    "M97351": ("663b1baca266f6569d33359f2f447a2690cb1384501271d891bb94c0ea1e3e00", [
        (18, 17, r'''  narrow : Fintype.card (w036615 dep) ≤ 22
'''),
        (25, 25, r'''abbrev w480783 : Type := w036615 dep × Fin (K.Q ^ 11 + 1)
'''),
        (29, 29, r'''def w183528 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 11⌉₊ + 1
'''),
        (94, 98, r'''  w370594 : K.w876224 (Z ∘ Sum.inl) (w575901 K dep τ) y₀ (K.rowRadius 11) 100 1
  w595336 : K.w876224 Z (w507064 K dep τ) y₀ (K.rowRadius 11) 100 1
  w377796 : K.w077889 yp ∧ K.w876224 Z (w717301 K dep τ) yp (K.rowRadius 11) 100 1
  w000284 : ∀ ω, K.w876224 (Z ∘ w766202 K dep τ) (w520435 K dep τ ω) (Θ ω) (K.rowRadius 11) 100 1
  w801304 : ∀ ω, K.w876224 Z (w745136 K dep τ ω) (Θ ω) (K.rowRadius 11) 100 1
'''),
        (120, 120, r'''      (K.π / (K.Q : ℝ) ^ 20) (m * (9 * K.rowRadius 11))
'''),
        (127, 127, r'''    (m * (2 * 16 * K.w014017))
'''),
        (142, 142, r'''def logFactor (Q : ℕ) : ℕ := 16 * (19 * (Nat.log 2 Q + 1)) * 79228162514264337593543950336

theorem logFactor_two (Q : ℕ) : 2 ≤ (logFactor Q : ℝ) := by
  exact_mod_cast (show 2 ≤ logFactor Q by unfold logFactor; omega)

theorem logFactor_pos (Q : ℕ) : 0 < (logFactor Q : ℝ) := lt_of_lt_of_le (by norm_num) (logFactor_two Q)

variable {K} in
theorem logFactor_small (h : K.w919035) : 38 * (logFactor K.Q : ℝ) ^ 2 ≤ (K.Q:ℝ) := by
  have hpow (j : ℕ) (hj : 230 ≤ j) : 38 * (16 * (19 * (j + 1)) * 79228162514264337593543950336) ^ 2 ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2 j]
      nlinarith only [ih,hj,Nat.mul_le_mul hj hj]
  unfold logFactor
  have hQ := h.savingQ
  have hlog : 230 ≤ Nat.log 2 K.Q := Nat.le_log_of_pow_le (by decide) (by simpa using hQ)
  exact_mod_cast (hpow _ hlog).trans (Nat.pow_log_le_self 2 (by omega : K.Q ≠ 0))

variable {K} in
theorem logFactor_le (h : K.w919035) : (logFactor K.Q : ℝ) ≤ (K.Q:ℝ) := by
  nlinarith only [logFactor_small h,logFactor_two K.Q]

def w766658 : Prop := Real.log (q : ℕ) * dist Λ v887503.o ≤
    (K.Q : ℝ) ^ 6 * K.w014017 * K.J / logFactor K.Q
'''),
        (147, 147, r'''    -w620020.w680012 d q Λ y ≤ K.tight 10 * K.J * w225675 y.w219048 + K.normRate *
'''),
        (153, 154, r'''    K.w876224 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 33) 10 (K.Q ^ 10) →
    N * (K.w557612 w975828 (G.wt dep s t) - K.tight 9 * K.w014017 * K.J) ≤
'''),
        (163, 165, r'''  ∀ x : A.M.F, K.w876224 F (G.wt dep 0 fun β => ω (G.w036615.v153197 β)) x (K.w717789 33) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (w225675 x.w219048 + K.tight 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * w530770 v.w219048 x.w219048 - K.tight 10 * K.J * w225675 v.w219048 ≤
'''),
        (234, 234, r'''    K.w876224 a.frame (G.wt dep s t) (rep s t) (K.rowRadius 33) 100 1 ∧
'''),
        (236, 236, r'''      K.w557612 a.w683768 (G.wt dep s t) + K.tight 9 * K.w014017 * K.J ∧
'''),
        (238, 238, r'''    w620020.w680012 d a.q a.Λ (rep s t) ≤ 2 * K.tight 9 * K.w014017 * K.J
'''),
    ]),
    "M98575": ("26cf977ade1bd017ee8ff6fc12d407219e078c76abbe07f386ddf6f5f4364ed1", [
        (124, 125, r'''      (K.w717789 33) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1.mono h (h.radius_le 33) le_rfl le_rfl
'''),
        (127, 127, r'''    (fun b => V.rep 0 (Pi.single b 1)) r N (h.w978070 33).le hx hr Finset.univ w755268
'''),
        (131, 131, r'''    have w374197 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.mono h (h.radius_le 33) le_rfl le_rfl |>.v246168 h N
'''),
        (153, 153, r'''    have w560937 : (N : ℝ) * K.w717789 33 = K.w717789 13 := by
'''),
        (156, 156, r''''''),
        (158, 159, r'''    have w558590 : K.w717789 13 ≤ u := h.w216088 (by norm_num)
    have w239270 := mul_le_mul_of_nonneg_left w558590 (h.w108856 15).le
'''),
        (169, 169, r'''      (by linarith [h.w978070 13] : (0 : ℝ) ≤ K.w717789 13 + 1)
'''),
    ]),
    "M98938": ("145e011ce75fafc7d68f1f4e072f57a63e705c7ddc71dfe46b7d2f243b464d87", [
        (75, 75, r'''    (hyp : w300987.w038599 T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q') (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
'''),
        (83, 83, r'''  obtain ⟨hs, -, w374840⟩ := w062109 (K := K) hyp hQ narrow
'''),
    ]),
    "M99090": ("0190834532e19d1dd177fc2f67116294b5d8f6657781f47d4655f24e05f86a0c", [
        (36, 36, r'''      K.J * (2 * K.w717789 33 + 1 + 2 * K.w717789 10) + 2 * K.w717789 4 * K.J ≤
'''),
        (39, 39, r'''  have w264636 := h.w823120 (i := 33) (by decide)
'''),
        (43, 44, r'''  have h₄ := h.w057182 (i := 10) (j := 33) (by norm_num)
  have hsum : 2 * K.w717789 3 + 2 * K.w717789 4 + 5 * K.w717789 10 + 7 * K.w717789 33 ≤
'''),
        (46, 46, r'''    linarith [h.w978070 33]
'''),
        (68, 68, r'''  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1.mono h (h.radius_le 33) le_rfl le_rfl
'''),
        (82, 82, r'''      (mul_nonneg (h.tight_pos 10).le w513829)
    have relax := mul_le_mul_of_nonneg_right (h.tight_le 10) w513829
'''),
        (89, 89, r'''  have hgy : dist (a.move z • y) y ≤ 2 * K.w717789 33 + 1 := by
'''),
        (91, 91, r'''    have hframe : K.w876224 a.frame (G.wt dep 0 c) (a.move z • y) (K.w717789 33) 99 1 := by
'''),
        (93, 93, r'''        (K.w717789 33) 99 1 fun β => Or.inl zero_le).1
'''),
    ]),

}


def adapt(stem: str, source: bytes) -> bytes:
    if stem not in CHANGES:
        return source
    expected, replacements = CHANGES[stem]
    if sha256(source).hexdigest() != expected:
        raise ValueError(f"Unexpected Project 11 version in {stem}")
    lines = source.decode("utf-8").splitlines(keepends=True)
    for first, last, new in reversed(replacements):
        lines[first - 1:last] = [new]
    return "".join(lines).encode("utf-8")
