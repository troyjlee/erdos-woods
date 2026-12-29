import Three.Charts.Order
import Three.Charts.Mapping

/-!
# Balanced deduplicated charts and split-error rule transfer

Rebalances the 16-coordinate box `M`, outer boundary `O`, and pure-join grid expression `a.f.P`
into balanced binary trees with a single shared outer boundary `O_bal`:
- Leaf count of `a.f.P` drops from `82 * m` to `33 * m + 49`.
- Using per-node square-root upper slope `Ψ v (x.eval val) ≤ √(w756867 x) * ε_up` and
  telescoping cancellation of `±Ψ none ((P ⊓ O_shift).eval val)` between `io P O_shift` and
  `-Ψ none target`, the `ε_up` tree-cost multiplier drops from `164 * m` to `66 * m + 1000`
  and the `ε_add` multiplier drops to `33 * m + 600`. The repeated base leaves cost less
  at zero translation. The 32 box leaves together cost at most `8 * ε_low`,
  giving a total lower multiplier of `9 * m + 600`.
- Bounding `|c - γ| ≤ diff_max` separately from `g_max` weights the target reduction error
  `(33 * m + 377) * 4821 * δ_red` by `diff_max`. The body contribution needs only a one-sided estimate
  on its meet with the source, so its repeated leaves cost `δ_red / 500` each.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom OriginBound sites costs)
open w403962.w300987 (w440872 w303583)

section BalancedTrees

def treeCost {α : Type} : w689164 α → ℝ
  | .atom _ => 0
  | .sup x y => treeCost x + treeCost y + Real.sqrt ((w756867 x : ℝ) + w756867 y)
  | .inf x y => treeCost x + treeCost y + Real.sqrt ((w756867 x : ℝ) + w756867 y)

theorem treeCost_nonneg {α : Type} (x : w689164 α) : 0 ≤ treeCost x := by
  induction x with
  | atom _ => simp [treeCost]
  | sup x y ihx ihy | inf x y ihx ihy =>
    simp only [treeCost]
    linarith [Real.sqrt_nonneg ((w756867 x : ℝ) + w756867 y)]

def isSupOnly {α : Type} : w689164 α → Bool
  | .atom _ => true
  | .sup x y => isSupOnly x && isSupOnly y
  | .inf _ _ => false

theorem isSupOnly_map {α β : Type} (f : α → β) (x : w689164 α) :
    isSupOnly (x.map f) = isSupOnly x := by
  induction x with
  | atom _ => rfl
  | sup x y ihx ihy =>
    change (isSupOnly (x.map f) && isSupOnly (y.map f)) = (isSupOnly x && isSupOnly y)
    rw [ihx, ihy]
  | inf _ _ _ _ => rfl

theorem isSupOnly_v350108 {α : Type} (x : w689164 α) (l : List (w689164 α))
    (hx : isSupOnly x = true) (hl : ∀ y ∈ l, isSupOnly y = true) :
    isSupOnly (.v350108 x l) = true := by
  induction l with
  | nil => exact hx
  | cons b l ih =>
    change (isSupOnly b && isSupOnly (.v350108 x l)) = true
    rw [hl b List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    rfl

def supLeaves {α : Type} : w689164 α → List α
  | .atom a => [a]
  | .sup x y => supLeaves x ++ supLeaves y
  | .inf x y => supLeaves x ++ supLeaves y

theorem supLeaves_ne_nil {α : Type} (x : w689164 α) : supLeaves x ≠ [] := by
  induction x with
  | atom _ => simp [supLeaves]
  | sup x _ ih _ | inf x _ ih _ =>
    simp [supLeaves, ih]

theorem supLeaves_length {α : Type} (x : w689164 α) : (supLeaves x).length = w756867 x := by
  induction x with
  | atom _ => rfl
  | sup x y ihx ihy | inf x y ihx ihy =>
    simp only [supLeaves, List.length_append, ihx, ihy]
    rfl

theorem mem_supLeaves_v783589 {α : Type} {P : α → Prop} (x : w689164 α) :
    x.v783589 P ↔ ∀ a ∈ supLeaves x, P a := by
  induction x with
  | atom a => simp [supLeaves, w689164.v783589]
  | sup x y ihx ihy | inf x y ihx ihy =>
    change (x.v783589 P ∧ y.v783589 P) ↔ _
    simp only [supLeaves, List.mem_append, ihx, ihy]
    exact ⟨fun ⟨h1, h2⟩ a ha => ha.elim (h1 a) (h2 a),
      fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩⟩

def foldSup {α : Type} (d : w689164 α) : List (w689164 α) → w689164 α
  | [] => d
  | [x] => x
  | x :: y :: rest => x ⊔ foldSup d (y :: rest)

def foldInf {α : Type} (d : w689164 α) : List (w689164 α) → w689164 α
  | [] => d
  | [x] => x
  | x :: y :: rest => x ⊓ foldInf d (y :: rest)

theorem foldSup_snoc_eq {α : Type} (d x₀ : w689164 α) (rest : List (w689164 α)) :
    foldSup d (rest ++ [x₀]) = .v350108 x₀ rest := by
  induction rest with
  | nil => rfl
  | cons b rest ih =>
    cases rest with
    | nil => rfl
    | cons c rest' =>
      change b ⊔ foldSup d ((c :: rest') ++ [x₀]) = b ⊔ .v350108 x₀ (c :: rest')
      rw [ih]

theorem foldInf_snoc_eq {α : Type} (d x₀ : w689164 α) (rest : List (w689164 α)) :
    foldInf d (rest ++ [x₀]) = .v978533 x₀ rest := by
  induction rest with
  | nil => rfl
  | cons b rest ih =>
    cases rest with
    | nil => rfl
    | cons c rest' =>
      change b ⊓ foldInf d ((c :: rest') ++ [x₀]) = b ⊓ .v978533 x₀ (c :: rest')
      rw [ih]

theorem foldSup_append_eval {α V : Type} [Lattice V] (φ : α → V) (d : w689164 α)
    {l₁ l₂ : List (w689164 α)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    (foldSup d (l₁ ++ l₂)).eval φ = (foldSup d l₁).eval φ ⊔ (foldSup d l₂).eval φ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons y ys => rfl
    | cons z zs =>
      have hne : z :: zs ++ l₂ ≠ [] := by simp
      cases hzs : z :: zs ++ l₂ with
      | nil => exact absurd hzs hne
      | cons w ws =>
        have heq : (foldSup d (x :: (z :: zs ++ l₂))).eval φ =
            x.eval φ ⊔ (foldSup d (z :: zs ++ l₂)).eval φ := by
          rw [hzs]; rfl
        rw [List.cons_append, heq, ih (by simp)]
        change _ = (x.eval φ ⊔ (foldSup d (z :: zs)).eval φ) ⊔ _
        rw [sup_assoc]

theorem foldInf_append_eval {α V : Type} [Lattice V] (φ : α → V) (d : w689164 α)
    {l₁ l₂ : List (w689164 α)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    (foldInf d (l₁ ++ l₂)).eval φ = (foldInf d l₁).eval φ ⊓ (foldInf d l₂).eval φ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons y ys => rfl
    | cons z zs =>
      have hne : z :: zs ++ l₂ ≠ [] := by simp
      cases hzs : z :: zs ++ l₂ with
      | nil => exact absurd hzs hne
      | cons w ws =>
        have heq : (foldInf d (x :: (z :: zs ++ l₂))).eval φ =
            x.eval φ ⊓ (foldInf d (z :: zs ++ l₂)).eval φ := by
          rw [hzs]; rfl
        rw [List.cons_append, heq, ih (by simp)]
        change _ = (x.eval φ ⊓ (foldInf d (z :: zs)).eval φ) ⊓ _
        rw [inf_assoc]

def balSupAux {α : Type} : ℕ → w689164 α → List (w689164 α) → w689164 α
  | _, d, [] => d
  | _, _, [x] => x
  | 0, d, x :: y :: rest => foldSup d (x :: y :: rest)
  | fuel + 1, d, x :: y :: rest =>
    let l := x :: y :: rest
    let m := l.length / 2
    balSupAux fuel d (l.take m) ⊔ balSupAux fuel d (l.drop m)

def balSup {α : Type} (d : w689164 α) (l : List (w689164 α)) : w689164 α :=
  balSupAux l.length d l

def balInfAux {α : Type} : ℕ → w689164 α → List (w689164 α) → w689164 α
  | _, d, [] => d
  | _, _, [x] => x
  | 0, d, x :: y :: rest => foldInf d (x :: y :: rest)
  | fuel + 1, d, x :: y :: rest =>
    let l := x :: y :: rest
    let m := l.length / 2
    balInfAux fuel d (l.take m) ⊓ balInfAux fuel d (l.drop m)

def balInf {α : Type} (d : w689164 α) (l : List (w689164 α)) : w689164 α :=
  balInfAux l.length d l

theorem balSupAux_eval {α V : Type} [Lattice V] (φ : α → V) (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ []) :
    (balSupAux fuel d l).eval φ = (foldSup d l).eval φ := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · rfl
    · rfl
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · rfl
    · set l' := x :: y :: rest
      set m := l'.length / 2
      have hlen : 2 ≤ l'.length := by simp [l']
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < l'.length := by omega
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      change (balSupAux fuel d (l'.take m)).eval φ ⊔ (balSupAux fuel d (l'.drop m)).eval φ =
        (foldSup d l').eval φ
      rw [ih ht_ne, ih hd_ne, ← foldSup_append_eval φ d ht_ne hd_ne, List.take_append_drop]

theorem balInfAux_eval {α V : Type} [Lattice V] (φ : α → V) (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ []) :
    (balInfAux fuel d l).eval φ = (foldInf d l).eval φ := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · rfl
    · rfl
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · rfl
    · set l' := x :: y :: rest
      set m := l'.length / 2
      have hlen : 2 ≤ l'.length := by simp [l']
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < l'.length := by omega
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      change (balInfAux fuel d (l'.take m)).eval φ ⊓ (balInfAux fuel d (l'.drop m)).eval φ =
        (foldInf d l').eval φ
      rw [ih ht_ne, ih hd_ne, ← foldInf_append_eval φ d ht_ne hd_ne, List.take_append_drop]

theorem foldSup_v783589 {α : Type} {P : α → Prop} (d : w689164 α) :
    ∀ {l : List (w689164 α)}, l ≠ [] → (∀ e ∈ l, e.v783589 P) → (foldSup d l).v783589 P
  | [], h, _ => absurd rfl h
  | [x], _, hx => hx x List.mem_cons_self
  | x :: y :: rest, _, hx =>
    ⟨hx x List.mem_cons_self,
      foldSup_v783589 d (by simp) (fun e he => hx e (List.mem_cons_of_mem _ he))⟩

theorem foldInf_v783589 {α : Type} {P : α → Prop} (d : w689164 α) :
    ∀ {l : List (w689164 α)}, l ≠ [] → (∀ e ∈ l, e.v783589 P) → (foldInf d l).v783589 P
  | [], h, _ => absurd rfl h
  | [x], _, hx => hx x List.mem_cons_self
  | x :: y :: rest, _, hx =>
    ⟨hx x List.mem_cons_self,
      foldInf_v783589 d (by simp) (fun e he => hx e (List.mem_cons_of_mem _ he))⟩

theorem balSupAux_v783589 {α : Type} {P : α → Prop} (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ []) (hP : ∀ e ∈ l, e.v783589 P) :
    (balSupAux fuel d l).v783589 P := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · exact hP x List.mem_cons_self
    · exact foldSup_v783589 d hl hP
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · exact hP x List.mem_cons_self
    · set l' := x :: y :: rest
      set m := l'.length / 2
      have hlen : 2 ≤ l'.length := by simp [l']
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      exact ⟨ih ht_ne (fun e he => hP e (List.mem_of_mem_take he)),
        ih hd_ne (fun e he => hP e (List.mem_of_mem_drop he))⟩

theorem balInfAux_v783589 {α : Type} {P : α → Prop} (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ []) (hP : ∀ e ∈ l, e.v783589 P) :
    (balInfAux fuel d l).v783589 P := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · exact hP x List.mem_cons_self
    · exact foldInf_v783589 d hl hP
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · exact hP x List.mem_cons_self
    · set l' := x :: y :: rest
      set m := l'.length / 2
      have hlen : 2 ≤ l'.length := by simp [l']
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      exact ⟨ih ht_ne (fun e he => hP e (List.mem_of_mem_take he)),
        ih hd_ne (fun e he => hP e (List.mem_of_mem_drop he))⟩

private lemma bal_sqrt_step {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (hn : 2 ≤ n) :
    let m := n / 2
    Real.sqrt (c * n) ≤
      127 / 50 * Real.sqrt c * (Real.sqrt m + Real.sqrt (n - m : ℕ) - Real.sqrt n) := by
  intro m
  have hm1 : 1 ≤ m := by omega
  have hparity : n = 2 * m ∨ n = 2 * m + 1 := by omega
  rcases hparity with hpar | hpar
  · have hnm : n - m = m := by omega
    rw [hnm, hpar, Nat.cast_mul, Nat.cast_ofNat]
    have hsq2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt m :=
      Real.sqrt_mul zero_le_two (m : ℝ)
    have hsqc : Real.sqrt (c * (2 * (m : ℝ))) = Real.sqrt c * (Real.sqrt 2 * Real.sqrt m) := by
      rw [Real.sqrt_mul hc, hsq2]
    rw [hsqc, hsq2]
    have hnum : Real.sqrt 2 ≤ 127 / 50 * (2 - Real.sqrt 2) := by
      suffices h177 : 177 / 50 * Real.sqrt 2 ≤ 254 / 50 by linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 254 / 50)]
      have hlhs : 177 / 50 * Real.sqrt 2 = Real.sqrt ((177 / 50) ^ 2 * 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hlhs]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hprod : 0 ≤ Real.sqrt c * Real.sqrt m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnum hprod]
  · have hnm : n - m = m + 1 := by omega
    have hx1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [hnm, hpar]
    push_cast
    rw [Real.sqrt_mul hc]
    set x : ℝ := (m : ℝ)
    have hodd : 177 * Real.sqrt (2 * x + 1) ≤ 127 * (Real.sqrt x + Real.sqrt (x + 1)) := by
      have h1 : (15200 * (2 * x + 1)) ^ 2 ≤
          (32258 * (Real.sqrt x * Real.sqrt (x + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        nlinarith
      have h2 : 15200 * (2 * x + 1) ≤ 32258 * (Real.sqrt x * Real.sqrt (x + 1)) :=
        (sq_le_sq₀ (by linarith) (by positivity)).1 h1
      have h3 : (177 * Real.sqrt (2 * x + 1)) ^ 2 ≤
          (127 * (Real.sqrt x + Real.sqrt (x + 1))) ^ 2 := by
        have s1 := Real.sq_sqrt (show 0 ≤ 2 * x + 1 by linarith)
        have s2 := Real.sq_sqrt (show 0 ≤ x by linarith)
        have s3 := Real.sq_sqrt (show 0 ≤ x + 1 by linarith)
        nlinarith [h2, s1, s2, s3]
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 h3
    have hodd' : Real.sqrt (2 * x + 1) ≤
        127 / 50 * (Real.sqrt x + Real.sqrt (x + 1) - Real.sqrt (2 * x + 1)) := by
      linarith
    exact (mul_le_mul_of_nonneg_left hodd' (Real.sqrt_nonneg c)).trans_eq (by ring)

theorem balSupAux_count_cost {α : Type} (c : ℕ) (t₀ : ℝ) (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ []) (hfuel : l.length ≤ fuel + 1)
    (he : ∀ e ∈ l, w756867 e = c ∧ treeCost e ≤ t₀) :
    w756867 (balSupAux fuel d l) = c * l.length ∧
      treeCost (balSupAux fuel d l) ≤
        (t₀ + 127 / 50 * Real.sqrt c) * l.length -
          127 / 50 * Real.sqrt c * Real.sqrt l.length := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · obtain ⟨hw, ht⟩ := he x List.mem_cons_self
      simp only [balSupAux, List.length_singleton, Nat.mul_one, Nat.cast_one, Real.sqrt_one]
      exact ⟨hw, by linarith⟩
    · simp at hfuel
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · obtain ⟨hw, ht⟩ := he x List.mem_cons_self
      simp only [balSupAux, List.length_singleton, Nat.mul_one, Nat.cast_one, Real.sqrt_one]
      exact ⟨hw, by linarith⟩
    · set l' := x :: y :: rest
      set n := l'.length
      set m := n / 2
      have hn2 : 2 ≤ n := by simp [n, l']
      have hm_le : m ≤ n := Nat.div_le_self n 2
      have hlen_t : (l'.take m).length = m := List.length_take_of_le hm_le
      have hlen_d : (l'.drop m).length = n - m := List.length_drop
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; rw [hlen_t] at this; simp at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; rw [hlen_d] at this; simp at this; omega
      have ht_fuel : (l'.take m).length ≤ fuel + 1 := by rw [hlen_t]; omega
      have hd_fuel : (l'.drop m).length ≤ fuel + 1 := by rw [hlen_d]; omega
      obtain ⟨wt, ct⟩ := ih ht_ne ht_fuel (fun e h => he e (List.mem_of_mem_take h))
      obtain ⟨wd, cd⟩ := ih hd_ne hd_fuel (fun e h => he e (List.mem_of_mem_drop h))
      rw [hlen_t] at wt ct
      rw [hlen_d] at wd cd
      refine ⟨?_, ?_⟩
      · change w756867 (balSupAux fuel d (l'.take m)) + w756867 (balSupAux fuel d (l'.drop m)) =
          c * n
        rw [wt, wd, ← Nat.mul_add, Nat.add_sub_of_le hm_le]
      · change treeCost (balSupAux fuel d (l'.take m)) + treeCost (balSupAux fuel d (l'.drop m)) +
            Real.sqrt ((w756867 (balSupAux fuel d (l'.take m)) : ℝ) +
              w756867 (balSupAux fuel d (l'.drop m))) ≤ _
        rw [wt, wd]
        have hsum_n : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hm_le
        have hrad_eq : ((c * m : ℕ) : ℝ) + ((c * (n - m) : ℕ) : ℝ) = (c : ℝ) * n := by
          push_cast; nlinarith [hsum_n]
        rw [hrad_eq]
        have hlin_eq : (t₀ + 127 / 50 * Real.sqrt c) * (m : ℝ) +
            (t₀ + 127 / 50 * Real.sqrt c) * ((n - m : ℕ) : ℝ) =
            (t₀ + 127 / 50 * Real.sqrt c) * (n : ℝ) := by
          rw [← mul_add, hsum_n]
        have hstep := bal_sqrt_step (Nat.cast_nonneg c) n hn2
        dsimp only at hstep
        linarith

theorem balSup_count_cost {α : Type} (c : ℕ) (t₀ : ℝ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ [])
    (he : ∀ e ∈ l, w756867 e = c ∧ treeCost e ≤ t₀) :
    w756867 (balSup d l) = c * l.length ∧
      treeCost (balSup d l) ≤
        (t₀ + 127 / 50 * Real.sqrt c) * l.length -
          127 / 50 * Real.sqrt c * Real.sqrt l.length :=
  balSupAux_count_cost c t₀ l.length d hl (Nat.le_succ _) he

theorem balInfAux_double {α : Type} (w : ℕ) (t₀ : ℝ) (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} {k : ℕ} (hk : 1 ≤ k) (hlen : l.length = 2 * k)
    (_hfuel : k ≤ fuel)
    (h1 : w756867 (balInfAux fuel d (l.take k)) = w ∧
      treeCost (balInfAux fuel d (l.take k)) ≤ t₀)
    (h2 : w756867 (balInfAux fuel d (l.drop k)) = w ∧
      treeCost (balInfAux fuel d (l.drop k)) ≤ t₀) :
    w756867 (balInfAux (fuel + 1) d l) = 2 * w ∧
      treeCost (balInfAux (fuel + 1) d l) ≤ 2 * t₀ + Real.sqrt (2 * (w : ℝ)) := by
  rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  · have hm : (x :: y :: rest).length / 2 = k := by omega
    change w756867 (balInfAux fuel d ((x :: y :: rest).take ((x :: y :: rest).length / 2))) +
        w756867 (balInfAux fuel d ((x :: y :: rest).drop ((x :: y :: rest).length / 2))) = 2 * w ∧
      treeCost (balInfAux fuel d ((x :: y :: rest).take ((x :: y :: rest).length / 2))) +
        treeCost (balInfAux fuel d ((x :: y :: rest).drop ((x :: y :: rest).length / 2))) +
        Real.sqrt ((w756867 (balInfAux fuel d
          ((x :: y :: rest).take ((x :: y :: rest).length / 2))) : ℝ) +
          w756867 (balInfAux fuel d
            ((x :: y :: rest).drop ((x :: y :: rest).length / 2)))) ≤ _
    rw [hm, h1.1, h2.1, show (w : ℝ) + w = 2 * (w : ℝ) by ring]
    exact ⟨by omega, by linarith [h1.2, h2.2]⟩

theorem balInf_len16_pair {α : Type} (d : w689164 α) {l : List (w689164 α)}
    (hlen : l.length = 16)
    (he : ∀ e ∈ l, w756867 e = 2 ∧ treeCost e ≤ Real.sqrt 2) :
    w756867 (balInf d l) = 32 ∧ treeCost (balInf d l) ≤ 318 / 5 := by
  have step1 : ∀ {s : List (w689164 α)} {f : ℕ}, s.length = 1 →
      (∀ e ∈ s, w756867 e = 2 ∧ treeCost e ≤ Real.sqrt 2) →
      w756867 (balInfAux f d s) = 2 ∧ treeCost (balInfAux f d s) ≤ Real.sqrt 2 := by
    intro s f hs hse
    rcases s with _ | ⟨x, _ | _⟩
    · simp at hs
    · cases f <;> exact hse x List.mem_cons_self
    · simp at hs
  have step2 : ∀ {s : List (w689164 α)} {f : ℕ}, s.length = 2 → 1 ≤ f →
      (∀ e ∈ s, w756867 e = 2 ∧ treeCost e ≤ Real.sqrt 2) →
      w756867 (balInfAux (f + 1) d s) = 4 ∧
        treeCost (balInfAux (f + 1) d s) ≤ 2 * Real.sqrt 2 + 2 := by
    intro s f hs hf hse
    have h := balInfAux_double 2 (Real.sqrt 2) f d (k := 1) le_rfl hs hf
      (step1 (by simp [hs]) (fun e h => hse e (List.mem_of_mem_take h)))
      (step1 (by simp [hs]) (fun e h => hse e (List.mem_of_mem_drop h)))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [show (2 : ℝ) * (2 : ℕ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have step4 : ∀ {s : List (w689164 α)} {f : ℕ}, s.length = 4 → 2 ≤ f →
      (∀ e ∈ s, w756867 e = 2 ∧ treeCost e ≤ Real.sqrt 2) →
      w756867 (balInfAux (f + 2) d s) = 8 ∧
        treeCost (balInfAux (f + 2) d s) ≤ 6 * Real.sqrt 2 + 4 := by
    intro s f hs hf hse
    have h := balInfAux_double 4 (2 * Real.sqrt 2 + 2) (f + 1) d (k := 2) (by decide) hs (by omega)
      (step2 (by simp [hs]) (by omega) (fun e h => hse e (List.mem_of_mem_take h)))
      (step2 (by simp [hs]) (by omega) (fun e h => hse e (List.mem_of_mem_drop h)))
    refine ⟨h.1, h.2.trans ?_⟩
    have h8 : Real.sqrt (2 * (4 : ℝ)) = 2 * Real.sqrt 2 := by
      rw [show (2 : ℝ) * 4 = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    push_cast at h ⊢
    linarith
  have step8 : ∀ {s : List (w689164 α)} {f : ℕ}, s.length = 8 → 4 ≤ f →
      (∀ e ∈ s, w756867 e = 2 ∧ treeCost e ≤ Real.sqrt 2) →
      w756867 (balInfAux (f + 3) d s) = 16 ∧
        treeCost (balInfAux (f + 3) d s) ≤ 12 * Real.sqrt 2 + 12 := by
    intro s f hs hf hse
    have h := balInfAux_double 8 (6 * Real.sqrt 2 + 4) (f + 2) d (k := 4) (by decide) hs (by omega)
      (step4 (by simp [hs]) (by omega) (fun e h => hse e (List.mem_of_mem_take h)))
      (step4 (by simp [hs]) (by omega) (fun e h => hse e (List.mem_of_mem_drop h)))
    refine ⟨h.1, h.2.trans ?_⟩
    have h16 : Real.sqrt (2 * (8 : ℝ)) = 4 := by
      rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast at h ⊢
    linarith
  unfold balInf
  rw [hlen]
  have h16 := balInfAux_double 16 (12 * Real.sqrt 2 + 12) (12 + 3) d (k := 8) (by decide)
    hlen (by decide)
    (step8 (by simp [hlen]) (by decide) (fun e h => he e (List.mem_of_mem_take h)))
    (step8 (by simp [hlen]) (by decide) (fun e h => he e (List.mem_of_mem_drop h)))
  refine ⟨h16.1, h16.2.trans ?_⟩
  have h32 : Real.sqrt (2 * ((16 : ℕ) : ℝ)) = 4 * Real.sqrt 2 := by
    push_cast
    rw [show (2 : ℝ) * 16 = 4 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq2 : 28 * Real.sqrt 2 ≤ 198 / 5 := by
    have : 28 * Real.sqrt 2 = Real.sqrt (28 ^ 2 * 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [this, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 198 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [h32]
  linarith

/-- Total contribution of the leaves, preserving multiplicities. -/
def leafMass {α : Type} (φ : α → ℝ) (x : w689164 α) : ℝ :=
  ((supLeaves x).map φ).sum

theorem leafMass_atom {α : Type} (φ : α → ℝ) (a : α) :
    leafMass φ (.atom a) = φ a := by simp [leafMass, supLeaves]

theorem leafMass_sup {α : Type} (φ : α → ℝ) (x y : w689164 α) :
    leafMass φ (x ⊔ y) = leafMass φ x + leafMass φ y := by
  change leafMass φ (.sup x y) = _
  simp [leafMass, supLeaves]

theorem leafMass_foldSup {α : Type} (φ : α → ℝ) (d : w689164 α) :
    ∀ {l : List (w689164 α)}, l ≠ [] → leafMass φ (foldSup d l) = (l.map (leafMass φ)).sum
  | [], h => absurd rfl h
  | [_], _ => by simp [foldSup]
  | x :: y :: rest, _ => by
    rw [foldSup, leafMass_sup, leafMass_foldSup φ d (by simp)]
    simp

theorem leafMass_balSupAux {α : Type} (φ : α → ℝ) (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ []) :
    leafMass φ (balSupAux fuel d l) = (l.map (leafMass φ)).sum := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · simp [balSupAux]
    · exact leafMass_foldSup φ d hl
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · simp [balSupAux]
    · set l' := x :: y :: rest
      set m := l'.length / 2
      have hlen : 2 ≤ l'.length := by simp [l']
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < l'.length := by omega
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      change leafMass φ (balSupAux fuel d (l'.take m) ⊔ balSupAux fuel d (l'.drop m)) =
        (l'.map (leafMass φ)).sum
      rw [leafMass_sup, ih ht_ne, ih hd_ne, ← List.sum_append, ← List.map_append,
        List.take_append_drop]

theorem leafMass_inf {α : Type} (φ : α → ℝ) (x y : w689164 α) :
    leafMass φ (x ⊓ y) = leafMass φ x + leafMass φ y := by
  change leafMass φ (.inf x y) = _
  simp [leafMass, supLeaves]

theorem leafMass_foldInf {α : Type} (φ : α → ℝ) (d : w689164 α) :
    ∀ {l : List (w689164 α)}, l ≠ [] → leafMass φ (foldInf d l) = (l.map (leafMass φ)).sum
  | [], h => absurd rfl h
  | [_], _ => by simp [foldInf]
  | x :: y :: rest, _ => by
    rw [foldInf, leafMass_inf, leafMass_foldInf φ d (by simp)]
    simp

theorem leafMass_balInfAux {α : Type} (φ : α → ℝ) (fuel : ℕ) (d : w689164 α)
    {l : List (w689164 α)} (hl : l ≠ []) :
    leafMass φ (balInfAux fuel d l) = (l.map (leafMass φ)).sum := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · simp [balInfAux]
    · exact leafMass_foldInf φ d hl
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · simp [balInfAux]
    · set l' := x :: y :: rest
      set m := l'.length / 2
      have hlen : 2 ≤ l'.length := by simp [l']
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < l'.length := by omega
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      change leafMass φ (balInfAux fuel d (l'.take m) ⊓ balInfAux fuel d (l'.drop m)) =
        (l'.map (leafMass φ)).sum
      rw [leafMass_inf, ih ht_ne, ih hd_ne, ← List.sum_append, ← List.map_append,
        List.take_append_drop]

end BalancedTrees

section DeduplicatedCharts

def M_bal {ι V : Type} [Fintype ι] [DecidableEq ι] [Zero V] (dep : ι → ℕ) (s : w816080) :
    w689164 (G.v995607 dep V) :=
  match (Finset.univ : Finset (G.w036615 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | b :: rest =>
    balInf (.atom ⟨0, 0, 0, s.A⟩)
      ((rest.map (G.w816080.w142726 dep s)) ++ [G.w816080.w142726 dep s b])

theorem leafMass_M_bal {T : w673368} (s : w816080) (φ : Atom T → ℝ)
    (hc : Fintype.card (G.w036615 T.dep) = 16) :
    leafMass φ (M_bal T.dep s) =
      ∑ β : G.w036615 T.dep, (φ (G.w816080.w907786 T.dep β s.A) + φ ⟨0, 0, Pi.single β 1, 0⟩) := by
  have hl := Finset.length_toList (Finset.univ : Finset (G.w036615 T.dep))
  rw [Finset.card_univ, hc] at hl
  have hlist := List.sum_toFinset
    (fun β : G.w036615 T.dep => φ (G.w816080.w907786 T.dep β s.A) + φ ⟨0, 0, Pi.single β 1, 0⟩)
    (Finset.nodup_toList Finset.univ)
  rw [Finset.toList_toFinset] at hlist
  rw [hlist]
  unfold M_bal
  split
  · next e => simp [e] at hl
  · next β rest e =>
    rw [e, balInf, leafMass_balInfAux _ _ _ (by simp)]
    simp [G.w816080.w142726, leafMass_inf, leafMass_atom, Function.comp_def, add_comm]

def O_bal {ι V : Type} [Fintype ι] [DecidableEq ι] [Zero V] (dep : ι → ℕ) (s : Scale) :
    w689164 (G.v995607 dep V) :=
  M_bal dep s.base ⊓
    balSup (.atom (G.w816080.v036057 dep s.base 1 1))
      ((((Finset.univ : Finset (G.w036615 dep)).toList.map fun β =>
        .atom (G.w816080.w907786 dep β (s.base.A + s.δ * s.base.N))) ++
        [.atom (G.w816080.v036057 dep s.base 1 1)]))

def atomInner (T : w673368) (s : Scale) (b : Bool) : w667447 T.ι T.V → Atom T
  | .t z U θ => G.w816080.w305471 T.dep s.base ((z, b) : w541061.w300491 T) U θ
  | .c ω γ => G.w816080.v036057 T.dep s.base ω γ

def expandSingleBal (T : w673368) (s : Scale) (b : Bool) (a : w667447 T.ι T.V) :
    w689164 (Atom T) :=
  (M_bal T.dep s.base ⊓ .atom (atomInner T s b a)) ⊔ O_bal T.dep s

def expandSupDedup (T : w673368) (s : Scale) (b : Bool) (x : Expr T) :
    w689164 (Atom T) :=
  balSup (.atom ⟨0, 0, 0, s.base.A⟩)
    ((supLeaves x).map fun a => M_bal T.dep s.base ⊓ .atom (atomInner T s b a)) ⊔
  O_bal T.dep s

def expandBal (T : w673368) (s : Scale) (b : Bool) : Expr T → w689164 (Atom T)
  | .atom a => expandSingleBal T s b a
  | .sup x y =>
    if isSupOnly (.sup x y) then expandSupDedup T s b (.sup x y)
    else expandBal T s b x ⊔ expandBal T s b y
  | .inf x y => expandBal T s b x ⊓ expandBal T s b y

theorem expandBal_eq_supDedup {T : w673368} (s : Scale) (b : Bool) {x : Expr T}
    (hx : isSupOnly x = true) :
    expandBal T s b x = expandSupDedup T s b x := by
  cases x with
  | atom a => rfl
  | sup u v => simp [expandBal, hx]
  | inf _ _ => simp [isSupOnly] at hx

theorem M_bal_eval {ι V W : Type} [Fintype ι] [DecidableEq ι] [Zero V] [Lattice W]
    (dep : ι → ℕ) (s : w816080) (φ : G.v995607 dep V → W) :
    (M_bal dep s).eval φ = (G.w816080.M dep s).eval φ := by
  unfold M_bal G.w816080.M
  generalize (Finset.univ : Finset (G.w036615 dep)).toList = l
  cases l with
  | nil => rfl
  | cons b rest =>
    dsimp only
    rw [balInf, balInfAux_eval φ _ _ (by simp), foldInf_snoc_eq]

theorem O_bal_eval {ι V W : Type} [Fintype ι] [DecidableEq ι] [Zero V] [Lattice W]
    (dep : ι → ℕ) (s : Scale) (φ : G.v995607 dep V → W) :
    (O_bal dep s).eval φ = (Scale.v129527 dep s).eval φ := by
  unfold O_bal Scale.v129527
  change (M_bal dep s.base).eval φ ⊓ (balSup _ _).eval φ =
    (G.w816080.M dep s.base).eval φ ⊓ _
  rw [M_bal_eval, balSup, balSupAux_eval φ _ _ (by simp), foldSup_snoc_eq]

theorem expandSingleBal_eval {T : w673368} {W : Type} [Lattice W] (s : Scale) (b : Bool)
    (a : w667447 T.ι T.V) (φ : Atom T → W) :
    (expandSingleBal T s b a).eval φ = (expand T s b (.atom a)).eval φ := by
  cases a <;>
    exact congrArg₂ (· ⊔ ·)
      (congrArg₂ (· ⊓ ·) (M_bal_eval T.dep s.base φ) rfl) (O_bal_eval T.dep s φ)

theorem expandSupDedup_eval {T : w673368} {W : Type} [Lattice W] (s : Scale) (b : Bool)
    {x : Expr T} (hx : isSupOnly x = true) (φ : Atom T → W) :
    (expandSupDedup T s b x).eval φ = (expand T s b x).eval φ := by
  induction x with
  | atom a => exact expandSingleBal_eval s b a φ
  | sup u v ihu ihv =>
    simp only [isSupOnly, Bool.and_eq_true] at hx
    let f := fun a : w667447 T.ι T.V => M_bal T.dep s.base ⊓ .atom (atomInner T s b a)
    have hu_ne : (supLeaves u).map f ≠ [] := by simp [supLeaves_ne_nil]
    have hv_ne : (supLeaves v).map f ≠ [] := by simp [supLeaves_ne_nil]
    have huv_ne : (supLeaves (u ⊔ v)).map f ≠ [] := by simp [supLeaves_ne_nil]
    change (balSup _ ((supLeaves (u ⊔ v)).map f)).eval φ ⊔ (O_bal T.dep s).eval φ =
      (expand T s b u).eval φ ⊔ (expand T s b v).eval φ
    rw [balSup, balSupAux_eval φ _ _ huv_ne]
    change (foldSup _ ((supLeaves u ++ supLeaves v).map f)).eval φ ⊔ _ = _
    rw [List.map_append, foldSup_append_eval φ _ hu_ne hv_ne,
      ← balSupAux_eval φ ((supLeaves u).map f).length _ hu_ne,
      ← balSupAux_eval φ ((supLeaves v).map f).length _ hv_ne,
      ← balSup, ← balSup, ← ihu hx.1, ← ihv hx.2]
    set A := (balSup (.atom ⟨0, 0, 0, s.base.A⟩) ((supLeaves u).map f)).eval φ
    set B := (balSup (.atom ⟨0, 0, 0, s.base.A⟩) ((supLeaves v).map f)).eval φ
    set O := (O_bal T.dep s).eval φ
    change (A ⊔ B) ⊔ O = (A ⊔ O) ⊔ (B ⊔ O)
    calc (A ⊔ B) ⊔ O = (A ⊔ B) ⊔ (O ⊔ O) := by rw [sup_idem]
      _ = A ⊔ (B ⊔ (O ⊔ O)) := by rw [sup_assoc]
      _ = A ⊔ ((B ⊔ O) ⊔ O) := by rw [← sup_assoc B O O]
      _ = A ⊔ (O ⊔ (B ⊔ O)) := by rw [sup_comm (B ⊔ O) O]
      _ = (A ⊔ O) ⊔ (B ⊔ O) := by rw [← sup_assoc]
  | inf _ _ _ _ => simp [isSupOnly] at hx

theorem eval_expandBal {T : w673368} {W : Type} [Lattice W] (s : Scale) (b : Bool)
    (x : Expr T) (φ : Atom T → W) :
    (expandBal T s b x).eval φ = (expand T s b x).eval φ := by
  induction x with
  | atom a => exact expandSingleBal_eval s b a φ
  | sup u v ihu ihv =>
    dsimp only [expandBal]
    split_ifs with h
    · exact expandSupDedup_eval s b h φ
    · exact congrArg₂ (· ⊔ ·) ihu ihv
  | inf u v ihu ihv => exact congrArg₂ (· ⊓ ·) ihu ihv

theorem eval_map_comp {α β V : Type} [Lattice V] (g : α → β) (φ : β → V) (x : w689164 α) :
    (x.map g).eval φ = x.eval (φ ∘ g) := by
  induction x with
  | atom _ => rfl
  | sup _ _ ih1 ih2 => exact congrArg₂ (· ⊔ ·) ih1 ih2
  | inf _ _ ih1 ih2 => exact congrArg₂ (· ⊓ ·) ih1 ih2

theorem M_bal_v783589 {ι V : Type} [Fintype ι] [DecidableEq ι] [Zero V]
    {dep : ι → ℕ} {P : G.v995607 dep V → Prop} {s : w816080}
    (h : (G.w816080.M dep s : w689164 (G.v995607 dep V)).v783589 P) :
    (M_bal dep s).v783589 P := by
  unfold M_bal G.w816080.M at *
  generalize (Finset.univ : Finset (G.w036615 dep)).toList = l at h ⊢
  cases l with
  | nil => exact h
  | cons b rest =>
    dsimp only at h ⊢
    have v978533_ok : ∀ {x₀ : w689164 (G.v995607 dep V)}
        {xs : List (w689164 (G.v995607 dep V))},
        (x₀.v978533 xs).v783589 P → x₀.v783589 P ∧ ∀ y ∈ xs, y.v783589 P := by
      intro x₀ xs hxs
      induction xs with
      | nil => exact ⟨hxs, fun _ hy => absurd hy List.not_mem_nil⟩
      | cons c xs ih =>
        obtain ⟨hc, hrest⟩ := hxs
        exact ⟨(ih hrest).1, fun y hy =>
          (List.mem_cons.mp hy).elim (fun e => e ▸ hc) ((ih hrest).2 y)⟩
    obtain ⟨hb, hrest⟩ := v978533_ok h
    refine balInfAux_v783589 _ _ (by simp) fun e he => ?_
    rw [List.mem_append, List.mem_singleton] at he
    exact he.elim (fun hm => hrest e hm) (fun h0 => h0 ▸ hb)

theorem O_bal_v783589 {T : w673368} {s : Scale} {k : ℕ} (hb : Bounded T s.base k)
    (hd : s.δ ≤ 1) (v : Option T.V) :
    (O_bal T.dep s : w689164 (Atom T)).v783589 (Regular T k v) := by
  have ho := outer hb hd v
  obtain ⟨hM, hsup⟩ := ho
  obtain ⟨hc, hlist⟩ := (w689164.w103885 ..).mp hsup
  refine ⟨M_bal_v783589 hM, balSupAux_v783589 _ _ (by simp) fun e he => ?_⟩
  rw [List.mem_append, List.mem_singleton] at he
  rcases he with hm | rfl
  · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hm
    exact (List.forall_mem_map.mp hlist) β hβ
  · exact hc

theorem expandSingleBal_v783589 {T : w673368} {s : Scale} {k : ℕ} (hb : Bounded T s.base k)
    (hd : s.δ ≤ 1) {b : Bool} {v : Option T.V} {a : w667447 T.ι T.V}
    (ha : (expand T s b (.atom a)).v783589 (Regular T k v)) :
    (expandSingleBal T s b a).v783589 (Regular T k v) := by
  cases a <;> exact ⟨⟨M_bal_v783589 ha.1.1, ha.1.2⟩, O_bal_v783589 hb hd v⟩

theorem expandSupDedup_v783589 {T : w673368} {s : Scale} {k : ℕ} (hb : Bounded T s.base k)
    (hd : s.δ ≤ 1) {b : Bool} {v : Option T.V} {x : Expr T}
    (hx : (expand T s b x).v783589 (Regular T k v)) :
    (expandSupDedup T s b x).v783589 (Regular T k v) := by
  have hall : ∀ a ∈ supLeaves x, (expand T s b (.atom a)).v783589 (Regular T k v) := by
    induction x with
    | atom a =>
      intro a' ha'
      rw [supLeaves, List.mem_singleton] at ha'
      exact ha' ▸ hx
    | sup u w ihu ihw | inf u w ihu ihw =>
      intro a' ha'
      rw [supLeaves, List.mem_append] at ha'
      exact ha'.elim (ihu hx.1 _) (ihw hx.2 _)
  refine ⟨balSupAux_v783589 _ _ (by simp [supLeaves_ne_nil]) fun e he => ?_,
    O_bal_v783589 hb hd v⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact (expandSingleBal_v783589 hb hd (hall a ha)).1

theorem expandBal_v783589 {T : w673368} {s : Scale} {k : ℕ} (hb : Bounded T s.base k)
    (hd : s.δ ≤ 1) {b : Bool} {v : Option T.V} {x : Expr T}
    (hx : (expand T s b x).v783589 (Regular T k v)) :
    (expandBal T s b x).v783589 (Regular T k v) := by
  induction x with
  | atom a => exact expandSingleBal_v783589 hb hd hx
  | sup u w ihu ihw =>
    dsimp only [expandBal]
    split_ifs with h
    · exact expandSupDedup_v783589 hb hd hx
    · exact ⟨ihu hx.1, ihw hx.2⟩
  | inf u w ihu ihw => exact ⟨ihu hx.1, ihw hx.2⟩

open Classical in
def DisjWeight {ι : Type} {dep : ι → ℕ} (s t : G.w036615 dep → ℝ≥0) : Prop :=
  s = 0 ∨ t = 0 ∨ ∃ β, (∀ γ, s γ = if γ = β then 1 else 0) ∧
    (∀ γ, t γ = if γ = β then 1 else 0)

def TightWeight {ι : Type} {dep : ι → ℕ} (s t : G.w036615 dep → ℝ≥0) : Prop :=
  DisjWeight s t ∧ (∃ β, 1 ≤ s β ∨ 1 ≤ t β)

theorem TightWeight.single_pair {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    (β : G.w036615 dep) :
    TightWeight (Pi.single β 1) (Pi.single β 1) :=
  ⟨Or.inr (Or.inr ⟨β, fun γ => by rw [Pi.single_apply]; split_ifs <;> rfl,
      fun γ => by rw [Pi.single_apply]; split_ifs <;> rfl⟩),
    β, Or.inl (by simp)⟩

theorem TightWeight.zero_single {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    (β : G.w036615 dep) :
    TightWeight 0 (Pi.single β 1) :=
  ⟨Or.inl rfl, β, Or.inr (by simp)⟩

def TightAllowed (T : w673368) (k : ℕ) (a : Atom T) : Prop :=
  Allowed T k a ∧ TightWeight a.s a.t

def TightRegular (T : w673368) (k : ℕ) (v : Option T.V) (a : Atom T) : Prop :=
  Regular T k v a ∧ TightWeight a.s a.t

theorem TightRegular.toTightAllowed {T : w673368} {k : ℕ} {v : Option T.V} {a : Atom T}
    (h : TightRegular T k v a) : TightAllowed T k a :=
  ⟨h.1.1, h.2⟩

def TightExpr (T : w673368) : Expr T → Prop
  | .atom (.t _ _ _) => True
  | .atom (.c ω _) => ∃ β : G.w036615 T.dep, 1 ≤ ω (G.w036615.v153197 β)
  | .sup x y => TightExpr T x ∧ TightExpr T y
  | .inf x y => TightExpr T x ∧ TightExpr T y

theorem TightExpr.v350108 {T : w673368} (x : Expr T) (l : List (Expr T))
    (hx : TightExpr T x) (hl : ∀ y ∈ l, TightExpr T y) :
    TightExpr T (.v350108 x l) := by
  induction l with
  | nil => exact hx
  | cons b l ih =>
    exact ⟨hl b List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)⟩

theorem M_bal_tight {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16) (s : w816080) :
    (M_bal T.dep s : w689164 (Atom T)).v783589 (fun a => TightWeight a.s a.t) := by
  have hl := Finset.length_toList (Finset.univ : Finset (G.w036615 T.dep))
  rw [Finset.card_univ, hc] at hl
  unfold M_bal
  split
  · next e => simp [e] at hl
  · next b rest _ =>
    refine balInfAux_v783589 _ _ (by simp) fun e he => ?_
    have pair : ∀ γ : G.w036615 T.dep,
        (G.w816080.w142726 T.dep s γ : w689164 (Atom T)).v783589
          (fun a => TightWeight a.s a.t) := fun γ =>
      ⟨TightWeight.single_pair γ, TightWeight.zero_single γ⟩
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with hm | rfl
    · obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hm; exact pair γ
    · exact pair b

theorem O_bal_tight {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16) (s : Scale) :
    (O_bal T.dep s : w689164 (Atom T)).v783589 (fun a => TightWeight a.s a.t) := by
  have hne : Nonempty (G.w036615 T.dep) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨β₀⟩ := hne
  refine ⟨M_bal_tight hc s.base, balSupAux_v783589 _ _ (by simp) fun e he => ?_⟩
  rw [List.mem_append, List.mem_singleton] at he
  rcases he with hm | rfl
  · obtain ⟨β, -, rfl⟩ := List.mem_map.mp hm
    exact TightWeight.single_pair β
  · exact ⟨Or.inl rfl, β₀, Or.inr (by change (1 : ℝ≥0) ≤ 1; exact le_rfl)⟩

theorem atomInner_tight {T : w673368} (s : Scale) (b : Bool) {k : ℕ}
    {u : w667447 T.ι T.V} (hu : TightExpr T (.atom u))
    (ha : Allowed T k (atomInner T s b u)) :
    TightWeight (atomInner T s b u).s (atomInner T s b u).t := by
  cases u with
  | t z U θ =>
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    obtain ⟨β, hβ⟩ := ha.2.1
    refine ⟨β, Or.inl ?_⟩
    rcases hβ with hs | ht
    · dsimp only [atomInner, G.w816080.w305471] at hs ⊢
      split_ifs at hs ⊢
      · exact le_rfl
      · norm_num at hs
    · dsimp only [atomInner, G.w816080.w305471] at ht
      change (1 / 2 : ℝ≥0) ≤ 0 at ht
      norm_num at ht
  | c ω γ =>
    obtain ⟨β, hβ⟩ := hu
    exact ⟨Or.inl rfl, β, Or.inr hβ⟩

theorem expandSingleBal_tightRegular {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16)
    {s : Scale} {k : ℕ} (hb : Bounded T s.base k) (hd : s.δ ≤ 1) {b : Bool} {v : Option T.V}
    {a : w667447 T.ι T.V} (ht : TightExpr T (.atom a))
    (ha : (expand T s b (.atom a)).v783589 (Regular T k v)) :
    (expandSingleBal T s b a).v783589 (TightRegular T k v) := by
  have hr := expandSingleBal_v783589 hb hd ha
  have hM := M_bal_tight hc s.base
  have hO := O_bal_tight hc s
  have hA : TightWeight (atomInner T s b a).s (atomInner T s b a).t :=
    atomInner_tight s b ht (by cases a <;> exact ha.1.2.1)
  have zip : ∀ {x : w689164 (Atom T)}, x.v783589 (Regular T k v) →
      x.v783589 (fun u => TightWeight u.s u.t) → x.v783589 (TightRegular T k v) := by
    intro x h1 h2
    induction x with
    | atom _ => exact ⟨h1, h2⟩
    | sup _ _ ih1 ih2 | inf _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  exact zip hr ⟨⟨hM, hA⟩, hO⟩

theorem expandSupDedup_tightRegular {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16)
    {s : Scale} {k : ℕ} (hb : Bounded T s.base k) (hd : s.δ ≤ 1) {b : Bool} {v : Option T.V}
    {x : Expr T} (ht : TightExpr T x)
    (hx : (expand T s b x).v783589 (Regular T k v)) :
    (expandSupDedup T s b x).v783589 (TightRegular T k v) := by
  have hall : ∀ a ∈ supLeaves x,
      TightExpr T (.atom a) ∧ (expand T s b (.atom a)).v783589 (Regular T k v) := by
    induction x with
    | atom a =>
      intro a' ha'
      rw [supLeaves, List.mem_singleton] at ha'
      exact ha' ▸ ⟨ht, hx⟩
    | sup u w ihu ihw | inf u w ihu ihw =>
      intro a' ha'
      rw [supLeaves, List.mem_append] at ha'
      exact ha'.elim (ihu ht.1 hx.1 _) (ihw ht.2 hx.2 _)
  have zip : ∀ {y : w689164 (Atom T)}, y.v783589 (Regular T k v) →
      y.v783589 (fun u => TightWeight u.s u.t) → y.v783589 (TightRegular T k v) := by
    intro y h1 h2
    induction y with
    | atom _ => exact ⟨h1, h2⟩
    | sup _ _ ih1 ih2 | inf _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  have zipO : (O_bal T.dep s : w689164 (Atom T)).v783589 (TightRegular T k v) :=
    zip (O_bal_v783589 hb hd v) (O_bal_tight hc s)
  refine ⟨balSupAux_v783589 _ _ (by simp [supLeaves_ne_nil]) fun e he => ?_, zipO⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact (expandSingleBal_tightRegular hc hb hd (hall a ha).1 (hall a ha).2).1

theorem expandBal_tightRegular {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16)
    {s : Scale} {k : ℕ} (hb : Bounded T s.base k) (hd : s.δ ≤ 1) {b : Bool} {v : Option T.V}
    {x : Expr T} (ht : TightExpr T x)
    (hx : (expand T s b x).v783589 (Regular T k v)) :
    (expandBal T s b x).v783589 (TightRegular T k v) := by
  induction x with
  | atom a => exact expandSingleBal_tightRegular hc hb hd ht hx
  | sup u w ihu ihw =>
    dsimp only [expandBal]
    split_ifs with h
    · exact expandSupDedup_tightRegular hc hb hd ht hx
    · exact ⟨ihu ht.1 hx.1, ihw ht.2 hx.2⟩
  | inf u w ihu ihw => exact ⟨ihu ht.1 hx.1, ihw ht.2 hx.2⟩

theorem M_bal_count_cost {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16) (s : Scale) :
    w756867 (M_bal T.dep s.base : w689164 (Atom T)) = 32 ∧
      treeCost (M_bal T.dep s.base : w689164 (Atom T)) ≤ 318 / 5 := by
  have hl := Finset.length_toList (Finset.univ : Finset (G.w036615 T.dep))
  rw [Finset.card_univ, hc] at hl
  unfold M_bal
  split
  · next e => simp [e] at hl
  · next β rest e =>
    rw [e, List.length_cons] at hl
    refine balInf_len16_pair _ (by simp; omega) fun u hu => ?_
    rw [List.mem_append, List.mem_singleton] at hu
    have hpair_tc : ∀ γ : G.w036615 T.dep,
        treeCost (G.w816080.w142726 T.dep s.base γ : w689164 (Atom T)) ≤ Real.sqrt 2 := by
      intro γ
      change 0 + 0 + Real.sqrt ((1 : ℕ) + (1 : ℕ) : ℝ) ≤ Real.sqrt 2
      rw [show ((1 : ℕ) + (1 : ℕ) : ℝ) = 2 by norm_num]
      linarith
    rcases hu with hm | rfl
    · obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hm
      exact ⟨rfl, hpair_tc γ⟩
    · exact ⟨rfl, hpair_tc β⟩

theorem O_bal_count_cost {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16) (s : Scale) :
    w756867 (O_bal T.dep s : w689164 (Atom T)) = 49 ∧
      treeCost (O_bal T.dep s : w689164 (Atom T)) ≤ 104 := by
  obtain ⟨wM, cM⟩ := M_bal_count_cost hc s
  have hl := Finset.length_toList (Finset.univ : Finset (G.w036615 T.dep))
  rw [Finset.card_univ, hc] at hl
  set l17 : List (w689164 (Atom T)) :=
    ((Finset.univ : Finset (G.w036615 T.dep)).toList.map fun β =>
      .atom (G.w816080.w907786 T.dep β (s.base.A + s.δ * s.base.N))) ++
      [.atom (G.w816080.v036057 T.dep s.base 1 1)]
  have hl17 : l17.length = 17 := by simp [l17, hl]
  obtain ⟨wS, cS⟩ := balSup_count_cost 1 0 (.atom (G.w816080.v036057 T.dep s.base 1 1))
    (l := l17) (by simp [l17]) (fun e he => by
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with hm | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm; exact ⟨rfl, le_rfl⟩
      · exact ⟨rfl, le_rfl⟩)
  rw [hl17, Nat.one_mul] at wS
  rw [hl17] at cS
  have hsq17 : (4 : ℝ) ≤ Real.sqrt (17 : ℕ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq1 : Real.sqrt (1 : ℕ) = 1 := by norm_num
  rw [hsq1] at cS
  have hwO_eq : w756867 (O_bal T.dep s : w689164 (Atom T)) = 49 := by
    change w756867 (M_bal T.dep s.base : w689164 (Atom T)) + _ = 49
    rw [wM, wS]
  refine ⟨hwO_eq, ?_⟩
  change treeCost (M_bal T.dep s.base : w689164 (Atom T)) + treeCost (balSup _ l17) +
    Real.sqrt ((w756867 (M_bal T.dep s.base : w689164 (Atom T)) : ℝ) + w756867 (balSup _ l17)) ≤ 104
  rw [wM, wS]
  push_cast at cS hsq17 ⊢
  rw [show (32 : ℝ) + 17 = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

theorem singleBal_count_cost {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16)
    (s : Scale) (b : Bool) (a : w667447 T.ι T.V) :
    w756867 (expandSingleBal T s b a) = 82 ∧
      treeCost (expandSingleBal T s b a) ≤ 183 := by
  obtain ⟨wM, cM⟩ := M_bal_count_cost hc s
  obtain ⟨wO, cO⟩ := O_bal_count_cost hc s
  have hsq33 : Real.sqrt (33 : ℝ) ≤ 575 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 575 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq82 : Real.sqrt (82 : ℝ) ≤ 906 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 906 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hw_eq : w756867 (expandSingleBal T s b a) = 82 := by
    change (w756867 (M_bal T.dep s.base : w689164 (Atom T)) + 1) +
      w756867 (O_bal T.dep s : w689164 (Atom T)) = 82
    rw [wM, wO]
  refine ⟨hw_eq, ?_⟩
  change (treeCost (M_bal T.dep s.base : w689164 (Atom T)) + 0 +
      Real.sqrt ((w756867 (M_bal T.dep s.base : w689164 (Atom T)) : ℝ) + (1 : ℕ))) +
    treeCost (O_bal T.dep s : w689164 (Atom T)) +
    Real.sqrt (((w756867 (M_bal T.dep s.base : w689164 (Atom T)) + 1 : ℕ) : ℝ) +
      w756867 (O_bal T.dep s : w689164 (Atom T))) ≤ 183
  rw [wM, wO]
  push_cast at hsq33 hsq82 ⊢
  rw [show (33 : ℝ) + 49 = 82 by norm_num, show (32 : ℝ) + 1 = 33 by norm_num]
  linarith

theorem supDedup_count_cost {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16)
    (s : Scale) (b : Bool) (x : Expr T) :
    w756867 (expandSupDedup T s b x) = 33 * w756867 x + 49 ∧
      treeCost (expandSupDedup T s b x) ≤
        8394 / 100 * (w756867 x : ℝ) - 1459 / 100 * Real.sqrt (w756867 x) +
          104 + Real.sqrt (33 * (w756867 x : ℝ) + 49) := by
  obtain ⟨wM, cM⟩ := M_bal_count_cost hc s
  obtain ⟨wO, cO⟩ := O_bal_count_cost hc s
  let f := fun a : w667447 T.ι T.V => (M_bal T.dep s.base : w689164 (Atom T)) ⊓ .atom (atomInner T s b a)
  have hne : (supLeaves x).map f ≠ [] := by simp [supLeaves_ne_nil]
  have hlen : ((supLeaves x).map f).length = w756867 x := by simp [supLeaves_length]
  have hsq33_lo : (57445 / 10000 : ℝ) ≤ Real.sqrt (33 : ℕ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 57445 / 10000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq33_hi : Real.sqrt (33 : ℕ) ≤ (57446 / 10000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 57446 / 10000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨wB, cB⟩ := balSup_count_cost 33 (318 / 5 + Real.sqrt (33 : ℕ))
    (.atom ⟨0, 0, 0, s.base.A⟩) hne fun e he => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
      have hw33 : w756867 ((M_bal T.dep s.base : w689164 (Atom T)) ⊓ .atom (atomInner T s b a)) =
          33 := by
        change w756867 (M_bal T.dep s.base : w689164 (Atom T)) + 1 = 33
        rw [wM]
      refine ⟨hw33, ?_⟩
      change treeCost (M_bal T.dep s.base : w689164 (Atom T)) + 0 +
        Real.sqrt ((w756867 (M_bal T.dep s.base : w689164 (Atom T)) : ℝ) + (1 : ℕ)) ≤ _
      rw [wM]; push_cast; linarith
  rw [hlen] at wB cB
  have hw_tot : w756867 (expandSupDedup T s b x) = 33 * w756867 x + 49 := by
    change w756867 (balSup _ _) + w756867 (O_bal T.dep s : w689164 (Atom T)) = _
    rw [wB, wO]
  refine ⟨hw_tot, ?_⟩
  change treeCost (balSup _ _) + treeCost (O_bal T.dep s : w689164 (Atom T)) +
    Real.sqrt ((w756867 (balSup _ _) : ℝ) + w756867 (O_bal T.dep s : w689164 (Atom T))) ≤ _
  rw [wB, wO]
  have hm_nn : (0 : ℝ) ≤ w756867 x := Nat.cast_nonneg _
  have hsm_nn : 0 ≤ Real.sqrt (w756867 x) := Real.sqrt_nonneg _
  have hc1 : (318 / 5 + Real.sqrt (33 : ℕ) + 127 / 50 * Real.sqrt (33 : ℕ)) ≤ 8394 / 100 := by
    linarith
  have hc2 : (1459 / 100 : ℝ) ≤ 127 / 50 * Real.sqrt (33 : ℕ) := by linarith
  have hrad_eq : ((33 * w756867 x : ℕ) : ℝ) + (49 : ℕ) = 33 * (w756867 x : ℝ) + 49 := by
    push_cast; ring
  rw [hrad_eq]
  nlinarith [mul_le_mul_of_nonneg_right hc1 hm_nn, mul_le_mul_of_nonneg_right hc2 hsm_nn]

/-- On the two kinds of box leaves all the mass falls on a single coordinate. -/
def BoxRow {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (s t : G.w036615 dep → ℝ≥0) : Prop :=
  ∃ β, t = Pi.single β 1 ∧ (s = Pi.single β 1 ∨ s = 0)

open Classical in
def rowCost {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (s t : G.w036615 dep → ℝ≥0) : ℝ :=
  if BoxRow s t then 565/1000 else 1

theorem rowCost_le {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (s t : G.w036615 dep → ℝ≥0) :
    rowCost s t ≤ 1 := by unfold rowCost; split <;> norm_num

def Thin {T : w673368} (x : w689164 (Atom T)) : Prop :=
  leafMass (fun b => rowCost b.s b.t) x ≤ 58/100 * (w756867 x : ℝ)

/-- Every internal subtree has at most the allowed mean cost. -/
def LeanNodes {T : w673368} : w689164 (Atom T) → Prop
  | .atom _ => True
  | .sup x y | .inf x y => Thin (x ⊓ y) ∧ LeanNodes x ∧ LeanNodes y

lemma Thin.sup {T : w673368} {x y : w689164 (Atom T)} (hx : Thin x) (hy : Thin y) :
    Thin (x ⊔ y) := by
  unfold Thin at *
  rw [leafMass_sup, show w756867 (x ⊔ y) = w756867 x + w756867 y from rfl, Nat.cast_add]
  linarith only [hx,hy]

lemma Thin.inf {T : w673368} {x y : w689164 (Atom T)} (hx : Thin x) (hy : Thin y) :
    Thin (x ⊓ y) := hx.sup hy

lemma LeanNodes.of_box {T : w673368} (x : w689164 (Atom T))
    (h : x.v783589 (fun b => BoxRow b.s b.t)) : Thin x ∧ LeanNodes x := by
  induction x with
  | atom b =>
    refine ⟨?_, trivial⟩
    unfold Thin
    change BoxRow b.s b.t at h
    rw [leafMass_atom, rowCost, ite_eq_left h]
    norm_num [w756867]
  | sup x y a b | inf x y a b =>
    have hx := a h.1
    have hy := b h.2
    exact ⟨hx.1.sup hy.1, hx.1.inf hy.1, hx.2, hy.2⟩

lemma LeanNodes.merge {T : w673368} {x y : w689164 (Atom T)}
    (hx : Thin x ∧ LeanNodes x) (hy : Thin y ∧ LeanNodes y) :
    Thin (x ⊔ y) ∧ LeanNodes (x ⊔ y) :=
  ⟨hx.1.sup hy.1, hx.1.inf hy.1, hx.2, hy.2⟩

lemma LeanNodes.fold {T : w673368} (d : w689164 (Atom T)) :
    ∀ {l : List (w689164 (Atom T))}, l ≠ [] → (∀ x ∈ l, Thin x ∧ LeanNodes x) →
      Thin (foldSup d l) ∧ LeanNodes (foldSup d l)
  | [], h, _ => absurd rfl h
  | [x], _, ok => ok x List.mem_cons_self
  | x :: y :: rest, _, ok =>
    merge (ok x List.mem_cons_self) (fold d (l := y :: rest) (by simp)
      (fun z h => ok z (List.mem_cons_of_mem _ h)))

lemma LeanNodes.balance {T : w673368} (fuel : ℕ) (d : w689164 (Atom T))
    {l : List (w689164 (Atom T))} (hl : l ≠ []) (ok : ∀ x ∈ l, Thin x ∧ LeanNodes x) :
    Thin (balSupAux fuel d l) ∧ LeanNodes (balSupAux fuel d l) := by
  induction fuel generalizing l with
  | zero =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · exact ok x List.mem_cons_self
    · exact fold d hl ok
  | succ fuel ih =>
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl hl
    · exact ok x List.mem_cons_self
    · set l' := x :: y :: rest
      set m := l'.length / 2
      have hlen : 2 ≤ l'.length := by simp [l']
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < l'.length := by omega
      have ht_ne : l'.take m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have hd_ne : l'.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      exact merge (ih ht_ne (fun _ h => ok _ (List.mem_of_mem_take h)))
        (ih hd_ne (fun _ h => ok _ (List.mem_of_mem_drop h)))

def innerTree (T : w673368) (s : Scale) (x : Expr T) : w689164 (Atom T) :=
  balSup (.atom ⟨0, 0, 0, s.base.A⟩)
    ((supLeaves x).map fun a => M_bal T.dep s.base ⊓ .atom (atomInner T s false a))

theorem innerTree_lean {T : w673368} (hc : Fintype.card (G.w036615 T.dep) = 16)
    (s : Scale) (x : Expr T) : LeanNodes (innerTree T s x) := by
  have hM : (M_bal T.dep s.base : w689164 (Atom T)).v783589 (fun b => BoxRow b.s b.t) := by
    have hl := Finset.length_toList (Finset.univ : Finset (G.w036615 T.dep))
    rw [Finset.card_univ, hc] at hl
    unfold M_bal
    split
    · next e => simp [e] at hl
    refine balInfAux_v783589 _ _ (by simp) fun e he => ?_
    have pair : ∀ γ : G.w036615 T.dep,
        (G.w816080.w142726 T.dep s.base γ : w689164 (Atom T)).v783589
          (fun b => BoxRow b.s b.t) := fun γ =>
      ⟨⟨γ, rfl, Or.inl rfl⟩, ⟨γ, rfl, Or.inr rfl⟩⟩
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with hm | rfl
    · obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hm; exact pair γ
    · exact pair _
  unfold innerTree balSup
  suffices hh : Thin (innerTree T s x) ∧ LeanNodes (innerTree T s x) from hh.2
  unfold innerTree balSup
  refine LeanNodes.balance _ _ (by simp [supLeaves_ne_nil]) fun e he => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
  let i := atomInner T s false a
  have hthin : Thin ((M_bal T.dep s.base : w689164 (Atom T)) ⊓ .atom i) := by
    unfold Thin
    rw [leafMass_inf, leafMass_atom, leafMass_M_bal s.base _ hc]
    have hpair : ∀ β : G.w036615 T.dep, rowCost (Pi.single β 1) (Pi.single β 1) +
        rowCost 0 (Pi.single β 1) = 1130/1000 := by
      intro β
      rw [rowCost, rowCost, ite_eq_left (show BoxRow _ _ from ⟨β,rfl,Or.inl rfl⟩),
        ite_eq_left (show BoxRow _ _ from ⟨β,rfl,Or.inr rfl⟩)]
      norm_num
    have hw : w756867 ((M_bal T.dep s.base : w689164 (Atom T)) ⊓ .atom i) = 32 + 1 :=
      congrArg (· + 1) (M_bal_count_cost hc s).1
    simp only [G.w816080.w907786, hpair, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, hw]
    push_cast
    linarith only [rowCost_le i.s i.t]
  exact ⟨hthin,hthin,(LeanNodes.of_box _ hM).2,trivial⟩

end DeduplicatedCharts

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
  top : ∀ v (x : w689164 (Atom T)), x.v783589 (TightAllowed T k) → w756867 x ≤ w_single →
    Ψ v (x.eval val) ≤ Real.sqrt (w756867 x) * ε_up
  top_thin : ∀ v (x : w689164 (Atom T)), x.v783589 (TightAllowed T k) → w756867 x ≤ w_single →
    Thin x → Ψ v (x.eval val) ≤ Real.sqrt (w756867 x) * (78 / 100 * ε_up)
  w853319 : ∀ v (x x' : w689164 (Atom T)),
    Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
      Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε_add
  w983705 : ∀ v a, TightAllowed T k a → w541061.w588642.v561655 T v a →
    -ε_low ≤ Ψ v (val a)
  base_lower : -(8 * ε_low) ≤ ∑ β : G.w036615 T.dep,
    (Ψ none (val (G.w816080.w907786 T.dep β s.A)) + Ψ none (val ⟨0, 0, Pi.single β 1, 0⟩))
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    w899098 r f
      (val (G.w816080.w305471 T.dep s ((r.z, true) : w541061.w300491 T) {f.ϖ} r.θ))
      (val (G.w816080.w305471 T.dep s (0 : w541061.w300491 T) {f.ϖ} (f.g + r.θ))) ≤ ε_fac
  w060706 : ∀ r ∈ T.rules, ∀ x x' : w689164 (Atom T),
    x.v783589 (TightAllowed T k) → x'.v783589 (TightAllowed T k) →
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
      (G.w616971 ζ E σ))| ≤ (w756867 x : ℝ) * (4821 * δ_red) ∧
    -((w756867 x : ℝ) * (δ_red / 500)) ≤ w919496.val (x.eval L.val) -
    w919496.val ((x.map (G.v995607.map fun v : w541061.w300491 T => st v.1)).eval
      (G.w616971 ζ E σ))

/-- A leaf's excess above its uniform lower bound can be retained through every meet and join. -/
def credit (v : Option T.V) (b : Atom T) := max 0 (L.Ψ v (L.val b) + ε_low)

lemma refund_nonneg (v : Option T.V) (x : w689164 (Atom T)) : 0 ≤ leafMass (L.credit v) x := by
  unfold leafMass
  exact List.sum_nonneg fun _ h => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact le_max_left _ _

lemma base_refund (hc : Fintype.card (G.w036615 T.dep) = 16) :
    24 * ε_low ≤ leafMass (L.credit none) (M_bal T.dep s) := by
  rw [leafMass_M_bal s _ hc]
  have hbase := L.base_lower
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (β : G.w036615 T.dep) _ =>
    add_le_add (le_max_right 0 (L.Ψ none (L.val (G.w816080.w907786 T.dep β s.A)) + ε_low))
      (le_max_right 0 (L.Ψ none (L.val ⟨0, 0, Pi.single β 1, 0⟩) + ε_low)))
  refine le_trans ?_ h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at hbase ⊢
  push_cast
  linarith

theorem discount {w : Scale}
    (D : SplitLatticeData T w.base k dp w_single ε_up ε_low ε_add ε_fac ε_liou)
    (hc : Fintype.card (G.w036615 T.dep) = 16) (x : Expr T) :
    24 * (w756867 x : ℝ) * ε_low ≤ leafMass (D.credit none) (expandSupDedup T w false x) := by
  unfold expandSupDedup
  rw [leafMass_sup]
  refine le_add_of_le_of_nonneg ?_ (D.refund_nonneg _ _)
  rw [balSup, leafMass_balSupAux _ _ _ (by simp [supLeaves_ne_nil]), List.map_map,
    ← supLeaves_length]
  generalize supLeaves x = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Function.comp_apply,
      leafMass_inf, Nat.cast_add, Nat.cast_one]
    linarith only [ih, D.base_refund hc, D.refund_nonneg none (.atom (atomInner T w false a))]

theorem slope_refund (v : Option T.V) (x : w689164 (Atom T))
    (hx : x.v783589 (TightRegular T k v)) (hw : w756867 x ≤ w_single) :
    -((w756867 x : ℝ) * ε_low + treeCost x * ε_up + ((w756867 x : ℝ) - 1) * ε_add) +
      leafMass (L.credit v) x ≤ L.Ψ v (x.eval L.val) := by
  induction x with
  | atom a =>
    have h0 := L.w983705 v a hx.toTightAllowed hx.1.2
    rw [leafMass_atom, credit, max_eq_right (by linarith)]
    simp only [w756867, treeCost, w689164.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 (x ⊓ y) ≤ w_single := hw
    have htop := L.top v (x ⊓ y)
      ⟨hx.mono fun _ h => h.toTightAllowed, hy.mono fun _ h => h.toTightAllowed⟩ hw'
    have hsub := L.w853319 v x y
    have hnn := L.w599941 x y
    have hx' := ihx hx (by change w756867 x + w756867 y ≤ _ at hw; omega)
    have hy' := ihy hy (by change w756867 x + w756867 y ≤ _ at hw; omega)
    change w756867 x + w756867 y ≤ _ at hw'
    have hrad : ((w756867 (x ⊓ y) : ℕ) : ℝ) = (w756867 x : ℝ) + w756867 y := Nat.cast_add _ _
    rw [hrad] at htop
    simp only [w756867, treeCost, w689164.eval, w689164.w148012] at *
    simp only [leafMass, supLeaves, List.map_append, List.sum_append] at hx' hy' ⊢
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 (x ⊔ y) ≤ w_single := hw
    have htop := L.top v (x ⊔ y)
      ⟨hx.mono fun _ h => h.toTightAllowed, hy.mono fun _ h => h.toTightAllowed⟩ hw'
    have hsub := L.w853319 v x y
    have hnn := L.w599941 x y
    have hx' := ihx hx (by change w756867 x + w756867 y ≤ _ at hw; omega)
    have hy' := ihy hy (by change w756867 x + w756867 y ≤ _ at hw; omega)
    have hrad : ((w756867 (x ⊔ y) : ℕ) : ℝ) = (w756867 x : ℝ) + w756867 y := Nat.cast_add _ _
    rw [hrad] at htop
    simp only [w756867, treeCost, w689164.eval, w689164.w325544] at *
    simp only [leafMass, supLeaves, List.map_append, List.sum_append] at hx' hy' ⊢
    push_cast
    linarith

theorem slope_light (v : Option T.V) (x : w689164 (Atom T))
    (hx : x.v783589 (TightRegular T k v)) (hw : w756867 x ≤ w_single) (lit : LeanNodes x) :
    -((w756867 x : ℝ) * ε_low + treeCost x * (78/100 * ε_up) + ((w756867 x : ℝ) - 1) * ε_add) +
      leafMass (L.credit v) x ≤ L.Ψ v (x.eval L.val) := by
  induction x with
  | atom a =>
    have h0 := L.w983705 v a hx.toTightAllowed hx.1.2
    rw [leafMass_atom, credit, max_eq_right (by linarith)]
    simp only [w756867, treeCost, w689164.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 (x ⊓ y) ≤ w_single := hw
    have htop := L.top_thin v (x ⊓ y)
      ⟨hx.mono fun _ h => h.toTightAllowed, hy.mono fun _ h => h.toTightAllowed⟩ hw' lit.1
    have hsub := L.w853319 v x y
    have hnn := L.w599941 x y
    have hx' := ihx hx (by change w756867 x + w756867 y ≤ _ at hw; omega) lit.2.1
    have hy' := ihy hy (by change w756867 x + w756867 y ≤ _ at hw; omega) lit.2.2
    change w756867 x + w756867 y ≤ _ at hw'
    have hrad : ((w756867 (x ⊓ y) : ℕ) : ℝ) = (w756867 x : ℝ) + w756867 y := Nat.cast_add _ _
    rw [hrad] at htop
    simp only [w756867, treeCost, w689164.eval, w689164.w148012] at *
    simp only [leafMass, supLeaves, List.map_append, List.sum_append] at hx' hy' ⊢
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : w756867 (x ⊔ y) ≤ w_single := hw
    have htop := L.top_thin v (x ⊔ y)
      ⟨hx.mono fun _ h => h.toTightAllowed, hy.mono fun _ h => h.toTightAllowed⟩ hw' lit.1
    have hsub := L.w853319 v x y
    have hnn := L.w599941 x y
    have hx' := ihx hx (by change w756867 x + w756867 y ≤ _ at hw; omega) lit.2.1
    have hy' := ihy hy (by change w756867 x + w756867 y ≤ _ at hw; omega) lit.2.2
    have hrad : ((w756867 (x ⊔ y) : ℕ) : ℝ) = (w756867 x : ℝ) + w756867 y := Nat.cast_add _ _
    rw [hrad] at htop
    simp only [w756867, treeCost, w689164.eval, w689164.w325544] at *
    simp only [leafMass, supLeaves, List.map_append, List.sum_append] at hx' hy' ⊢
    push_cast
    linarith

theorem mixed_slope (x y : w689164 (Atom T))
    (ok : (x ⊔ y).v783589 (TightRegular T k none))
    (hw : w756867 (x ⊔ y) ≤ w_single) (lit : LeanNodes x) :
    -((w756867 (x ⊔ y) : ℝ) * ε_low + (treeCost (x ⊔ y) - 22/100 * treeCost x) * ε_up +
      ((w756867 (x ⊔ y) : ℝ) - 1) * ε_add) +
      leafMass (L.credit none) (x ⊔ y) ≤ L.Ψ none ((x ⊔ y).eval L.val) := by
  obtain ⟨hx, hy⟩ := ok
  have htop := L.top none (x ⊓ y)
    ⟨hx.mono fun _ h => h.toTightAllowed, hy.mono fun _ h => h.toTightAllowed⟩ hw
  have hsub := L.w853319 none x y
  have hnn := L.w599941 x y
  change w756867 x + w756867 y ≤ _ at hw
  have hx' := L.slope_light none x hx (by omega) lit
  have hy' := L.slope_refund none y hy (by omega)
  rw [leafMass_sup,show w756867 (x ⊔ y) = w756867 x + w756867 y from rfl, Nat.cast_add]
  rw [show w756867 (x ⊓ y) = w756867 x + w756867 y from rfl, Nat.cast_add] at htop
  change L.Ψ none (x.eval L.val ⊓ y.eval L.val) ≤ _ at htop
  rw [show (x ⊔ y).eval L.val = x.eval L.val ⊔ y.eval L.val from rfl,
    show treeCost (x ⊔ y) = treeCost x + treeCost y + Real.sqrt ((w756867 x : ℝ) + w756867 y) from rfl]
  linarith only [htop,hsub,hnn,hx',hy']

theorem slope_lower (v : Option T.V) (x : w689164 (Atom T))
    (hx : x.v783589 (TightRegular T k v)) (hw : w756867 x ≤ w_single) :
    -((w756867 x : ℝ) * ε_low + treeCost x * ε_up + ((w756867 x : ℝ) - 1) * ε_add) ≤
      L.Ψ v (x.eval L.val) := by
  exact (le_add_of_nonneg_right (L.refund_nonneg v x)).trans (L.slope_refund v x hx hw)

theorem io_upper (hadd : 0 ≤ ε_add) (v : Option T.V) (x x' : w689164 (Atom T))
    (hx : x.v783589 (TightRegular T k v)) (hx' : x'.v783589 (TightRegular T k v))
    (hw : w756867 x + w756867 x' ≤ w_single) :
    L.io (x.eval L.val) (x'.eval L.val) ≤
      (2 * Real.sqrt ((w756867 x : ℝ) + w756867 x') + treeCost x + treeCost x') * ε_up +
        ((w756867 x : ℝ) + w756867 x') * (ε_low + ε_add) := by
  have hsup := L.top v (x ⊔ x')
    ⟨hx.mono fun _ h => h.toTightAllowed, hx'.mono fun _ h => h.toTightAllowed⟩ hw
  have hinf := L.top v (x ⊓ x')
    ⟨hx.mono fun _ h => h.toTightAllowed, hx'.mono fun _ h => h.toTightAllowed⟩ hw
  have hsub := L.w853319 v x x'
  have h1 := L.slope_lower v x hx (by omega)
  have h2 := L.slope_lower v x' hx' (by omega)
  have hrad1 : ((w756867 (x ⊔ x') : ℕ) : ℝ) = (w756867 x : ℝ) + w756867 x' := Nat.cast_add _ _
  have hrad2 : ((w756867 (x ⊓ x') : ℕ) : ℝ) = (w756867 x : ℝ) + w756867 x' := Nat.cast_add _ _
  rw [hrad1] at hsup
  rw [hrad2] at hinf
  simp only [w689164.w325544, w689164.w148012] at hsup hinf
  have hlin : (2 * Real.sqrt ((w756867 x : ℝ) + w756867 x') + treeCost x + treeCost x') * ε_up +
      ((w756867 x : ℝ) + w756867 x') * (ε_low + ε_add) =
      Real.sqrt ((w756867 x : ℝ) + w756867 x') * ε_up +
        Real.sqrt ((w756867 x : ℝ) + w756867 x') * ε_up +
        treeCost x * ε_up + treeCost x' * ε_up +
        (w756867 x : ℝ) * ε_low + (w756867 x' : ℝ) * ε_low +
        ((w756867 x : ℝ) - 1) * ε_add + ((w756867 x' : ℝ) - 1) * ε_add + 2 * ε_add := by ring
  linarith

theorem io_target_upper (hadd : 0 ≤ ε_add) (P O C : w689164 (Atom T))
    (U V : w689164 (Atom T)) (e : P = U ⊔ V) (lit : LeanNodes U)
    (hP : P.v783589 (TightRegular T k none))
    (hO : O.v783589 (TightRegular T k none))
    (hC : C.v783589 (TightRegular T k none))
    (hw : w756867 P + w756867 O + w756867 C ≤ w_single) :
    L.io (P.eval L.val) (O.eval L.val) - L.Ψ none (((P ⊓ O) ⊔ C).eval L.val) +
      leafMass (L.credit none) P ≤
      (Real.sqrt ((w756867 P : ℝ) + w756867 O) +
       Real.sqrt ((w756867 P : ℝ) + w756867 O + w756867 C) +
       (treeCost P - 22 / 100 * treeCost U) + treeCost O + treeCost C) * ε_up +
      ((w756867 P : ℝ) + w756867 O + w756867 C) * (ε_low + ε_add) := by
  have hsub1 := L.w853319 none P O
  have hsub2 := L.w853319 none (P ⊓ O) C
  have hnn2 := L.w599941 (P ⊓ O) C
  have htop1 := L.top none (P ⊔ O)
    ⟨hP.mono fun _ h => h.toTightAllowed, hO.mono fun _ h => h.toTightAllowed⟩
    (by change w756867 P + w756867 O ≤ _; omega)
  have htop2 := L.top none ((P ⊓ O) ⊓ C)
    ⟨⟨hP.mono fun _ h => h.toTightAllowed, hO.mono fun _ h => h.toTightAllowed⟩,
      hC.mono fun _ h => h.toTightAllowed⟩ hw
  have hsP : -((w756867 P : ℝ) * ε_low + (treeCost P - 22/100 * treeCost U) * ε_up +
      ((w756867 P : ℝ) - 1) * ε_add) + leafMass (L.credit none) P ≤ L.Ψ none (P.eval L.val) := by
    rw [e] at hP hw ⊢
    exact L.mixed_slope U V hP (by omega) lit
  have hsO := L.slope_lower none O hO (by omega)
  have hsC := L.slope_lower none C hC (by omega)
  have hrad1 : ((w756867 (P ⊔ O) : ℕ) : ℝ) = (w756867 P : ℝ) + w756867 O := Nat.cast_add _ _
  have hrad2 : ((w756867 ((P ⊓ O) ⊓ C) : ℕ) : ℝ) =
      (w756867 P : ℝ) + w756867 O + w756867 C := by
    change (((w756867 P + w756867 O) + w756867 C : ℕ) : ℝ) = _
    push_cast; ring
  rw [hrad1] at htop1
  rw [hrad2] at htop2
  simp only [w689164.w325544, w689164.w148012] at htop1 htop2 hsub1 hsub2 hnn2 ⊢
  have hlin : (Real.sqrt ((w756867 P : ℝ) + w756867 O) +
      Real.sqrt ((w756867 P : ℝ) + w756867 O + w756867 C) +
      (treeCost P - 22 / 100 * treeCost U) + treeCost O + treeCost C) * ε_up +
      ((w756867 P : ℝ) + w756867 O + w756867 C) * (ε_low + ε_add) =
      Real.sqrt ((w756867 P : ℝ) + w756867 O) * ε_up +
      Real.sqrt ((w756867 P : ℝ) + w756867 O + w756867 C) * ε_up +
      (treeCost P - 22/100 * treeCost U) * ε_up + treeCost O * ε_up + treeCost C * ε_up +
      (w756867 P : ℝ) * ε_low + (w756867 O : ℝ) * ε_low + (w756867 C : ℝ) * ε_low +
      ((w756867 P : ℝ) - 1) * ε_add + ((w756867 O : ℝ) - 1) * ε_add +
      ((w756867 C : ℝ) - 1) * ε_add + 3 * ε_add := by ring
  linarith

end SplitLatticeData

namespace Test
variable {T : w673368} {s : Scale} {k w w_single D : ℕ} {J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}
variable {ε_up ε_low ε_add ε_fac ε_liou δ_red : ℝ}
variable (a : Test T w)
variable (L : SplitLatticeData T s.base k dp w_single ε_up ε_low ε_add ε_fac ε_liou)

def listBal (s : Scale) (a₀ : T.V → ℝ) : List (w689164 (Atom T)) :=
  let S := expandBal T s true (a.src a₀)
  [S, S ⊓ expandBal T s false a.target, S ⊓ expandBal T s false a.f.P,
      S ⊓ expandBal T s true a.flag]

theorem admittedBal (h : Bounded T s.base k) (hd : s.δ ≤ 1) (ho : OriginBound T a₀)
    (htP : TightExpr T a.f.P)
    (hω1 : ∃ β : G.w036615 T.dep, 1 ≤ a.r.ω (G.w036615.v153197 β)) :
    ∀ x ∈ a.listBal s a₀, x.v783589 (TightAllowed T k) := by
  have htS : TightExpr T (a.src a₀) := trivial
  have htSh : TightExpr T a.shifted := trivial
  have htF : TightExpr T a.flag := trivial
  have htT : TightExpr T a.target := by rw [a.split]; exact ⟨⟨htP, htSh⟩, hω1⟩
  have src := (expandBal_tightRegular a.card h hd htS (a.src_ok h hd ho)).mono
    (q' := TightAllowed T k) (fun _ v => v.toTightAllowed)
  have tgt := (expandBal_tightRegular a.card h hd htT (a.target_ok h hd)).mono
    (q' := TightAllowed T k) (fun _ v => v.toTightAllowed)
  have bdy := (expandBal_tightRegular a.card h hd htP (a.body_ok h hd)).mono
    (q' := TightAllowed T k) (fun _ v => v.toTightAllowed)
  have flg := (expandBal_tightRegular a.card h hd htF (a.flag_ok h hd)).mono
    (q' := TightAllowed T k) (fun _ v => v.toTightAllowed)
  intro x hx
  simp only [listBal, List.mem_cons, List.not_mem_nil] at hx
  rcases hx with rfl | rfl | rfl | rfl | hm
  · exact src
  · exact ⟨src, tgt⟩
  · exact ⟨src, bdy⟩
  · exact ⟨src, flg⟩
  · contradiction

theorem targetBal_count (hP : isSupOnly a.f.P = true) :
    w756867 (expandBal T s false a.target) = 33 * w756867 a.f.P + 213 := by
  rw [a.split]
  have hnot : isSupOnly ((a.f.P ⊓ a.shifted) ⊔ (.atom (.c a.r.ω a.r.γ) : Expr T)) = false := rfl
  change w756867 ((if isSupOnly ((a.f.P ⊓ a.shifted) ⊔ (.atom (.c a.r.ω a.r.γ) : Expr T)) then _
    else (expandBal T s false a.f.P ⊓ expandBal T s false a.shifted) ⊔
      expandBal T s false (.atom (.c a.r.ω a.r.γ))) : w689164 (Atom T)) = _
  rw [hnot]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hSh : w756867 (expandBal T s false a.shifted) = 82 :=
    (singleBal_count_cost a.card s false _).1
  have hC : w756867 (expandBal T s false (.atom (.c a.r.ω a.r.γ))) = 82 :=
    (singleBal_count_cost a.card s false _).1
  change (w756867 (expandBal T s false a.f.P) + w756867 (expandBal T s false a.shifted)) +
    w756867 (expandBal T s false (.atom (.c a.r.ω a.r.γ))) = _
  rw [expandBal_eq_supDedup s false hP, (supDedup_count_cost a.card s false a.f.P).1, hSh, hC]

theorem sizesBal (s : Scale) (a₀ : T.V → ℝ) (hP : isSupOnly a.f.P = true) :
    ((a.listBal s a₀).map w756867).sum ≤ w := by
  let S := expandBal T s true (a.src a₀)
  have hS : w756867 S = 82 := (singleBal_count_cost a.card s true _).1
  have hT := a.targetBal_count (s := s) hP
  have hB : w756867 (expandBal T s false a.f.P) = 33 * w756867 a.f.P + 49 := by
    rw [expandBal_eq_supDedup s false hP]
    exact (supDedup_count_cost a.card s false a.f.P).1
  have hF : w756867 (expandBal T s true a.flag) = 82 := (singleBal_count_cost a.card s true _).1
  change w756867 S + ((w756867 S + w756867 (expandBal T s false a.target)) +
    ((w756867 S + w756867 (expandBal T s false a.f.P)) +
    ((w756867 S + w756867 (expandBal T s true a.flag)) + 0))) ≤ w
  rw [hS, hT, hB, hF]
  have := a.budget
  omega

private theorem free_split {U V : L.𝔏} (h : U ≤ V) :
    L.w899098 a.r a.f U V ≤ 0 := by
  simpa [w919496.rel, inf_eq_left.mpr h] using L.w101339 a.r a.mem a.f a.fmem U V

theorem translated_split (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (hup : 0 ≤ ε_up) (hadd : 0 ≤ ε_add) (hw82 : 82 ≤ w_single) :
    L.w899098 a.r a.f (value s L.val true a.flag) (value s L.val false a.shifted) ≤
      268 * ε_up + 115 * (ε_low + ε_add) + ε_fac := by
  let M : w689164 (Atom T) := M_bal T.dep s.base
  let O : w689164 (Atom T) := O_bal T.dep s
  let Y : w689164 (Atom T) :=
    .atom (G.w816080.w305471 T.dep s.base (a.r.z, true) {a.f.ϖ} a.r.θ)
  let Z : w689164 (Atom T) :=
    .atom (G.w816080.w305471 T.dep s.base 0 {a.f.ϖ} (a.f.g + a.r.θ))
  have ok : ((M ⊓ Y) ⊔ O).v783589 (TightRegular T k (some a.r.z)) :=
    expandSingleBal_tightRegular a.card h hd
      (show TightExpr T (.atom (.t a.r.z {a.f.ϖ} a.r.θ)) from trivial) (a.flag_ok h hd)
  have oz : ((M ⊓ Z) ⊔ O).v783589 (TightRegular T k none) :=
    expandSingleBal_tightRegular a.card h hd
      (show TightExpr T (.atom (.t T.o {a.f.ϖ} (a.f.g + a.r.θ))) from trivial) (a.shift_ok h hd)
  obtain ⟨wM, cM⟩ := M_bal_count_cost a.card s
  obtain ⟨wO, cO⟩ := O_bal_count_cost a.card s
  have eq1 : w756867 (M ⊓ Y) + w756867 O = 82 := by
    change (w756867 M + 1) + w756867 O = 82; rw [wM, wO]
  have eq2 : w756867 M + w756867 Z = 33 := by
    change w756867 M + 1 = 33; rw [wM]
  have c₁ := L.io_upper hadd (some a.r.z) (M ⊓ Y) O ok.1 ok.2 (by omega)
  have c₂ := L.io_upper hadd none M Z oz.1.1 oz.1.2 (by omega)
  have hsq33 : Real.sqrt (33 : ℝ) ≤ 575 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 575 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq82 : Real.sqrt (82 : ℝ) ≤ 906 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 906 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ec1 : ((w756867 (M ⊓ Y) : ℝ) + w756867 O) = 82 := by exact_mod_cast eq1
  have ec2 : ((w756867 M : ℝ) + w756867 Z) = 33 := by exact_mod_cast eq2
  have tc1 : treeCost (M ⊓ Y) ≤ 318 / 5 + 575 / 100 := by
    change treeCost M + 0 + Real.sqrt ((w756867 M : ℝ) + (1 : ℕ)) ≤ _
    rw [wM]; push_cast; linarith
  have c₁' : L.io ((M ⊓ Y).eval L.val) (O.eval L.val) ≤
      192 * ε_up + 82 * (ε_low + ε_add) := by
    rw [ec1] at c₁
    refine c₁.trans ?_
    nlinarith
  have c₂' : L.io (M.eval L.val) (Z.eval L.val) ≤
      76 * ε_up + 33 * (ε_low + ε_add) := by
    rw [ec2] at c₂
    have tz : treeCost Z = 0 := rfl
    rw [tz] at c₂
    refine c₂.trans ?_
    nlinarith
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
  have eFlag : value s L.val true a.flag = R ⊔ O.eval L.val := by
    rw [value, show a.flag = .atom (.t a.r.z {a.f.ϖ} a.r.θ) from rfl,
      ← expandSingleBal_eval s true _ L.val]; rfl
  have eShift : value s L.val false a.shifted = P := by
    rw [value, show a.shifted = .atom (.t T.o {a.f.ϖ} (a.f.g + a.r.θ)) from rfl,
      ← expandSingleBal_eval s false _ L.val]; rfl
  rw [eFlag, eShift]
  simp only [w689164.w148012] at c₁' join
  dsimp only [R, S] at *
  linarith only [join, meet, tri, via, f₁, f₂, f₃, f₄, c₁', c₂', direct]

private lemma sqrt_sum_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 ?_
  rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem relative_split (h : Bounded T s.base k) (hd : s.δ ≤ 1) (ho : OriginBound T a₀)
    (hP_sup : isSupOnly a.f.P = true) (htP : TightExpr T a.f.P)
    (hω1 : ∃ β : G.w036615 T.dep, 1 ≤ a.r.ω (G.w036615.v153197 β))
    (hup : 0 ≤ ε_up) (hlow : 0 ≤ ε_low) (hadd : 0 ≤ ε_add)
    (hws : 82 * (w756867 a.f.P + 3) ≤ w_single) :
    (dp a.r.z a.f.ϖ * a.f.g - a.r.γ) *
      w919496.rel (value s L.val true (a.src a₀)) (value s L.val false a.target) ≤
    dp a.r.z a.f.ϖ * a.f.g *
      (w919496.rel (value s L.val true (a.src a₀)) (value s L.val false a.f.P) +
       w919496.rel (value s L.val true (a.src a₀)) (value s L.val true a.flag)) +
      (((66 * w756867 a.f.P + 1000 : ℕ) : ℝ) * ε_up +
        ((9 * w756867 a.f.P + 600 : ℕ) : ℝ) * ε_low +
        ((33 * w756867 a.f.P + 600 : ℕ) : ℝ) * ε_add +
        ε_fac + ε_liou) / s.base.N := by
  let S_expr := expandBal T s true (a.src a₀)
  let P_expr := expandSupDedup T s false a.f.P
  let O_expr := expandSingleBal T s false (.t T.o {a.f.ϖ} (a.f.g + a.r.θ))
  let C_expr := expandSingleBal T s false (.c a.r.ω a.r.γ)
  let T_expr := (P_expr ⊓ O_expr) ⊔ C_expr
  have hm1_pos : 1 ≤ w756867 a.f.P := w560388.w779380.w548518 a.f.P
  have hS_ok : S_expr.v783589 (TightRegular T k (some a.r.z)) :=
    expandBal_tightRegular a.card h hd (show TightExpr T (a.src a₀) from trivial) (a.src_ok h hd ho)
  have hP_ok : P_expr.v783589 (TightRegular T k none) :=
    expandSupDedup_tightRegular a.card h hd htP (a.body_ok h hd)
  have hO_ok : O_expr.v783589 (TightRegular T k none) :=
    expandSingleBal_tightRegular a.card h hd
      (show TightExpr T (.atom (.t T.o {a.f.ϖ} (a.f.g + a.r.θ))) from trivial) (a.shift_ok h hd)
  have hT_orig := a.target_ok h hd
  rw [a.split] at hT_orig
  have hC_ok : C_expr.v783589 (TightRegular T k none) :=
    expandSingleBal_tightRegular a.card h hd hω1 hT_orig.2
  have hT_ok : T_expr.v783589 (TightRegular T k none) := ⟨⟨hP_ok, hO_ok⟩, hC_ok⟩
  have wS' : w756867 S_expr = 82 := (singleBal_count_cost a.card s true _).1
  have cS' : treeCost S_expr ≤ 183 := (singleBal_count_cost a.card s true _).2
  obtain ⟨wP, cP⟩ := supDedup_count_cost a.card s false a.f.P
  obtain ⟨wO, cO⟩ := singleBal_count_cost a.card s false (.t T.o {a.f.ϖ} (a.f.g + a.r.θ))
  obtain ⟨wC, cC⟩ := singleBal_count_cost a.card s false (.c a.r.ω a.r.γ)
  have wO' : w756867 O_expr = 82 := wO
  have wC' : w756867 C_expr = 82 := wC
  have wT' : w756867 T_expr = 33 * w756867 a.f.P + 213 := by
    change (w756867 P_expr + w756867 O_expr) + w756867 C_expr = _
    rw [wP, wO', wC']
  have sum_le : w756867 S_expr + w756867 T_expr ≤ w_single := by
    rw [wS', wT']; omega
  have eS : S_expr.eval L.val = value s L.val true (a.src a₀) :=
    eval_expandBal s true (a.src a₀) L.val
  have eP : P_expr.eval L.val = value s L.val false a.f.P :=
    expandSupDedup_eval s false hP_sup L.val
  have eO : O_expr.eval L.val = value s L.val false a.shifted :=
    expandSingleBal_eval s false (.t T.o {a.f.ϖ} (a.f.g + a.r.θ)) L.val
  have eT : T_expr.eval L.val = value s L.val false a.target := by
    change (P_expr.eval L.val ⊓ O_expr.eval L.val) ⊔ C_expr.eval L.val = _
    rw [eP, eO, expandSingleBal_eval s false (.c a.r.ω a.r.γ) L.val, value, a.split]
    rfl
  have liouville := L.w060706 _ a.mem S_expr T_expr
    (hS_ok.mono fun _ v => v.toTightAllowed) (hT_ok.mono fun _ v => v.toTightAllowed)
    (hS_ok.mono fun _ v => v.1.2) (hT_ok.mono fun _ v => v.1.2) sum_le
    (fun β => by
      rw [eS]
      exact (le_box L.val s true (a.src a₀)).trans (w403962.w300987.w005712 T s.base L.val β))
    (by rw [eS, eT]; exact a.cap L.val s a₀)
  simp only [a.factor, List.map_singleton, List.sum_singleton] at liouville
  rw [eS, eT] at liouville
  -- Slope lower bound on S_expr
  have sx := L.slope_lower (some a.r.z) S_expr hS_ok (by omega)
  rw [eS, wS'] at sx
  -- Telescoping bound on io P O - Ψ none T
  have htel := L.io_target_upper hadd P_expr O_expr C_expr (innerTree T s a.f.P)
    (O_bal T.dep s) rfl (innerTree_lean a.card s a.f.P) hP_ok hO_ok hC_ok (by
    rw [wP, wO', wC']; omega)
  change L.io (P_expr.eval L.val) (O_expr.eval L.val) - L.Ψ none (T_expr.eval L.val) +
    leafMass (L.credit none) P_expr ≤ _ at htel
  have credits : 24 * (w756867 a.f.P : ℝ) * ε_low ≤ leafMass (L.credit none) P_expr :=
    SplitLatticeData.discount L a.card a.f.P
  rw [eP, eO, eT, wP, wO', wC'] at htel
  -- Charged bound keeping io P O explicit
  let X := value s L.val true (a.src a₀)
  let P := value s L.val false a.f.P
  let O := value s L.val false a.shifted
  let K_val := value s L.val false a.target
  let Y := value s L.val true a.flag
  have trans := a.translated_split L h hd hup hadd (by omega)
  have sub := L.w699220 _ a.mem _ a.fmem X (P ⊓ O) K_val
  have free := L.w101339 _ a.mem _ a.fmem (P ⊓ O) K_val
  have inc : P ⊓ O ≤ K_val := a.body_le L.val s
  rw [show w919496.rel (P ⊓ O) K_val = 0 by simp [w919496.rel, inf_eq_left.mpr inc],
    mul_zero] at free
  have meet0 := L.w144267 _ a.mem _ a.fmem P_expr O_expr X
  rw [eP, eO] at meet0
  have tri := L.w699220 _ a.mem _ a.fmem X Y O
  have below := L.w101339 _ a.mem _ a.fmem X P
  have above := L.w101339 _ a.mem _ a.fmem X Y
  -- Numeric consolidation of the treeCost + sqrt coefficients
  set m : ℝ := (w756867 a.f.P : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hsq33 : Real.sqrt (33 : ℝ) ≤ 575 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 575 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hrad_49 : Real.sqrt (33 * m + 49) ≤ 575 / 100 * Real.sqrt m + 7 := by
    refine (sqrt_sum_le (33 * m) 49 (by positivity) (by norm_num)).trans ?_
    rw [Real.sqrt_mul (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith [Real.sqrt_nonneg m]
  have hrad_131 : Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ)) ≤
      575 / 100 * Real.sqrt m + 12 := by
    rw [show ((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) = 33 * m + 131 by
      dsimp only [m]; push_cast; ring]
    refine (sqrt_sum_le (33 * m) 131 (by positivity) (by norm_num)).trans ?_
    have h131 : Real.sqrt (131 : ℝ) ≤ 12 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_mul (by norm_num)]
    nlinarith [Real.sqrt_nonneg m]
  have hrad_213 : Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) + (82 : ℕ)) ≤
      575 / 100 * Real.sqrt m + 15 := by
    rw [show ((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) + (82 : ℕ) = 33 * m + 213 by
      dsimp only [m]; push_cast; ring]
    refine (sqrt_sum_le (33 * m) 213 (by positivity) (by norm_num)).trans ?_
    have h213 : Real.sqrt (213 : ℝ) ≤ 15 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_mul (by norm_num)]
    nlinarith [Real.sqrt_nonneg m]
  let U := innerTree T s a.f.P
  have bundle : treeCost P_expr - 22/100 * treeCost U ≤
      78/100 * (8394 / 100 * m - 1459/100 * Real.sqrt m) + 104 + (575/100 * Real.sqrt m + 7) := by
    let V := (O_bal T.dep s : w689164 (Atom T))
    have hsep : treeCost P_expr = treeCost U + treeCost V + Real.sqrt (w756867 P_expr) := by
      change _ = _ + Real.sqrt ((w756867 U + w756867 V : ℕ) : ℝ)
      rw [Nat.cast_add]; rfl
    have cV : treeCost V ≤ 104 := (O_bal_count_cost a.card s).2
    rw [wP] at hsep
    change treeCost P_expr ≤ 8394 / 100 * m - 1459/100 * Real.sqrt m + 104 +
      Real.sqrt (33 * m + 49) at cP
    dsimp only [m] at *
    push_cast at hsep
    linarith only [hsep,cP,cV,hrad_49]
  have hup_coeff :
      268 + treeCost S_expr +
        (Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ)) +
         Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) + (82 : ℕ)) +
         (treeCost P_expr - 22/100 * treeCost U) + treeCost O_expr + treeCost C_expr) ≤
      ((66 * w756867 a.f.P + 1000 : ℕ) : ℝ) := by
    have hsm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsq_nn := sq_nonneg (Real.sqrt m - 6)
    push_cast
    change _ ≤ 66 * m + 1000
    push_cast at hrad_131 hrad_213
    nlinarith only [bundle,hrad_131,hrad_213,cS',cO,cC,hsm2,hsq_nn,hm0,Real.sqrt_nonneg m]
  have hup_mul := mul_le_mul_of_nonneg_right hup_coeff hup
  have hup_exp : (268 + treeCost S_expr +
        (Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ)) +
         Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) + (82 : ℕ)) +
         (treeCost P_expr - 22/100 * treeCost U) + treeCost O_expr + treeCost C_expr)) * ε_up =
      268 * ε_up + treeCost S_expr * ε_up +
        (Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ)) +
         Real.sqrt (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) + (82 : ℕ)) +
         (treeCost P_expr - 22/100 * treeCost U) + treeCost O_expr + treeCost C_expr) * ε_up := by ring
  rw [hup_exp] at hup_mul
  have hlow_eq : (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) + (82 : ℕ)) * (ε_low + ε_add) +
      ((82 : ℕ) : ℝ) * ε_low + (((82 : ℕ) : ℝ) - 1) * ε_add + 115 * (ε_low + ε_add) -
      24 * (w756867 a.f.P : ℝ) * ε_low ≤
      ((9 * w756867 a.f.P + 600 : ℕ) : ℝ) * ε_low +
        ((33 * w756867 a.f.P + 600 : ℕ) : ℝ) * ε_add := by
    have hm1 : (((33 * w756867 a.f.P + 49 : ℕ) : ℝ) + (82 : ℕ) + (82 : ℕ)) = 33 * m + 213 := by
      dsimp only [m]; push_cast; ring
    have hm2 : ((33 * w756867 a.f.P + 600 : ℕ) : ℝ) = 33 * m + 600 := by
      dsimp only [m]; push_cast; ring
    rw [hm1, hm2]
    dsimp only [m]
    push_cast
    nlinarith [hm0, hlow, hadd]
  change (dp a.r.z a.f.ϖ * (a.f.g * s.base.N) - a.r.γ * s.base.N) * w919496.rel X K_val ≤
    L.w899098 a.r a.f X K_val - L.Ψ (some a.r.z) X - L.Ψ none K_val + ε_liou at liouville
  rw [← sub_le_iff_le_add', le_div_iff₀ s.base.w161285]
  have hlhs_ring : ((dp a.r.z a.f.ϖ * a.f.g - a.r.γ) * w919496.rel X K_val -
      dp a.r.z a.f.ϖ * a.f.g * (w919496.rel X P + w919496.rel X Y)) * s.base.N =
    (dp a.r.z a.f.ϖ * (a.f.g * s.base.N) - a.r.γ * s.base.N) * w919496.rel X K_val -
      dp a.r.z a.f.ϖ * (a.f.g * s.base.N) * w919496.rel X P -
      dp a.r.z a.f.ϖ * (a.f.g * s.base.N) * w919496.rel X Y := by ring
  rw [hlhs_ring]
  dsimp only [X, P, O, K_val, Y] at liouville sx htel sub free meet0 tri below above trans ⊢
  dsimp only [m] at credits
  dsimp only [U] at hup_mul
  linear_combination credits + liouville + sx + htel + sub + free + meet0 + tri + below + above + trans + hup_mul + hlow_eq

section Realize
variable {p q : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
variable {ζ : w075803.w745122 W T.n} {σ : ℝ}
variable {X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)}
variable {y y' : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}

theorem realized_bal (low : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (b : Bool) (x : Expr T) :
    Volume.realize s (@ζ) X σ y' x =
      ((expandBal T s b x).map (G.v995607.map fun v : w541061.w300491 T => sites T p y' v.1)).eval
        (G.w616971 (@ζ) X σ) := by
  rw [realized low b x, eval_map_comp, eval_map_comp]
  exact (eval_expandBal s b x _).symm

theorem distance_split_bal (low : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (fit : L.FitsMod (a.listBal s a₀) (@ζ) σ X (sites T p y') δ_red)
    (b : Bool) (x : Expr T)
    (hx : (expandBal T s true (a.src a₀) ⊓ expandBal T s b x) ∈ a.listBal s a₀) :
    |w919496.rel (value s L.val true (a.src a₀)) (value s L.val b x) -
      w919496.rel (Volume.realize s (@ζ) X σ y' (a.src a₀))
        (Volume.realize s (@ζ) X σ y' x)| ≤
      ((164 + w756867 (expandBal T s b x) : ℕ) : ℝ) * (4821 * δ_red) ∧
    w919496.rel (value s L.val true (a.src a₀)) (value s L.val b x) -
      w919496.rel (Volume.realize s (@ζ) X σ y' (a.src a₀))
        (Volume.realize s (@ζ) X σ y' x) ≤
      82 * (4821 * δ_red) + ((82 + w756867 (expandBal T s b x) : ℕ) : ℝ) * (δ_red / 500) := by
  let S := expandBal T s true (a.src a₀)
  let B := expandBal T s b x
  have hs : S ∈ a.listBal s a₀ := List.mem_cons_self
  have eq1 : w756867 S = 82 := (singleBal_count_cost a.card s true _).1
  have eq2 : w756867 (S ⊓ B) = 82 + w756867 B := by
    change w756867 S + w756867 B = _
    rw [eq1]
  have e₁ := fit _ hs
  have e₂ := fit _ hx
  rw [eq1] at e₁
  rw [eq2] at e₂
  have evS : S.eval L.val = value s L.val true (a.src a₀) := eval_expandBal s true (a.src a₀) L.val
  have evSB : (S ⊓ B).eval L.val = value s L.val true (a.src a₀) ⊓ value s L.val b x :=
    congrArg₂ (· ⊓ ·) evS (eval_expandBal s b x L.val)
  have rS := realized_bal (ζ := @ζ) (X := X) (σ := σ) (s := s) low true (a.src a₀)
  have rB := realized_bal (ζ := @ζ) (X := X) (σ := σ) (s := s) low b x
  dsimp only [S] at e₁
  rw [evS, ← rS] at e₁
  have ev₂ : ((S ⊓ B).map (G.v995607.map fun v : w541061.w300491 T => sites T p y' v.1)).eval
      (G.w616971 (@ζ) X σ) = Volume.realize s (@ζ) X σ y' (a.src a₀) ⊓
        Volume.realize s (@ζ) X σ y' x := congrArg₂ (· ⊓ ·) rS.symm rB.symm
  rw [evSB, ev₂] at e₂
  constructor
  · refine (w403962.w402382 (value s L.val true (a.src a₀)) (value s L.val b x) _ _
      ((82 : ℕ) * (4821 * δ_red)) (((82 + w756867 B : ℕ) : ℝ) * (4821 * δ_red)) e₁.1 e₂.1).trans_eq ?_
    push_cast
    ring
  · change _ ≤ 82 * (4821 * δ_red) + ((82 + w756867 B : ℕ) : ℝ) * (δ_red / 500)
    have hs₁ := (abs_le.mp e₁.1).2
    have hs₂ := e₂.2
    unfold w919496.rel
    push_cast at hs₁ hs₂ ⊢
    linarith only [hs₁, hs₂]

private theorem perturb_split_diff {c γ g_max diff_max u₁ u₂ u₃ v x y z x' y' z' : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ g_max) (hdiff : |c - γ| ≤ diff_max)
    (hx : |x - x'| ≤ u₁) (hy : y - y' ≤ u₂) (hu₂ : 0 ≤ u₂) (hz : |z - z'| ≤ u₃)
    (h : (c - γ) * x ≤ c * (y + z) + v) :
    (c - γ) * x' ≤ c * (y' + z') + (v + diff_max * u₁ + g_max * (u₂ + u₃)) := by
  have hg0 : 0 ≤ g_max := hc0.trans hc1
  have hd0 : 0 ≤ diff_max := (abs_nonneg _).trans hdiff
  have shift (p q a0 b0 : ℝ) (ha : 0 ≤ a0) (hp : |p| ≤ a0) (hq : |q| ≤ b0) :
      p * q ≤ a0 * b0 :=
    (le_abs_self _).trans ((abs_mul p q).le.trans (mul_le_mul hp hq (abs_nonneg _) ha))
  have h1 := shift (γ - c) (x - x') diff_max u₁ hd0 (by rwa [abs_sub_comm]) hx
  have h2 := (mul_le_mul_of_nonneg_left hy hc0).trans (mul_le_mul_of_nonneg_right hc1 hu₂)
  have h3 := shift c (z - z') g_max u₃ hg0 (by rwa [abs_of_nonneg hc0]) hz
  linarith only [h, h1, h2, h3]

theorem transferSplit {η g_max diff_max : ℝ} (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (ho : OriginBound T a₀) (hj : 0 < J)
    (hP_sup : isSupOnly a.f.P = true) (htP : TightExpr T a.f.P)
    (hω1 : ∃ β : G.w036615 T.dep, 1 ≤ a.r.ω (G.w036615.v153197 β))
    (hup : 0 ≤ ε_up) (hlow : 0 ≤ ε_low) (hadd : 0 ≤ ε_add)
    (hws : 82 * (w756867 a.f.P + 3) ≤ w_single)
    (hfg : a.f.g ≤ g_max)
    (hdiff : |costs T y J a.r.z a.f.ϖ * a.f.g - a.r.γ| ≤ diff_max)
    (adm : w077423 T D J q y e)
    (lift : ∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v))
    (L : SplitLatticeData T s.base k (costs T y J) w_single ε_up ε_low ε_add ε_fac ε_liou)
    (fit : L.FitsMod (a.listBal s a₀) (@ζ) σ X (sites T p y') δ_red)
    (hδ : 0 ≤ δ_red)
    (pay : (((66 * w756867 a.f.P + 1000 : ℕ) : ℝ) * ε_up +
        ((9 * w756867 a.f.P + 600 : ℕ) : ℝ) * ε_low +
        ((33 * w756867 a.f.P + 600 : ℕ) : ℝ) * ε_add +
        ε_fac + ε_liou) / s.base.N +
      diff_max * (((33 * w756867 a.f.P + 377 : ℕ) : ℝ) * (4821 * δ_red)) +
      g_max * (((33 * w756867 a.f.P + 131 + 328 * 4821 * 500 : ℕ) : ℝ) * (δ_red / 500)) ≤ η) :
    w903476 T a₀ (fun x x' => w919496.rel (Volume.realize s (@ζ) X σ y' x)
      (Volume.realize s (@ζ) X σ y' x')) (costs T y J) 0 η := by
  have low := w403962.w300987.w732879 T D J q y e p y' h.wf adm lift
  have close := a.distance_split_bal L low fit
  obtain ⟨_, _, _, _, _, _, weights⟩ := w303583 T h.wf k h.k _ a.mem
  obtain ⟨pos, le⟩ := w403962.w300987.w308184 T D J q y e h.wf hj adm _ a.mem _ a.fmem
  have fp := (weights _ a.fmem).1
  have d_tgt := close false a.target (by simp [listBal])
  rw [a.targetBal_count (s := s) hP_sup] at d_tgt
  have d_body := close false a.f.P (by simp [listBal])
  have hB : w756867 (expandBal T s false a.f.P) = 33 * w756867 a.f.P + 49 := by
    rw [expandBal_eq_supDedup s false hP_sup]
    exact (supDedup_count_cost a.card s false a.f.P).1
  rw [hB] at d_body
  have d_flag := close true a.flag (by simp [listBal])
  have hF : w756867 (expandBal T s true a.flag) = 82 := (singleBal_count_cost a.card s true _).1
  rw [hF] at d_flag
  have main := perturb_split_diff (mul_nonneg pos fp) ((mul_le_of_le_one_left fp le).trans hfg)
    hdiff d_tgt.1 d_body.2 (by positivity) d_flag.1 (a.relative_split L h hd ho hP_sup htP hω1 hup hlow hadd hws)
  have eq1 : ((164 + (33 * w756867 a.f.P + 213) : ℕ) : ℝ) =
      ((33 * w756867 a.f.P + 377 : ℕ) : ℝ) := by push_cast; ring
  have eq2 : 82 * (4821 * δ_red) + ((82 + (33 * w756867 a.f.P + 49) : ℕ) : ℝ) * (δ_red / 500) +
      ((164 + 82 : ℕ) : ℝ) * (4821 * δ_red) =
      ((33 * w756867 a.f.P + 131 + 328 * 4821 * 500 : ℕ) : ℝ) * (δ_red / 500) := by push_cast; ring
  rw [eq1, eq2] at main
  intro r hr
  rw [a.single, List.mem_singleton] at hr
  subst r
  simp only [a.factor, List.map_singleton, List.sum_singleton, sub_zero]
  exact main.trans (add_le_add le_rfl pay)

end Realize
end Test
end ErdosWoods.Three.Charts
