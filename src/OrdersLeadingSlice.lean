import OrdersBlockLayers

/-!
# Bounding a row block by observing its leading restriction

A reading below the separating height sees the leading block plus
parts of earlier blocks whose flag readings are already present.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {V : α → r → 𝓞 K} {U : γ → r → 𝓞 K} {q : α → ℕ} {o : γ → ℕ}

open OAI.NumberTheory.Transcendence.Arith ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {m : ℕ} [NeZero m]

variable {S : Finset (Jets.Slot p K)} {l h : List (Jets.Slot p K)}
variable {f : Strip b} {c : 𝓞 K}
variable {F : Jets.Slot p K → Pairing P.R}


def leadTest (F : Jets.Slot p K → Pairing P.R)
    (l h : List (Jets.Slot p K)) (n : ℕ) (g : Strip b) (c : 𝓞 K) :=
  ((gallery T I F l h n g).pull (literals T (Rows n))).pull
    (times (Rows n) (p.val^b.n) c)

theorem leadTest_member (hs : s.1 ≤ b.shifts) (i : Rows n)
    {v : Rows n → 𝓞 K} (he : P.of ∘ v = P.of c • rho n (F s) i) (f : Strip b) :
    exposure T I s (order l h s i) v f ≤ leadTest T I F l h n f c := by
  rw [exposure,he,leadTest,represent]
  apply pull_mono
  refine le_trans ?_ (pull_mono _ (gallery_rows T I hs F l h n f))
  rw [rows_mul]
  exact read_le_rows T I s (P.of c • rho n (F s)) _ f i

variable (A : (a : β) → Matrix (Rows (N a)) (Rows (N a)) (𝓞 K))
variable {B : (a : β) → Matrix (Rows (N a)) (Rows (N a)) P.R}
variable {a : β}
variable {V : Jets.Slot p K → Rows (N a) → Column N → 𝓞 K}

theorem block_bottom (hi : ∀ k, B k * (A k).map P.of = 1)
    (hs : ∀ s ∈ S, s.1 ≤ b.shifts) (d : Column N → ℝ)
    (hd : ∀ k : Column N, k.1 < a → f.Ceil (d k))
    (hl : ∀ s ∈ S, ∀ i, 0 < order l h s i → ∀ k : Column N, a < k.1 → V s i k = 0)
    (he : ∀ s ∈ S, ∀ i, 0 < order l h s i →
      P.of ∘ (fun j => V s i ⟨a,j⟩) = P.of c • rho (N a) (F s) i) :
    blockView T I S l h V f ≤
      (leadTest T I F l h (N a) f c).pull (project N a (fun _ => ModO K (p.val^b.n))) ⊔
      listen I (Column N) (p.val^b.n) (Matrix.blockDiagonal' A) d := by
  refine Finset.sup_le fun s hs' => Finset.sup_le fun i _ => ?_
  rcases Nat.eq_zero_or_pos (order l h s i) with hz|hz
  · rw [hz,exposure,read,T.jet_zero I (hs s hs'),pull_bot,pull_bot]
    exact bot_le
  refine (exposure_leading T I A s _ a (V s i) (hl s hs' i hz) d hd hi).trans ?_
  exact sup_le_sup (pull_mono _ (leadTest_member T I (hs s hs') i (he s hs' i hz) f)) le_rfl

private theorem swallow {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {D E : BProbe L I X} {U V : BProbe L I Y} {k : ∀ i, X i →+ Y i}
    (h : D ≤ U.pull k ⊔ E) (he : V.pull k ≤ E) :
    D.defect E ≤ U.defect V := by
  have hl : V.pull k ⊔ E ≤ E := sup_le he le_rfl
  exact (defect_mono h hl).trans ((defect_sup_right _ _ _).trans (defect_pull_le _ _ _))

theorem block_price (hi : ∀ k, B k * (A k).map P.of = 1)
    (hs : ∀ s ∈ S, s.1 ≤ b.shifts) (d : Column N → ℝ)
    (hd : ∀ k : Column N, k.1 < a → f.Ceil (d k))
    (hl : ∀ s ∈ S, ∀ i, 0 < order l h s i → ∀ k : Column N, a < k.1 → V s i k = 0)
    (he : ∀ s ∈ S, ∀ i, 0 < order l h s i →
      P.of ∘ (fun j => V s i ⟨a,j⟩) = P.of c • rho (N a) (F s) i)
    (hc : ∀ s ∈ l ++ h, s ∈ S) (hn : 2*(N a*l.length+h.length) ≤ b.n)
    (hf : f ≤ g) :
    (blockView T I S l h V g).defect
      (listen I (Column N) (p.val^b.n) (Matrix.blockDiagonal' A) d) ≤
        volumeWeight l h (N a) * (g.area-f.area) +
          (leadTest T I F l h (N a) f c).defect
            (listen I (Rows (N a)) (p.val^b.n) (A a) (fun i => d ⟨a,i⟩)) := by
  refine (defect_triangle _ (blockView T I S l h V f) _).trans (add_le_add
    (block_raise T I hc hs hn V hf) ?_)
  exact swallow I (block_bottom T I A hi hs d hd hl he) (listen_project I A d a)

#print axioms block_price
end ErdosWoods.Comparison.Orders.Jet
