import SelectedCascadeScene

/-! Averaging calibrated first-state expenses. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open Gauss Filter Topology Asymptotic PowerPrice Sensor

namespace Carriers
variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {e : K →+* F} {S : Gauss.System e} (Z : Zoom S)
  [Finite X] [Nonempty X] {A : Env X} [Fintype J] [Fintype D] {N : ℕ}
  (P : Mux K A J D N) (act : D → Bool)
open Ledger Profile

private theorem from_budget {I Θ : Type} [Fintype Θ] [Nonempty Θ] {u : Ultrafilter I}
    {f : Θ → I → ℝ} {g : I → ℝ} {b : Asymptotic u} {c : Θ → ℝ} {d h ε : ℝ}
    (hf : ∀ σ, mk u (f σ) - b - const u (c σ) ≤ const u ε)
    (hg : const u (d - ε) ≤ mk u g - b)
    (he : 0 < ε) : ∀ᶠ j in u,
    (𝔼 σ, (f σ j - g j)) + h ≤ (𝔼 σ, c σ) - d + h + 3*ε := by
  have h' (σ) : mk u (fun j => f σ j - g j) ≤ const u (c σ - d + 2*ε) := by
    have hj := hf σ
    rw [mk_sub, two_mul, map_add, map_add, map_sub]
    rw [map_sub] at hg
    calc
      _ = (mk u (f σ) - b - const u (c σ)) - (mk u g - b) + const u (c σ) := by abel
      _ ≤ const u ε - (const u d - const u ε) + const u (c σ) :=
        add_le_add (sub_le_sub hj hg) le_rfl
      _ = _ := by abel
  filter_upwards [eventually_all.mpr fun σ => mk_le.mp (h' σ) ε he] with j hj
  have h₀ := expect_le_expect (s := univ) fun σ _ =>
    show f σ j - g j ≤ c σ - d + 2*ε + ε from hj σ
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const] at h₀ ⊢
  linarith only [h₀]

variable {v : FinPlace K} {κ α a ε T : ℝ}

def book (v : FinPlace K) (κ : ℝ) (β : D → Fin (N+1) → ℝ) : P.Schedule v 0 where
  h := 1
  pos := one_pos
  δ := P.discount κ
  β := β

def row (G : Score P F) (n : ℕ) (T : ℝ) :=
  (G.U n).signal (build P act e T n) S.arena S.cold (G.w n)

def Certified (v : FinPlace K) (hk : 0 < κ) (β : (K →+* ℂ) → D → Fin (N+1) → ℝ)
    (α a T : ℝ) : Prop :=
  ∃ G : (K →+* ℂ) → Score P F,
    (∀ σ, (G σ).Funds Z (book P v κ (β σ)) T) ∧
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < (n : ℝ),
       Beam.Ready (P.score 1 T 0 0) P.weight α (build P act e T n) S hn hk
         (fun σ => row (S:=S) P act (G σ) n T) a

def toll (β : D → Fin (N+1) → ℝ) :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * β i j

variable [Bose] [Profiles] [Costs]


theorem collect (hS : S.Valid) (hn : 0 < N) (hk : 0 < κ) (hε : 0 < ε)
    {β : (K →+* ℂ) → D → Fin (N+1) → ℝ}
    (hg : Near (frozen Z (fun n => build P act e T n) (P.score 1 T 0 0) -
      bench Z P v T) (P.cost (Z.coldLab v) 0) ε)
    (he : ∀ σ, settled (book P v κ (β σ)) T ε)
    (hy : Certified Z P act v hk β α a T) :
    Beam.Landing Z (fun n => build P act e T n) (P.score 1 T 0 0) P.weight α hk
      (P.cost (Z.coldLab v) (P.discount κ) - P.cost (Z.coldLab v) 0 +
        κ * a - (𝔼 σ, toll P (β σ)) + 3*ε) := by
  obtain ⟨G,hG,h⟩ := hy
  have h' (σ) : (G σ).stake Z T - bench Z P v T -
      const Z.U (P.cost (Z.coldLab v) (P.discount κ) - toll P (β σ)) ≤ const Z.U ε := by
    simpa only [Mux.correction, book, Win.slope_zero, add_zero, toll] using
      (G σ).quote hS (hG σ) rfl hn (he σ)
  refine ⟨fun _ => _,(mk_const _ _).le, ?_⟩
  have h₀ := from_budget (h:=κ*a) h' hg.lower hε
  rw [expect_sub_distrib, Fintype.expect_const] at h₀
  filter_upwards [h₀, Z.tendsto_b.eventually h] with j hj hp

  refine ⟨_,_,hp (Z.b_pos_real _),hj.trans_eq ?_⟩
  ring

#print axioms collect
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
