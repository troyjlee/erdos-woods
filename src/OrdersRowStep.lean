import OrdersPoweredRows

/-!
# Passing from bounded gaps for two rows to arbitrary degree

We allow a separate zero-degree case. It uses a unit frame and
a scalar denominator, with no positive flag or stability requirement.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
namespace Program
variable {U : Program K ι} {n : ℕ} {b : ι → ℕ} {σ : Gal(K/ℚ)}
variable {F : FinPlace K → Flag K (Rows n)} {P₀ : Set (Pole K (Rows n))}
variable {M : Pairing K} {x : K} {d : ℝ}

def gain (U : Program K ι) (b : ι → ℕ) (n : ℕ) :=
  U.ledger.target b + (n:ℝ) * (U.ledger.target U.q / 2)

def Rich (U : Program K ι) (n : ℕ) : Prop :=
  (n = 0 ∧ ∀ D : Band, U.HasBasis 0 D) ∨
    (0 < n ∧ 0 < U.ledger.target U.q ∧ ∃ ρ > U.ledger.target U.q / 2, U.Matches ρ)

def Often (S : Finset (FinPlace K)) (F : FinPlace K → Flag K (Rows n))
    (P₀ : Set (Pole K (Rows n))) (d : ℝ) (σ : Gal(K/ℚ)) : Prop :=
  ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ hg : 0 < g, ∃ (N : ℕ) (f : Fin N → ℝ),
    ∀ᶠ t in atTop, ∃ i, ShortRows S F P₀ d σ (logBand hg (t+f i))

theorem Compatible.often_at (h : U.Compatible b n F P₀ σ)
    {t : ℝ} (basis : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ hg : 0 < g,
      ∃ (N : ℕ) (f : Fin N → ℝ),
        ∀ᶠ s in atTop, ∃ i, U.HasBasis d (logBand hg (s+f i)))
    (size : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ hg : 0 < g, ∀ᶠ s in atTop,
      n*log 2-U.ledger.total b (logBand hg s) ≤ -(logBand hg s).hi * (t-n*d)) :
    Often U.S F P₀ t σ := by
  obtain ⟨B,hB⟩ := h.permitted
  filter_upwards [basis,size] with g good cheap
  intro hg
  obtain ⟨N,f,hf⟩ := good hg
  refine ⟨N,f,?_⟩
  have large : ∀ᶠ s in atTop, ∀ i,
      B ≤ exp (s+f i) ∧
        n*log 2-U.ledger.total b (logBand hg (s+f i)) ≤
          -(logBand hg (s+f i)).hi * (t-n*d) :=
    eventually_all.mpr fun i =>
      (tendsto_atTop_add_const_right _ (f i) tendsto_id).eventually
        ((tendsto_exp_atTop.eventually (eventually_ge_atTop B)).and (cheap hg))
  filter_upwards [hf,large] with s more long
  obtain ⟨i,hi⟩ := more
  refine ⟨i,h.apply (hB _ (long i).1) hi ?_⟩
  linarith only [(long i).2]

theorem Compatible.often (h : U.Compatible b n F P₀ σ)
    (hp : Ledger.Distribution) (hr : U.Rich n) {a : ℝ} (ha : a < 1) :
    Often U.S F P₀ (a*U.gain b n) σ := by
  rcases hr with ⟨rfl,unit⟩|⟨hn,pos,ρ,hr,hs⟩
  · refine h.often_at (d:=0) ?_ ?_
    · exact .of_forall fun _ _ =>
        ⟨1,fun _ => 0,.of_forall fun _ => ⟨0,unit _⟩⟩
    by_cases hb : U.ledger.target b = 0
    · filter_upwards with g hg
      filter_upwards with s
      have ht : 0 ≤ U.ledger.total b (logBand hg s) := Finset.sum_nonneg fun i _ =>
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => (prime_log_pos _).le)
      simpa [gain,hb] using ht
    have hp' := lt_of_le_of_ne (U.ledger.nonneg b) (Ne.symm hb)
    simpa [gain] using U.ledger.top b hp (mul_lt_of_lt_one_left hp' ha) 0
  have hgain : 0 < U.gain b n := add_pos_of_nonneg_of_pos (U.ledger.nonneg _)
    (mul_pos (Nat.cast_pos.mpr hn) (half_pos pos))
  let u := U.ledger.target U.q/2
  have dh : ∀ᶠ d in 𝓝[<] u,
      0 < d ∧ U.ledger.target U.q < ρ+d ∧ a * U.gain b n - n*d < U.ledger.target b := by
    refine eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds (half_pos pos)).and ?_)
    have h₁ : ∀ᶠ d in 𝓝 u, U.ledger.target U.q < ρ+d :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by unfold u; linarith)
    refine h₁.and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
    exact sub_lt_iff_lt_add.mpr (mul_lt_of_lt_one_left hgain ha)
  obtain ⟨d,hd,hd',hl,cheap⟩ := ((show ∀ᶠ d in 𝓝[<] u, d < u from self_mem_nhdsWithin).and dh).exists
  exact h.often_at (U.two hp hs hd'.le hd hl) (U.ledger.top b hp cheap _)

end Program
#print axioms Program.Compatible.often
end ErdosWoods.Comparison.Orders.Discount
