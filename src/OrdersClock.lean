import OrdersLadderBuild

/-!
# Clocks for all the completion periods and the disjointness period
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}


structure Clock (K : Type) [Field K] [NumberField K] (D k : ℕ) (ε : ℝ) where
  site : Option (Fin (k+1)) → FinPlace K
  free (j) : Free (site j)
  safe (j) : (site j).resPrime.val.Coprime D
  moves : Phase.Moves (fun j => Phase.period (site j)) ε

namespace Clock
open Filter

variable (C : Clock K D k ε)

def level (i : Fin (k+1)) := Phase.period (C.site (some i))
def peak := Phase.period (C.site none)

theorem level_pos (i : Fin (k+1)) : 0 < C.level i := Phase.period_pos _
theorem peak_pos : 0 < C.peak := Phase.period_pos _

def Resolves (M : Mesh ι) (D₀ : ℕ) (t : ℝ) :=
  2*M.high+1 ≤ C.level 0 ∧ ∀ j : Fin k,
    C.level j.castSucc + M.high + finrank ℚ K * (Runs.threshold K D₀ + t) ≤ C.level j.succ

theorem nested {C : Clock K (D*q) k (exp (-t))} (h : C.Resolves M D t)
    (P : Fin (k+1) → Finset ι) (a : Gal(K/ℚ))
    (hD : 0 < D) (hq : q.Prime) (ht : 0 ≤ t) :
    ∃ A : Ladder K (D*q) M P C.level (exp (-t)),
      (∀ j x, (A.R j).label x = a) ∧ 1 ≤ residual M P C.level 0 - M.high :=
  Ladder.build M P a hD hq ht h.1 h.2

theorem clocks (K : Type) [Field K] [NumberField K] (k : ℕ) (hD : 0 < D) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ) (w : Option (Fin (k+1)) → ℝ),
      q.Prime → (∀ i, 13*t*((k:ℝ)+3) ≤ w i) → (∀ i, 12*finrank ℚ K*w i ≤ exp t) →
      ∃ C : Clock K (D*q) k (exp (-t)),
        ∀ i, w i ≤ Phase.period (C.site i) ∧ Phase.period (C.site i) ≤ 12*finrank ℚ K*w i := by
  filter_upwards [Phase.select (ι:=Option (Fin (k+1))) K,tendsto_exp_atTop.eventually
    (eventually_ge_atTop (D.primeFactors.card+1:ℝ))] with t h ht
  intro q w hq hw h'
  have hs : ((insert q D.primeFactors).card:ℝ) ≤ exp t :=
    le_trans (by exact_mod_cast Finset.card_insert_le q D.primeFactors) ht
  have hl (i) : 13*t*(Fintype.card (Option (Fin (k+1)))+1:ℝ) ≤ w i := by
    simp only [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [hw i]
  obtain ⟨v,hv,hm⟩ := h w _ hs hl h'
  have safe (i) : (v i).resPrime.val.Coprime (D*q) := by
    have hp := (v i).resPrime.property
    have hi := (hv i).2.1
    rw [Finset.mem_insert,not_or,Nat.mem_primeFactors] at hi
    rw [hp.coprime_iff_not_dvd,hp.dvd_mul]
    exact not_or.mpr ⟨fun hd => hi.2 ⟨hp,hd,hD.ne'⟩,fun hd =>
        hi.1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)⟩
  exact ⟨⟨v,fun i => (hv i).1,safe,hm⟩,fun i => (hv i).2.2⟩

#print axioms clocks
end Clock
end ErdosWoods.Comparison.Orders.Tree.Tiling
