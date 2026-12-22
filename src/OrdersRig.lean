import OrdersPrimeChain
import OrdersDyadic
import OAI.NumberTheory.Beal.Residue.Norm

/-!
# One uniformizer and one auxiliary place for all widths

The factors of D govern the low digits. A separate place not dividing D
carries the residue projection of the short vectors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}

abbrev site (L : Low K D) (v : FinPlace K) : Option L.ι → FinPlace K
  | none => v
  | some i => L.v i

structure Rig (L : Low K D) (v : FinPlace K) where
  fresh : (D : 𝓞 K) ∉ v.asIdeal
  δ : 𝓞 K
  val : ∀ i, Uniform (site L v i) δ

theorem rig (L : Low K D) (hv : (D : 𝓞 K) ∉ v.asIdeal) : Nonempty (Rig L v) := by
  have hne (i : L.ι) : L.v i ≠ v := by
    rintro rfl
    apply hv
    simpa [Low.prime] using
      (Ideal.pow_le_pow_right (show 1 ≤ L.m i from L.pos i) (L.mem i))
  have hi : Function.Injective (site L v) := by
    rintro (⟨⟩|i) (⟨⟩|j) h
    · rfl
    · exact False.elim (hne j h.symm)
    · exact False.elim (hne i h)
    · rw [L.inj h]
  choose u hu using fun i => (site L v i).intValuation_exists_uniformizer
  obtain ⟨x,hx⟩ := exists_forall_sub_mem_ideal (s:=Finset.univ)
    (fun i => (site L v i).asIdeal) (fun _ => 2)
    (fun i _ => (site L v i).prime)
    (fun i _ j _ h he => hi.ne h (HeightOneSpectrum.ext he)) (fun i => u i)
  refine ⟨hv,x,fun i => ?_⟩
  unfold Uniform
  rw [←hu i]
  apply Valuation.map_eq_of_sub_lt
  rw [hu i]
  exact (((site L v i).intValuation_le_pow_iff_mem _ 2).mpr
    (hx i (Finset.mem_univ _))).trans_lt (WithZero.exp_lt_exp.mpr (by decide : -(2:ℤ)< -1))

theorem dvd_pow (L : Low K D) (n : ℕ) (x : 𝓞 K) :
    (D : 𝓞 K)^n ∣ x ↔ ∀ i, x ∈ L.prime i ^ (n*L.m i) := by
  rw [←Ideal.mem_span_singleton, ←Ideal.span_singleton_pow, L.factor,
    ←Finset.prod_pow, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [Low.prime,←pow_mul,Nat.mul_comm n]
  · intro i _ j _ h
    exact (HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow.pow

structure Widths where
  b : ℕ
  d : ℕ
  a : ℕ
  hb : 0 < b
  hd : 0 < d
  ha : 0 < a

namespace Widths
variable (W : Widths)

def span (L : Low K D) : Option L.ι → ℕ
  | none => W.d
  | some i => W.b*(W.a*L.m i)

theorem positive (L : Low K D) (i : Option L.ι) : 0 < W.span L i := by
  cases i with
  | none => exact W.hd
  | some i => exact Nat.mul_pos W.hb (Nat.mul_pos W.ha (L.pos i))

theorem bound (L : Low K D) (m : ℕ) (i : Option L.ι) :
    0 < Batch.size (W.span L i) m := by
  rw [Batch.size_eq]
  have := W.positive L i
  positivity

end Widths

namespace Rig
variable (R : Rig L v) (W : Widths)

def deck (m : ℕ) : Deck (Option L.ι) m where
  k := W.span L
  pos := W.positive L
  F i := Res (site L v i)
  D i := (((R.val i).base (W.bound L m i)).ramify W.hb).Cut (Batch.size (W.span L i) m)
  small i := ((R.val i).ramified W.hb (W.bound L m i)).finite
  p i := (R.val i).ramified W.hb (W.bound L m i)

def coeff (m : ℕ) (i : Option L.ι) (j : Fin W.b) :
    𝓞 K →+ (R.deck W m).D i :=
  (R.val i).project W.hb (W.bound L m i) j

theorem correct (m : ℕ) (i : Option L.ι) :
    Circuit.Correct (R.coeff W m i) (Digit.twist R.δ) :=
  (R.val i).correct _ _

#print axioms rig
#print axioms correct
end Rig
end ErdosWoods.Comparison.Orders.Tree.Residue
