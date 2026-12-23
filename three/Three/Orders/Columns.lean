import Three.Orders.Jet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Counting the unknown coefficients and the jet conditions -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

namespace Count
open Finset Module
variable {n d : ℕ} {g : K[X]} {w : Fin n → ℕ}

/-- An array of polynomials in X with possibly different degree limits. -/
abbrev Columns (K : Type*) [Field K] {n : ℕ} (w : Fin n → ℕ) :=
  (i : Fin n) → ↥(degreeLT K (w i))

local instance (m : ℕ) : FiniteDimensional K (degreeLT K m) :=
  Module.Finite.of_injective (degreeLTEquiv K m).toLinearMap (degreeLTEquiv K m).injective

theorem columnsFinite (K : Type*) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    FiniteDimensional K (Columns K w) := by unfold Columns; infer_instance

theorem dimension (K : Type*) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    finrank K (Columns K w) = ∑ i, w i := by
  unfold Columns
  rw [finrank_pi_fintype]
  refine sum_congr rfl fun i _ => ?_
  rw [(degreeLTEquiv K (w i)).finrank_eq,finrank_fintype_fun_eq_card,Fintype.card_fin]

def pack (K : Type*) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    Columns K w →ₗ[K] K[X][Y] where
  toFun a := ∑ i, monomial i.val (a i).val
  map_add' := by intros; simp only [Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,smul_sum,smul_monomial]

theorem get (a : Columns K w) (i : Fin n) :
    (pack K w a).coeff i.val = (a i).val := by
  change (∑ j, monomial j.val (a j).val).coeff i.val = _
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Fin.val_inj,sum_ite_eq',mem_univ,ite_true]

theorem pack_ne {a : Columns K w} (ne : a ≠ 0) : pack K w a ≠ 0 := by
  intro e
  apply ne
  funext i
  apply Subtype.ext
  rw [← get a i,e,coeff_zero]
  rfl

theorem controlled {a : Columns K w} (width : ∀ i, w i + p*i.val ≤ h+1) :
    Bound p h (pack K w a) := by
  intro i hi
  have lim : i < n := by
    by_contra! le
    apply hi
    change (∑ j, monomial j.val (a j).val).coeff i = 0
    rw [finsetSum_coeff]
    exact sum_eq_zero fun j _ => by rw [coeff_monomial,ite_eq_right (by omega)]
  let j : Fin n := ⟨i,lim⟩
  have t : (pack K w a).coeff i = (a j).val := get a j
  rw [t] at hi ⊢
  have u := (natDegree_lt_iff_degree_lt hi).mpr (mem_degreeLT.mp (a j).property)
  have v : w j + p*i ≤ h+1 := width j
  omega

/-- For a monic polynomial of degree m, vanishing to order d
costs at most m times the triangular number of d conditions. -/
def conditions (m d : ℕ) (i : Fin d) := (d-i.val)*m

def tests (s : K[X]) (d : ℕ) (hg : g.Monic) :
    K[X][Y] →ₗ[K] Columns K (conditions g.natDegree d) where
  toFun P i := ⟨modByMonicHom (g^(d-i.val)) ((P.comp (Y+C s)).coeff i.val),by
    rw [mem_degreeLT,modByMonicHom_apply]
    have eq := degree_modByMonic_lt ((P.comp (Y+C s)).coeff i.val) (hg.pow (d-i.val))
    rw [degree_eq_natDegree (hg.pow (d-i.val)).ne_zero,natDegree_pow] at eq
    exact eq⟩
  map_add' := by
    intro A B; funext i; apply Subtype.ext
    simp only [add_comp,coeff_add,map_add,Pi.add_apply,Submodule.coe_add]
  map_smul' := by
    intro t A; funext i; apply Subtype.ext
    simp only [smul_comp,coeff_smul,map_smul,RingHom.id_apply,Pi.smul_apply,Submodule.coe_smul]

theorem null {s : K[X]} {hg : g.Monic} (z : tests s d hg P = 0) :
    P ∈ jet g s d := by
  rw [jet_iff]
  intro i
  by_cases le : i < d
  · apply (modByMonic_eq_zero_iff_dvd (hg.pow _)).mp
    exact congrArg Subtype.val (congrFun z ⟨i,le⟩)
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem exists_row (s : K[X]) (hg : g.Monic)
    (width : ∀ i, w i + p*i.val ≤ h+1)
    (space : (∑ j, conditions g.natDegree d j) < ∑ i, w i) :
    ∃ P ∈ jet g s d, P ≠ 0 ∧ Bound p h P := by
  let T := (tests s d hg).comp (pack K w)
  have cost : finrank K (Columns K (conditions g.natDegree d)) < finrank K (Columns K w) := by
    rwa [dimension,dimension]
  have u := LinearMap.ker_ne_bot_of_finrank_lt (f:=T) cost
  obtain ⟨a,ha,ne⟩ : ∃ a ∈ LinearMap.ker T, a ≠ 0 := by
    by_contra! hz
    exact u (eq_bot_iff.mpr (fun a ha => by rw [hz a ha];exact zero_mem _))
  exact ⟨pack K w a,null (show tests s d hg (pack K w a) = 0 from LinearMap.mem_ker.mp ha),
    pack_ne ne,controlled width⟩

end Count
#print axioms Count.exists_row
end ErdosWoods.Three.Orders
