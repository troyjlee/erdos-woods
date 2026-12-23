import Three.Orders.Rank

/-!
# A normalized row at the mean degree plus the maximum index

This dimension argument gives the degree allowance in Lemma 4
of Hexagon 2612.05329v1 without putting a basis in reduced form.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p q b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

namespace Count
open Finset Module
variable {n d : ℕ} {x : K} {g s : K[X]} {w : Fin n → ℕ}

theorem upper (a : Columns K w) (len : n ≤ b+1) :
    (pack K w a).natDegree ≤ b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change (∑ j, monomial j.val (a j).val).coeff i = 0
  rw [finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_monomial,ite_eq_right (by omega)]

theorem normalized [CharP K p] (pq : p ≤ q) (stable : Stable (jet g s d) x p f)
    (hp : 2 ≤ p) (hf : f ≠ 0) (deg : f.natDegree ≤ 3)
    (small : b < p) (len : n ≤ b+1) (hg : g.Monic)
    (width : ∀ i, w i + q*i.val ≤ h+1)
    (space : (∑ j, conditions g.natDegree d j) + b*(b+1) < ∑ i, w i) :
    (1:K[X]) ∈ layer (Rank.limited (jet g s d) b) x q h := by
  have : FiniteDimensional K (Columns K w) := columnsFinite K w
  have : FiniteDimensional K (Columns K (conditions g.natDegree d)) := columnsFinite K _
  let T := (tests s d hg).comp (pack K w)
  let F := (pack K w).domRestrict (LinearMap.ker T)
  have inj : Function.Injective F := by
    intro u v e
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rw [← get u.val i,← get v.val i]
    exact congrArg (fun P : K[X][Y] => P.coeff i.val) e
  let M := Rank.limited (jet g s d) b
  have mem : ∀ u, F u ∈ M := fun u => Rank.limited_iff.mpr
    ⟨null (hg:=hg) (LinearMap.mem_ker.mp u.property),upper u.val len⟩
  have fit : Rank.MaxY M b := fun _ a => (Rank.limited_iff.mp a).2
  by_contra miss
  have cap := Rank.count pq (Rank.stable stable) hp hf deg small fit miss F inj mem
    (fun u : LinearMap.ker T => controlled (a:=u.val) width)
  have cap₁ := Rank.ceiling fit miss
  have cap₂ := Rank.ceiling fit (h:=h-1) (x:=x) (p:=q)
    (fun a => miss (layer_mono (Nat.sub_le h 1) a))
  have cost : finrank K (LinearMap.ker T) ≤ b*(b+1) :=
    cap.trans (Nat.mul_le_mul cap₁ (by rw [Nat.add_comm 1]; exact Nat.succ_le_succ cap₂))
  have lim := Submodule.finrank_le (LinearMap.range T)
  have eq := T.finrank_range_add_finrank_ker
  rw [dimension] at eq lim
  omega

/-- Exact integer ceiling on the weighted degree used in the construction. -/
def limit (p : ℕ) := 250387*p/289+866

def widths (p : ℕ) (i : Fin 867) := limit p + 1 - p*i.val

theorem widths_eq (p : ℕ) (i : Fin 867) : widths p i + p*i.val = limit p + 1 := by
  have t := Nat.mul_le_mul_left p (show i.val ≤ 866 by omega)
  unfold widths limit
  exact Nat.sub_add_cancel (by omega)

theorem indices (n : ℕ) : (∑ i : Fin n, i.val) = n*(n-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i),sum_range_id]

theorem space (p : ℕ) :
    (∑ j, conditions (p*3) 500 j) + 866*(866+1) < ∑ i, widths p i := by
  have e : (∑ i, widths p i) + p * (867*(867-1)/2) = 867 * (limit p + 1) := by
    rw [← indices, mul_sum, ← sum_add_distrib,sum_const_nat (fun i _ => widths_eq p i),
      card_univ,Fintype.card_fin]
  have j : (∑ i : Fin 500, (500-i.val)) = 125250 := by
    have u : (∑ i : Fin 500, (500-i.val)) + (∑ i : Fin 500, i.val) = 500*500 := by
      rw [← sum_add_distrib,sum_const_nat (m:=500)
        (fun i _ => Nat.sub_add_cancel (Nat.le_of_lt i.isLt)),card_univ,Fintype.card_fin]
    rw [indices] at u
    exact Nat.add_right_cancel (u.trans (show 500*500 = 125250 + 500*(500-1)/2 by decide))
  unfold conditions
  rw [← sum_mul,j]
  unfold limit at e
  omega

theorem row [CharP K p] (hp : 866 < p) (hf : f.Monic) (deg : f.natDegree = 3)
    (hx : f.eval x ≠ 0) (ok : f^p ∣ f*(X^(p-1)+derivative s)) :
    ∃ A ∈ jet (f^p) s 500, A.natDegree ≤ 866 ∧ Bound p (limit p) A ∧ atX x A = 1 := by
  have dim : (∑ j, conditions (f^p).natDegree 500 j) + 866*(866+1) < ∑ i, widths p i := by
    rw [natDegree_pow,deg]
    exact space p
  obtain ⟨A,m,b,e⟩ := normalized le_rfl (b:=866) (jet_stable hx ok) (by omega) hf.ne_zero deg.le hp
    (by decide) (hf.pow p) (w:=widths p) (fun i => (widths_eq p i).le) dim
  rw [Rank.limited_iff] at m
  exact ⟨A,m.1,m.2,b,e⟩

end Count
#print axioms Count.row
end ErdosWoods.Three.Orders
