import Three.Bridge.Grid

/-!
# A six-parameter graph for the three factors

Put ψ = 1 + S⁶u₃ and x₁ = ψ(1 + S⁶u₁). Then x₁^(b−1) x₂^(c−1)
is ψ times the polynomial W below. The complementary products are
Zⱼ = ψ ∏_{i≠j} xᵢ. This realizes every cofactor as W Zⱼ without
dividing in the polynomial ring. T uses the recurrence for (1−WV)/S⁶.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Grouped (Slot Row)

variable {R S : Type} [CommRing R] [CommRing S]

def assemble (x z : Slot → R) (s y T V W : R) : Axis → R
  | .x i => x i
  | .z i => z i
  | .s => s
  | .y => y
  | .T => T
  | .V => V
  | .W => W

namespace Fibre

def factors (w : Slot → ℕ) : List Slot :=
  (Finset.univ : Finset Slot).toList.flatMap fun i => List.replicate (w i) i

@[to_additive]
theorem factors_prod {M : Type} [CommMonoid M] (w : Slot → ℕ) (x : Slot → M) :
    ((factors w).map x).prod = ∏ i, x i ^ (w i) := by
  have h (l : List Slot) : ((l.flatMap fun i => List.replicate (w i) i).map x).prod =
      (l.map fun i => x i ^ (w i)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [List.map_replicate,ih]
  unfold factors
  rw [h,← List.prod_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]

def bp (w : Slot → ℕ) : Slot → ℕ := ![w 1,w 2,w 1]
def wp (w : Slot → ℕ) : Slot → ℕ := ![w 1-1,w 2-1,w 1-2]

def S₀ (u : Fin 6 → R) := 1 + u 4
def idx (i : Slot) : Fin 6 := i.succ.castAdd 2
def base (u : Fin 6 → R) (i : Slot) := 1 + S₀ u ^ 6 * u (idx i)
def B (w : Slot → ℕ) (u : Fin 6 → R) := Grouped.monomial (bp w) (base u)
def W (w : Slot → ℕ) (u : Fin 6 → R) := Grouped.monomial (wp w) (base u)
def Y (w : Slot → ℕ) (u : Fin 6 → R) := B w u * u 0
def X₀ (w : Slot → ℕ) (u : Fin 6 → R) := u 0 * (Y w u ^ 2 - S₀ u ^ 110)
def coord (w : Slot → ℕ) (u : Fin 6 → R) : Slot → R :=
  ![X₀ w u, base u 0 * base u 2, base u 1]
def complement (w : Slot → ℕ) (u : Fin 6 → R) : Slot → R :=
  let x := coord w u
  ![base u 2 * (x 1 * x 2), base u 2 * (x 0 * x 2), base u 2 * (x 0 * x 1)]

def offset (u : Fin 6 → R) : List Slot → R
  | [] => -u 5
  | i :: l => base u i * offset u l - u (idx i)

def V (u : Fin 6 → R) := 1 + S₀ u ^ 6 * u 5
def T (w : Slot → ℕ) (u : Fin 6 → R) := offset u (factors (wp w))

def site (w : Slot → ℕ) (u : Fin 6 → R) : Axis → R :=
  assemble (coord w u) (complement w u) (S₀ u) (Y w u) (T w u) (V u) (W w u)

theorem unit (w : Slot → ℕ) (u : Fin 6 → R) :
    S₀ u ^ 6 * T w u + W w u * V u = 1 := by
  have h (l : List Slot) :
      S₀ u ^ 6 * offset u l + (l.map (base u)).prod * V u = 1 := by
    induction l with
    | nil => simp only [offset,List.map_nil,List.prod_nil,V]; ring
    | cons i l ih =>
      rw [offset,List.map_cons,List.prod_cons]
      refine (show _ = base u i * (S₀ u ^ 6 * offset u l + (l.map (base u)).prod * V u) -
        S₀ u ^ 6 * u (idx i) by ring).trans ?_
      rw [ih,base]
      ring
  simpa only [factors_prod,T,W,Grouped.monomial] using h (factors (wp w))

theorem monomial (w : Slot → ℕ) (hw : w 0 = 1) (x : Slot → R) :
    Grouped.monomial w x = x 0 * (x 1 ^ w 1 * x 2 ^ w 2) := by
  rw [Grouped.monomial,Fin.prod_univ_three,hw,pow_one,mul_assoc]

theorem primary (w : Slot → ℕ) (hw : w 0 = 1) (u : Fin 6 → R) :
    Grouped.monomial w (coord w u) = X₀ w u * B w u := by
  rw [monomial w hw]
  simp [coord,B,Grouped.monomial,bp,Fin.prod_univ_three,mul_pow]
  ring

theorem vanishes (w : Slot → ℕ) (hw : w 0 = 1) (u : Fin 6 → R) :
    Y w u^3 - Y w u * S₀ u^110 - Grouped.monomial w (coord w u) = 0 := by
  rw [primary w hw,X₀,Y]
  ring

theorem cofactors (w : Slot → ℕ) (hw : w 0 = 1) (hb : 2 ≤ w 1) (hc : 1 ≤ w 2)
    (u : Fin 6 → R) (j : Slot) :
    Grouped.monomial (Grouped.remove w j) (coord w u) = W w u * complement w u j := by
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,ec⟩ := Nat.exists_eq_add_of_le hc
  fin_cases j <;> norm_num [W,Grouped.monomial,wp,Grouped.remove,Fin.prod_univ_three,
    complement,coord,hw,eb,ec,Nat.add_comm 2 b,Nat.add_comm 1 c,mul_pow,pow_add] <;> ring

theorem offset_map (f : R →+* S) (u : Fin 6 → R) (l : List Slot) :
    f (offset u l) = offset (f ∘ u) l := by
  induction l with
  | nil => simp [offset]
  | cons i l ih => simp [offset,ih,base,S₀]

theorem site_map (f : R →+* S) (w : Slot → ℕ) (u : Fin 6 → R) (j : Axis) :
    f (site w u j) = site w (f ∘ u) j := by
  have coord_map (i : Slot) : f (coord w u i) = coord w (f ∘ u) i := by
    fin_cases i <;> simp [coord,X₀,Y,B,Grouped.monomial,base,S₀,map_prod]
  cases j with
  | x i => exact coord_map i
  | z i =>
    change f (complement w u i) = complement w (f ∘ u) i
    fin_cases i <;> simp [complement,coord_map,base,S₀]
  | _ => simp [site,assemble,S₀,Y,W,T,B,Grouped.monomial,base,V,map_prod,offset_map]

end Fibre
end ErdosWoods.Three.Bridge
