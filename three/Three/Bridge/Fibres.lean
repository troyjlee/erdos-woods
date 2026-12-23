import Three.Bridge.Grid

/-!
# Seven parameters for the two equations at the target

Write B = ∏_{i>0} xᵢ^wᵢ and W = ∏_{i>0} xᵢ^(wᵢ-1). Put
xᵢ = 1 + s hᵢ, y = B h₀, x₀ = h₀(y² − s¹¹⁰), V = 1 + s k.
The recurrence for T computes (1 − W V)/s⁶ integrally, even at s = 0.
Both residuals r and v vanish. When s and B are units, the formulas
cover every point with r = v = 0, including the target modulo p².
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Compact (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}


variable {R S : Type} [CommRing R] [CommRing S]

def assemble (w : Slot → ℕ) (x : Slot → R) (s y T V : R) : Axis → R
  | .x i => x i
  | .s => s
  | .y => y
  | .T => T
  | .V => V
  | .W => Compact.monomial (fun i => w i - 1) x

theorem assemble_map (f : R →+* S) (w : Slot → ℕ) (x : Slot → R) (s y T V : R)
    (i : Axis) :
    f (assemble w x s y T V i) = assemble w (f ∘ x) (f s) (f y) (f T) (f V) i := by
  cases i <;> simp [assemble,Compact.monomial,map_prod]

namespace Fibre

def tail : Finset Slot := Finset.univ.erase 0

def factors (w : Slot → ℕ) : List Slot :=
  tail.toList.flatMap fun i => List.replicate (w i - 1) i

@[to_additive]
theorem factors_prod {M : Type} [CommMonoid M] (w : Slot → ℕ) (x : Slot → M) :
    ((factors w).map x).prod = ∏ i ∈ tail, x i ^ (w i - 1) := by
  have h (l : List Slot) : ((l.flatMap fun i => List.replicate (w i - 1) i).map x).prod =
      (l.map fun i => x i ^ (w i - 1)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [List.map_replicate,ih]
  unfold factors
  rw [h,← List.prod_toFinset _ tail.nodup_toList,Finset.toList_toFinset]

def S₀ (u : Fin 7 → R) := 1 + u 5
def base (u : Fin 7 → R) (i : Slot) := 1 + S₀ u ^ 6 * u (i.castAdd 2)
def B (w : Slot → ℕ) (u : Fin 7 → R) := ∏ i ∈ tail, base u i ^ w i
def W (w : Slot → ℕ) (u : Fin 7 → R) := ∏ i ∈ tail, base u i ^ (w i - 1)
def Y (w : Slot → ℕ) (u : Fin 7 → R) := B w u * u 0
def X₀ (w : Slot → ℕ) (u : Fin 7 → R) := u 0 * (Y w u ^ 2 - S₀ u ^ 110)
def coord (w : Slot → ℕ) (u : Fin 7 → R) (i : Slot) :=
  if i = 0 then X₀ w u else base u i

def offset (u : Fin 7 → R) : List Slot → R
  | [] => -u 6
  | i :: l => base u i * offset u l - u (i.castAdd 2)

def V (u : Fin 7 → R) := 1 + S₀ u ^ 6 * u 6
def T (w : Slot → ℕ) (u : Fin 7 → R) := offset u (factors w)

def site (w : Slot → ℕ) (u : Fin 7 → R) : Axis → R :=
  assemble w (coord w u) (S₀ u) (Y w u) (T w u) (V u)

theorem unit (w : Slot → ℕ) (u : Fin 7 → R) :
    S₀ u ^ 6 * T w u + W w u * V u = 1 := by
  have h (l : List Slot) :
      S₀ u ^ 6 * offset u l + (l.map (base u)).prod * V u = 1 := by
    induction l with
    | nil => simp only [offset,List.map_nil,List.prod_nil,V]; ring
    | cons i l ih =>
      rw [offset,List.map_cons,List.prod_cons]
      refine (show _ = base u i * (S₀ u ^ 6 * offset u l + (l.map (base u)).prod * V u) -
        S₀ u ^ 6 * u (i.castAdd 2) by ring).trans ?_
      rw [ih,base]
      ring
  simpa only [factors_prod,T,W] using h (factors w)

theorem monomial (w : Slot → ℕ) (hw : w 0 = 1) (x : Slot → R) :
    Compact.monomial w x = x 0 * ∏ i ∈ tail, x i ^ w i := by
  rw [Compact.monomial,← Finset.mul_prod_erase _ _ (Finset.mem_univ 0), hw,pow_one]
  rfl

theorem repeated (w : Slot → ℕ) (hw : w 0 = 1) (x : Slot → R) :
    Compact.monomial (fun i => w i-1) x = ∏ i ∈ tail, x i ^ (w i - 1) := by
  rw [Compact.monomial,← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
  simp [hw,tail]

theorem primary (w : Slot → ℕ) (hw : w 0 = 1) (u : Fin 7 → R) :
    Compact.monomial w (coord w u) = X₀ w u * B w u := by
  rw [monomial w hw, show coord w u 0 = X₀ w u by simp [coord]]
  apply congrArg ((X₀ w u) * ·)
  unfold B
  exact Finset.prod_congr rfl fun i hi => by simp [coord,(Finset.mem_erase.mp hi).1]

theorem power (w : Slot → ℕ) (hw : w 0 = 1) (u : Fin 7 → R) :
    Compact.monomial (fun i => w i-1) (coord w u) = W w u := by
  rw [repeated w hw]
  exact Finset.prod_congr rfl fun i hi => by simp [coord,(Finset.mem_erase.mp hi).1]

theorem vanishes (w : Slot → ℕ) (hw : w 0 = 1) (u : Fin 7 → R) :
    Y w u^3 - Y w u * S₀ u^110 - Compact.monomial w (coord w u) = 0 ∧
    S₀ u ^ 6 * T w u + Compact.monomial (fun i => w i-1) (coord w u) * V u - 1 = 0 := by
  constructor
  · rw [primary w hw,X₀,Y]
    ring
  rw [power w hw,unit,sub_self]

theorem offset_map (f : R →+* S) (u : Fin 7 → R) (l : List Slot) :
    f (offset u l) = offset (f ∘ u) l := by
  induction l with
  | nil => simp [offset]
  | cons i l ih => simp [offset,ih,base,S₀]

theorem site_map (f : R →+* S) (w : Slot → ℕ) (u : Fin 7 → R) (j : Axis) :
    f (site w u j) = site w (f ∘ u) j := by
  rw [site,site,assemble_map]
  have he : f ∘ coord w u = coord w (f ∘ u) := by
    ext i
    simp [coord,X₀,Y,B,base,S₀,map_prod,apply_ite f]
  simp [he,S₀,Y,B,base,T,V,map_prod,offset_map,Function.comp_def]

end Fibre

end ErdosWoods.Three.Bridge
