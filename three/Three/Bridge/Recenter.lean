import Three.Bridge.GraphMap
import P.M51259
import P.M28137

/-!
# Holding V fixed on the first base line

Once parameter 5 is unrestricted, its value can be chosen separately
at each sample. The grid makes S a unit modulo p². Thus V can be held
constant, and T can be read off as S⁻¹⁰(1−WV). This removes the two
large degrees on this line while preserving the original target.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Ambient Fibre
open Grouped (Slot Row weight)
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private def fixedV {R : Type} [CommRing R] (a b : R) (x : Axis → R) : Axis → R
  | .T => a * (1 - x .W * b)
  | .V => b
  | i => x i

private def line (w : Slot → ℕ) (a b : ℤ) (u : Params) : Axis → MvPolynomial (Fin 1) ℤ :=
  fixedV (C a) (C b) (site w (slice u 1))

private theorem line_degree (k : Row) (a b : ℤ) (u : Params) (i : Axis) :
    (line (weight k) a b u i).totalDegree ≤ 9 := by
  by_cases h : i = .T
  · subst i
    have cost := first_cost u k .W (by decide) (by decide)
    unfold line fixedV
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
    rwa [totalDegree_C,add_zero]
  by_cases h' : i = .V
  · subst i
    change (C b : MvPolynomial (Fin 1) ℤ).totalDegree ≤ 9
    rw [totalDegree_C]; decide
  have cost := first_cost u k i h h'
  cases i <;> first | exact cost | contradiction

private theorem line_eval (w : Slot → ℕ) (a b : ℤ) (u : Params) (t : Fin 1 → ℤ) :
    (fun i => eval t (line w a b u i)) =
      fixedV a b (site w (Function.update u 1 (t 0))) := by
  have eq : eval t ∘ slice u 1 = Function.update u 1 (t 0) := by
    ext j
    by_cases h : j = 1 <;> simp [slice,h]
  funext i
  cases i <;> simp only [line,fixedV,map_mul,map_sub,map_one,eval_C,site_map,eq]

private def agrees (p : ℕ) (x y : Axis → ℤ) : Prop :=
  ∀ i, (x i : ZMod (p^2)) = (y i : ZMod (p^2))

private theorem orders {x y : Axis → ℤ} (h : agrees p x y) (r : ℝ) :
    w084218 depth K (w664217 p K x) (w502878 Finset.univ) r =
      w084218 depth K (w664217 p K y) (w502878 Finset.univ) r := by
  apply w958461
  intro i _
  apply w403962.w053878
  apply Int.modEq_iff_dvd.mpr
  have hi := (ZMod.intCast_eq_intCast_iff _ _ _).mp (h i)
  rw [Nat.cast_pow] at hi
  exact (pow_dvd_pow (p:ℤ) (depth_le i)).trans hi.dvd

omit [Fact p.Prime] in
private theorem agree_fixed (w : Slot → ℕ) (a b : ℤ) (u : Params)
    (ha : (a:ZMod (p^2)) * ((S₀ u : ℤ) : ZMod (p^2))^10 = 1)
    (hb : ((V w u : ℤ) : ZMod (p^2)) = (b:ZMod (p^2))) :
    agrees p (fixedV a b (site w u)) (site w u) := by
  intro i
  cases i with
  | T =>
    change ((a*(1-W w u*b):ℤ):ZMod (p^2)) = ((T w u : ℤ) : ZMod (p^2))
    have key := congrArg (Int.cast : ℤ → ZMod (p^2)) (Fibre.unit w u)
    push_cast at key ⊢
    rw [hb] at key
    linear_combination -(a:ZMod (p^2))*key + ((T w u : ℤ) : ZMod (p^2))*ha
  | V => exact hb.symm
  | _ => rfl

omit [Fact p.Prime] in
private theorem set_last (w : Slot → ℕ) (a b : ℤ) (u : Params)
    (ha : (a:ZMod (p^2)) * ((S₀ u : ℤ) : ZMod (p^2))^10 = 1) :
    ∃ j : ℤ, agrees p (fixedV a b (site w u)) (site w (Function.update u 5 j)) := by
  let j := u 5 + a*(b - V w u)
  let v := Function.update u 5 j
  have hs : S₀ v = S₀ u := by simp [v,S₀]
  have ht : trim v = trim u := by simp [v,trim]
  have hbase : Fibre.base v = Fibre.base u := by
    funext l
    rw [Fibre.base,Fibre.base,hs]
    have h : idx l ≠ 5 := by fin_cases l <;> decide
    rw [show v (idx l) = u (idx l) from Function.update_of_ne h _ _]
  have he : V w v = V w u + S₀ u ^ 10 * (a * (b - V w u)) := by
    rw [V,hs,ht,show v 5 = j from Function.update_self ..]
    unfold j
    rw [mul_add,←add_assoc]
    rfl
  have hb : ((V w v : ℤ) : ZMod (p^2)) = (b:ZMod (p^2)) := by
    rw [he]
    push_cast
    linear_combination ((b:ZMod (p^2)) - ((V w u : ℤ) : ZMod (p^2))) * ha
  refine ⟨j,?_⟩
  have eq : fixedV a b (site w v) = fixedV a b (site w u) := by
    have h0 : v 0 = u 0 := by simp [v]
    funext i
    cases i <;> simp only [fixedV,site,assemble,W,coord,complement,X₀,Y,B,hbase,hs,h0]
  rw [← eq]
  exact agree_fixed w a b v (by rw [hs]; exact ha) hb

private theorem unit_last (u : Params) (h : 0 ≤ u 4 ∧ u 4 ≤ (edgeAt 4:ℕ))
    (hp : G₀ < p) : ∃ a : ℤ, (a:ZMod (p^2)) * ((S₀ u : ℤ):ZMod (p^2)) ^ 10 = 1 := by
  have gap : edgeAt 4 + 1 ≤ G₀ := by decide +kernel
  have sp : 0 < S₀ u := by unfold S₀; omega
  have sl : (S₀ u).toNat < p := by unfold S₀; omega
  have nd : ¬ p ∣ (S₀ u).toNat := Nat.not_dvd_of_pos_of_lt (by omega) sl
  have hs : IsUnit ((S₀ u : ℤ):ZMod (p^2)) := by
    have eq : (↑((S₀ u).toNat) : ZMod (p^2)) = ((S₀ u : ℤ):ZMod (p^2)) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg sp.le]
    rw [← eq,ZMod.isUnit_iff_coprime]
    exact (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nd).symm.pow_right 2)
  obtain ⟨a,ha⟩ := (hs.pow 10).exists_right_inv
  exact ⟨a.val,by rw [Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm,ha]⟩

/-- The line passes through the required target. Every point on it
agrees with an original graph point after changing only parameter 5. -/
theorem recentered (K : Type) [Field K] [CharP K p] (k : Row) (u : Params)
    (h : 0 ≤ u 4 ∧ u 4 ≤ (edgeAt 4:ℕ)) (hp : G₀ < p) :
    ∃ f : Axis → MvPolynomial (Fin 1) ℤ, (∀ i, (f i).totalDegree ≤ 9) ∧
      (∀ r, w084218 depth K (w664217 p K (fun i => eval (fun _ => u 1) (f i))) (w502878 Finset.univ) r =
          w084218 depth K (lift p K (identify (graph (weight k)) u)) (w502878 Finset.univ) r) ∧
      ∀ t : Fin 1 → ℤ, ∃ j : ℤ, ∀ r, w084218 depth K (w664217 p K (fun i => eval t (f i))) (w502878 Finset.univ) r =
        w084218 depth K (lift p K (identify (graph (weight k))
          (Function.update (Function.update u 1 (t 0)) 5 j))) (w502878 Finset.univ) r := by
  obtain ⟨a,ha⟩ := unit_last u h hp
  let b := V (weight k) u
  refine ⟨line (weight k) a b u,line_degree k a b u,?_,?_⟩
  · intro r
    rw [line_eval,Function.update_eq_self,identify_graph]
    exact orders (agree_fixed (weight k) a b u ha rfl) r
  intro t
  obtain ⟨j,hj⟩ := set_last (p:=p) (weight k) a b (Function.update u 1 (t 0))
    (by simpa [S₀] using ha)
  refine ⟨j,fun r => ?_⟩
  rw [line_eval,identify_graph]
  exact orders hj r

#print axioms recentered
end ErdosWoods.Three.Bridge
