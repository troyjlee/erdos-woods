import P.M35046
import P.M04764

/-!
# A common independent four-coordinate frame for the interpolation comparison

Use the even coordinates as tests and the odd ones as the interpolation
input. Adding each odd coordinate to its even neighbor is an integral
linear basis change with a finitely supported inverse.
-/

open Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w159237 w151609 w439512
variable {p : ℕ} [Fact p.Prime]
namespace Table
variable {j : ℕ}

abbrev origin (p j : ℕ) : w234091 p j := 1

omit [Fact p.Prime] in
theorem shift : ∃ g : w234091 p j,
    v099498 g 0 = v663444 0 + v663444 1 ∧ v099498 g 1 = v663444 1 ∧
    v099498 g 2 = v663444 2 + v663444 3 ∧ v099498 g 3 = v663444 3 := by
  let d : w617383 p j → w617383 p j :=
    fun a => Finsupp.single 1 (a 0) + Finsupp.single 3 (a 2)
  let g : (w617383 p j) ≃ₗ[ZMod (p ^ (j+1))] (w617383 p j) :=
    { toFun := fun a => a + d a
      invFun := fun a => a - d a
      left_inv := fun a => by simp [d]
      right_inv := fun a => by simp [d]
      map_add' := fun a b => by simp [d,Finsupp.single_add]; abel
      map_smul' := fun c a => by simp [d,smul_add,Finsupp.smul_single] }
  have fin : g ∈ w666990 (ZMod (p ^ (j+1))) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    change _ + d _ = _
    simp [d,Finsupp.single_eq_of_ne (show 0 ≠ n by omega),Finsupp.single_eq_of_ne (show 2 ≠ n by omega)]
  refine ⟨⟨g,fin⟩, ?_, ?_, ?_, ?_⟩ <;> change _ + d _ = _ <;> simp [d,v663444]

abbrev label (g : w234091 p j) (i : ℕ) := w864189 (v099498 g i)

abbrev even (g : w234091 p j) := v908891 (label g 0) (label g 2)
abbrev odd (g : w234091 p j) := v908891 (label g 1) (label g 3)

theorem unif (g : w234091 p j) : w369767 (v908891 (even g) (odd g)) := by
  let R := ZMod (p ^ (j+1))
  let f : (Fin 4 → R) ≃ (R × R) × (R × R) :=
    { toFun := fun a => ((a 0,a 2),(a 1,a 3))
      invFun := fun v => ![v.1.1,v.2.1,v.1.2,v.2.2]
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun v => rfl }
  exact (w407738 g (Fin.valEmbedding (n:=4))).comp (w546029 f)

omit [Fact p.Prime] in
theorem even_add {g : w234091 p j}
    (a : v099498 g 0 = v663444 0 + v663444 1)
    (b : v099498 g 2 = v663444 2 + v663444 3) :
    even g = fun ω => even (origin p j) ω + odd (origin p j) ω := by
  rw [even,label,label,a,b,w864189,w864189,w964112,w964112]
  rfl

omit [Fact p.Prime] in
theorem odd_fix {g : w234091 p j}
    (a : v099498 g 1 = v663444 1)
    (b : v099498 g 3 = v663444 3) :
    odd g = odd (origin p j) := by
  rw [odd,label,label,a,b]; rfl

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
open w357961.w560388.v362312

theorem keep {g : w234091 p j}
    (a : v099498 g 0 = v663444 0 + v663444 1)
    (b : v099498 g 2 = v663444 2 + v663444 3)
    {x : (w131897 → ZMod (p ^ (j+1))) → W.M.F}
    (hx : w762319 x) (hle : Le x x) {c d : ℝ≥0} (hcd : c ≤ d) :
    c • (x (label g 0) ⊞₂ x (label g 2)) ⊞₂
      d • (x (label (origin p j) 1) ⊞₂ x (label (origin p j) 3)) =
    c • (x (label (origin p j) 0) ⊞₂ x (label (origin p j) 2)) ⊞₂
      d • (x (label (origin p j) 1) ⊞₂ x (label (origin p j) 3)) := by
  have all := (w117118 hx hx hx.eqv hx.eqv hle hle).v113715 hcd
    _ _ (unif (origin p j))
  rw [← even_add a b] at all
  exact all

end Table
end ErdosWoods.Three.Residue
