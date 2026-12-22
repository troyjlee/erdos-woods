import OrdersWidths

/-!
# Recovering a sharp mean-square bound after restoring all low digits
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
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators

variable {B C ε : ℝ}

namespace Shaper
variable (S : Shaper v D b d) (x : Source v D b d n)

theorem norm_le (hD : 0 < D) (i : Fin b) (σ : K →+* ℂ) :
    ‖embO σ (S.raw β x i)‖ ≤
      ((D^n:ℕ):ℝ) * (‖embO σ (S.signal x.1 i)‖ + ModO.repConstant β) := by
  let : NeZero (D^n) := ⟨(pow_pos hD n).ne'⟩
  simp only [raw,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  refine (norm_add_le _ _).trans ?_
  rw [←Nat.cast_pow,map_natCast,norm_mul,Complex.norm_natCast,mul_add,mul_comm _ (ModO.repConstant β)]
  exact add_le_add le_rfl (ModO.norm_rep_le β (x.2 i) σ)

theorem restore (hD : 0 < D) (hB : 0 ≤ B) :
    Width.power B (S.raw β x) ≤ ((D^n:ℕ):ℝ)^2 * Width.power (ModO.repConstant β + B) (S.signal x.1) := by
  have h : 1 ≤ ((D^n:ℕ):ℝ) := by exact_mod_cast pow_pos hD n
  unfold Width.power
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add,mul_one,←mul_pow]
  refine add_le_add (one_le_pow₀ h) (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [←add_assoc,mul_add]
  exact add_le_add (S.norm_le β x hD i σ) (le_mul_of_one_le_left hB h)

end Shaper


namespace Rig
variable (R : Rig L v) (W : Widths) (m : ℕ) (j : s.Leaf)
variable (S : Shaper v D W.b (count W m j))

variable (hl : count W m j ≤ W.b)

def decoded (z : R.Word W m j) : Fin W.b → 𝓞 K :=
  S.raw β ((R.equiv β W m j S hl).symm z)

theorem power_le [Fintype (R.Word W m j)] (hm : s.height ≤ m) (hB : 0 ≤ B)
    (hS : S.Bounds (ModO.repConstant β + B) C (start v * rate m j / ((2^m:ℕ):ℝ)) ε) :
    (𝔼 z, Width.power B (R.decoded β W m j S hl z)) ≤
      exp (s.share j * W.width D v m + sphereTerm K + ε)^2 := by
  have hD := zero_lt_one.trans L.gt
  let e := R.equiv β W m j S hl
  have hh := pow_pos hD (period W m j)
  let : NeZero (D^period W m j) := ⟨hh.ne'⟩
  let : Fintype (ModO K (D^period W m j)) := Fintype.ofFinite _
  rw [Fintype.expect_equiv e.symm (fun z => Width.power B (R.decoded β W m j S hl z)) (fun x => Width.power B (S.raw β x)) (fun _ => rfl)]
  refine le_trans (Finset.expect_le_expect (fun x _ => S.restore β x hD hB)) ?_
  rw [← Finset.mul_expect]
  let g := fun x => Width.power (ModO.repConstant β+B) (S.signal x)
  have he : (𝔼 x : Source v D W.b (count W m j) (period W m j), g x.1) = 𝔼 x, g x := by
    unfold Source
    rw [← Finset.univ_product_univ]
    exact (Finset.expect_product' _ _ (fun x _ => g x)).trans
      (Finset.expect_congr rfl fun x _ => Fintype.expect_const _)
  refine (mul_le_mul_of_nonneg_left (he.trans_le hS.power_le) (by positivity)).trans_eq ?_
  rw [←partial_width W m j hm,← mul_pow, add_assoc (log _),add_assoc (log _),Real.exp_add (log _),Real.exp_log
    (by positivity)]

#print axioms power_le
end Rig
end ErdosWoods.Comparison.Orders.Tree.Residue
