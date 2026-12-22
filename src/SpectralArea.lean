import SpectralChannels

/-!
# Equality of separate and joint areas

Summing the actual depths over symmetric coordinates gives the
mean order times the rank. Zero orders contribute no channel indices.
No approximation, trace positivity or parity restriction is needed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


theorem enumerate_length (f : Weight A E) (u : ℝ) :
    ((enumerate v A f u).length : ℝ) =
      ∑ g, ∑ I : A.Piece, ∑ _i ∈ A.hits v.resPrime u I, (f g I:ℝ) := by
  simpa only [List.map_const', List.sum_replicate,nsmul_eq_mul,mul_one] using
    enumerate_sum v A f u (fun _ => 1)

theorem channel_total (B : Band) (a : Channel A E n) :
    let U := r.channels v A D t n Y
    Jet.total (U.depth B a) (U.index B a) =
      ∑ _i ∈ A.hits v.resPrime (Haar.sample B) a.2.1, (r.depthAt A t n a:ℝ) := by
  dsimp only [Jet.total,channels]
  split
  · rw [Finset.sum_map]
  next he =>
    have h : r.depthAt A t n a = 0 := Nat.eq_zero_of_not_pos he
    simp [h]

omit [IsGalois ℚ E] in
theorem depth_sum (I : A.Piece) :
    (∑ k : Rows n, (r.depthAt A t n (g,I,k):ℝ)) =
      Symmetric.rank n * ((n/2:ℝ) * r.primaries A g I + r.offsets A t n g I) := by
  simp only [depthAt,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← sum_mul,Symmetric.row_sum,
    sum_const,card_univ,Rows,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Symmetric.rank]
  ring

theorem channel_area (B : Band) (hB : B ∈ Y.parts) :
    let R := r.testAt v A D t n Y
    (r.channels v A D t n Y).area B = Jet.volumeWeight (R.main B) (R.offset B) n := by
  let u : ℝ := Haar.sample B
  have hh := (r.request_perm v A (one_sample v Y hB)).length_eq
  change (r.channels v A D t n Y).area B =
    Jet.volumeWeight (r.requests v s u) (enumerate v A (r.offsets A t n) u) n
  unfold Jet.Channels.area Channel Jet.volumeWeight
  rw [hh,enumerate_length,enumerate_length]
  simp only [Fintype.sum_prod_type,channel_total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun g _ => sum_congr rfl fun I _ => ?_
  rw [sum_comm]
  simp only [r.depth_sum A t n g I,u,sum_add_distrib,mul_sum,mul_add]

#print axioms channel_area
end ErdosWoods.Comparison.Orders.Radicals
