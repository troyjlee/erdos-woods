import OrdersHistory

/-!
# Stability of a pivot history under a change of representatives

For a packet with multiplicities m it suffices that the two row pairs
agree at each slot modulo the m-th power of its parameter. No determinant
condition is imposed on slots absent from the packet.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

def Agree (Q : Prism p E) (D D' : Slot p E → Pairing Q.R) (L : List (Slot p E)) : Prop :=
  ∀ j a b, Q.eta j ^ L.count j ∣ D' j a b - D j a b

variable {D D' : Slot p E → Pairing Q.R} {j : Slot p E} {L : List (Slot p E)}
  {T A B M N : Pairing Q.R}

theorem Agree.right (h : Agree Q D D' L) (V : Pairing Q.R) :
    Agree Q (fun i => D i * V) (fun i => D' i * V) L := by
  intro i a b
  change _ ∣ (D' i * V) a b - (D i * V) a b
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib]
  exact dvd_sum fun c _ => by rw [← sub_mul]; exact dvd_mul_of_dvd_left (h ..) _

theorem Agree.tail (h : Agree Q D D' (j::L)) : Agree Q D D' L := by
  intro i a b
  apply dvd_trans _ (h i a b)
  apply pow_dvd_pow
  rw [List.count_cons]
  omega

theorem Agree.at_head (h : Agree Q D D' (j::L)) :
    (Q.ev j).mapMatrix (D' j) = (Q.ev j).mapMatrix (D j) := by
  ext a b
  change Q.ev j (D' j a b) = Q.ev j (D j a b)
  rw [← sub_eq_zero, ← map_sub, Q.ker]
  have hh := h j a b
  rw [List.count_cons_self,pow_succ] at hh
  exact dvd_trans (dvd_mul_left _ _) hh

/-- After removing the kernel power for earlier requests, the value
of the quotient is still determined by truncated congruence. -/
theorem Agree.quotient (h : Agree Q D D' (j::L))
    (hm : D j * T = raise Q j (L.count j) * M)
    (hn : D' j * T = raise Q j (L.count j) * N) :
    (Q.ev j).mapMatrix N = (Q.ev j).mapMatrix M := by
  ext a b
  change Q.ev j (N a b) = Q.ev j (M a b)
  rw [← sub_eq_zero, ← map_sub, Q.ker]
  have hh := h.right T j a b
  change _ ∣ (D' j * T) a b - (D j * T) a b at hh
  rw [hn,hm,List.count_cons_self,pow_succ,raise,Matrix.diagonal_mul,Matrix.diagonal_mul,
    ← mul_sub] at hh
  fin_cases a
  · change Q.eta j ^ L.count j * Q.eta j ∣
      Q.eta j ^ L.count j * (N 0 b - M 0 b) at hh
    obtain ⟨x,hx⟩ := hh
    rw [mul_assoc] at hx
    exact ⟨x,((isRegular_iff_mem_nonZeroDivisors.mpr (Q.eta_regular j)).pow (L.count j)).left hx⟩
  · change Q.eta j ^ L.count j * Q.eta j ∣ 1 * (N 1 b - M 1 b) at hh
    rw [one_mul] at hh
    exact dvd_trans (dvd_mul_left _ _) hh

theorem Agree.pivot (h : Agree Q D D' (j::L))
    (k : Pivot Q D L T j M A B) (hn : D' j * T = raise Q j (L.count j) * N) :
    Pivot Q D' L T j N A B ∧ first Q D' j (N*A) = first Q D j (M*A) := by
  have he : (Q.ev j).mapMatrix (N*A) = (Q.ev j).mapMatrix (M*A) := by
    rw [map_mul,map_mul,h.quotient k.factor hn]
  have entry (a b) : Q.ev j ((N*A) a b) = Q.ev j ((M*A) a b) :=
    congrArg (fun R : Pairing ℂ_[p] => R a b) he
  constructor
  · exact ⟨hn,k.left,k.right,k.det,(Q.ker _ _).mp
      ((entry _ _).trans ((Q.ker _ _).mpr k.clear)), (entry _ _).trans_ne k.x,
      (entry _ _).trans_ne k.y⟩
  · have hd : Q.ev j (D' j).det = Q.ev j (D j).det := by
      rw [RingHom.map_det,RingHom.map_det,h.at_head]
    simp only [first,depthShift,Prism.w,entry,hd]

theorem Agree.history {x : ℝ} {y : ℕ → ℝ} (h : Agree Q D D' L)
    (H : History Q D L T x y) : ∃ y', History Q D' L T x y' := by
  induction H with
  | start => exact ⟨_,History.start⟩
  | @append L T x y i M A B H k ih =>
    obtain ⟨_,hh⟩ := ih h.tail
    obtain ⟨N,hn⟩ := hh.basis.factor i
    obtain ⟨k',eq⟩ := h.pivot k hn
    rw [← eq]
    exact ⟨_,hh.append k'⟩

end ErdosWoods.Comparison.Orders.Descent
