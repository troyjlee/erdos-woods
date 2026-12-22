import SelectedCongruence
import SelectedHistory

/-!
# Moving the input basis in the comparison

A value and a first jet suffice for the first two orders. Any fixed
input matrix on the relative side can be applied after checking these
congruences. In particular this includes a tapped basis followed by
a pair of common Teichmüller shifts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

variable {D : Slot p F → Pairing P.R} {D' : Slot p E → Pairing Q.R}
  {L : List (Slot p F)} {T : Pairing P.R} {x : ℝ} {y : ℕ → ℝ}

theorem Agree.jets {R S : Slot p E → Pairing Q.R}
    (V : Dual Q) {M : List (Slot p E)} (hle : ∀ j, M.count j ≤ 2)
    (h₁ : ∀ j ∈ M, ∀ a b, Q.ev j (S j a b) = Q.ev j (R j a b))
    (h₂ : ∀ j, M.count j = 2 → ∀ a b, V.ev2 j (S j a b) = V.ev2 j (R j a b)) :
    Agree Q R S M := by
  intro j a b
  have hn := hle j
  match h : M.count j with
  | 0 => simp
  | 1 =>
    rw [pow_one,← Q.ker,map_sub,h₁ j (List.count_pos_iff.mp (by omega))]
    exact sub_self _
  | 2 => exact V.dualSq j _ (by rw [map_sub,h₂ j h,sub_self])
  | _ + 3 => omega

theorem liftRows_right (m : Restriction f P Q) (D : Slot p F → Pairing P.R)
    (T : Pairing P.R) : liftRows m (fun i => D i * T) =
      fun j => liftRows m D j * m.map.mapMatrix T := by
  funext j
  exact map_mul ..

theorem Agree.move {m : Restriction f P Q} (h : Agree Q (liftRows m D) D' (expand f L))
    (T : Pairing P.R) :
    Agree Q (liftRows m (fun i => D i * T))
      (fun j => D' j * m.map.mapMatrix T) (expand f L) := by
  rw [liftRows_right]
  exact h.right _

theorem Agree.diagonal {m : Restriction f P Q} (h : Agree Q (liftRows m D) D' (expand f L))
    (B : Pairing P.R) (z : Fin 2 → P.R) :
    Agree Q (liftRows m (fun i => D i * (B * Matrix.diagonal z)))
      (fun j => D' j * (m.map.mapMatrix B * Matrix.diagonal (m.map ∘ z))) (expand f L) := by
  have hd : m.map.mapMatrix (Matrix.diagonal z) = Matrix.diagonal (m.map ∘ z) := by
    ext i j
    change m.map (Matrix.diagonal z i j) = _
    by_cases hij : i = j <;> simp [hij]
  simpa only [map_mul,hd] using h.move (B * Matrix.diagonal z)

theorem Restriction.pull_teich (m : Restriction f P Q) (z : Fin 2 → Q.R)
    (ht : ∀ i, Q.isTeich (z i)) (hn : ∀ i, z i ≠ 0) :
    ∃ b : Fin 2 → P.R, m.map ∘ b = z ∧ (∀ i, P.isTeich (b i)) ∧ (∀ i, b i ≠ 0) := by
  choose b hb he using fun i => (m.teich_iff _).mp (ht i)
  exact ⟨b,funext he,hb,fun i h => hn i (by rw [← he i,h,map_zero])⟩

variable [IsGalois ℚ E] {d : ℕ}

theorem Agree.expand_history {m : Restriction f P Q} (h : Agree Q (liftRows m D) D' (expand f L))
    (hd : ∀ i : Slot p F, (block f i).length = d) (hom : Homogeneous Q)
    (H : History P D L T x y) :
    ∃ U y', History Q D' (expand f L) U (d * (x + correction E P L)) y' := by
  obtain ⟨U,_,hh⟩ := history_expand m hd hom H
  exact ⟨U,h.history hh⟩

end ErdosWoods.Comparison.Orders.Descent
