import OrdersLeadingSlice

/-!
# A common shift on all coordinates at a stage

The symmetric diagonal may shift different coordinates by different
amounts. The extra common shift accounts for the whole block increment,
also when using the one-dimensional zeroth symmetric power.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {V : α → r → 𝓞 K} {U : γ → r → 𝓞 K} {q : α → ℕ} {o : γ → ℕ}

open OAI.NumberTheory.Transcendence.Arith ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {m : ℕ} [NeZero m]

variable {S : Finset (Jets.Slot p K)} {l h : List (Jets.Slot p K)}
variable {f : Strip b} {c : 𝓞 K}
variable {F : Jets.Slot p K → Pairing P.R}


def tapsScaled (s : Jets.Slot p K) (A : Pairing P.R) (z : Fin 2 → P.R)
    (a : P.R) (n : ℕ) (g : Strip b) :=
  ((escrow T I s (r:=Rows n) (fun i => a * monomial z i) g).pull
    (act T.C (rho n A))).pull (literals T (Rows n))

theorem tapsScaled_le (s : Jets.Slot p K) (A : Pairing (𝓞 K)) (z : Fin 2 → P.R)
    (a : P.R) (d : Rows n → ℝ) (hg : g.On D) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i, P.w s (a * monomial z i) ≤ D.lo*d i) :
    tapsScaled T I s (A.map P.of) z a n g ≤ listen I (Rows n) (p.val^b.n) (rho n A) d := by
  rw [tapsScaled,← rho_map]
  exact beneath T I (rho n A) _ _ fun k =>
    reserve_ceil hg (hd k) (P.w_nonneg _ _) (he k)

theorem scaled_price (hs : g.Simple) (s : Jets.Slot p K) (c : 𝓞 K)
    {A B : Pairing P.R} (ha : A * B = 1) (hb : B * A = 1)
    (z : Fin 2 → P.R) (ht : ∀ a, P.isTeich (z a)) (hn : ∀ a, z a ≠ 0)
    (a : P.R) (ht' : P.isTeich a) (hn' : a ≠ 0)
    (F : Jets.Slot p K → Pairing P.R) (l h : List (Jets.Slot p K)) (n : ℕ) :
    (leadTest T I F l h n g c).defect (tapsScaled T I s A z a n g) =
    (incurred T I (fun i => F i * (B * Matrix.diagonal z)) l h n g (P.of c * a)).cap := by
  have he (i : Rows n) : a * monomial z i ≠ 0 := by
    suffices hx : P.ev s (a * monomial z i) ≠ 0 from fun h' => hx (by rw [h',map_zero])
    rw [map_mul,monomial,map_mul,map_pow,map_pow]
    exact mul_ne_zero (P.teich_ne ht' hn' s)
      (mul_ne_zero (pow_ne_zero _ (P.teich_ne (ht 0) (hn 0) s))
      (pow_ne_zero _ (P.teich_ne (ht 1) (hn 1) s)))
  have hu : (gallery T I F l h n g).pull (multiplied T (P.of c)) ≤ ambient T I (Rows n) g :=
    le_trans (pull_mono _ (gallery_le T I F l h n g)) (ambient_pull T I (P.of c • 1) g)
  have hd : Matrix.diagonal (fun i : Rows n => a * monomial z i) =
      a • rho n (Matrix.diagonal z) := by
    rw [rho_diag]
    ext i k
    by_cases hik : i = k <;> simp [hik,monomial]
  rw [leadTest,represent T I c,tapsScaled, conditional T I (rho_inv n ha) (rho_inv n hb)
    hs s _ (fun i => P.teich_mul ht' (monomial_teich P z ht i)) he hu, hd, times_comm T I,
    incurred,← gallery_pull T I F,rho_mul n B,multiplied,multiplied,act_mul T.C,act_mul T.C,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_one,
    smul_smul]

/-- A common shift adds its energy once for every requested order. -/
theorem common_loss (P : Prism p K) {a z : P.R} (hz : ∀ s, P.ev s z ≠ 0)
    (ha : P.isTeich a) (hna : a ≠ 0) (s : Jets.Slot p K)
    (l h : List (Jets.Slot p K)) (n : ℕ) :
    prefixLoss P l h n (z*a) =
      prefixLoss P l h n z + volumeWeight l h n * P.w s a := by
  have hs (u : List (Jets.Slot p K)) :
      (u.map (fun t => P.w t (z*a))).sum =
        (u.map (fun t => P.w t z)).sum + u.length * P.w s a := by
    induction u with
    | nil => simp
    | cons i u ih =>
      rw [List.map_cons,List.sum_cons,P.w_mul (hz i) (P.teich_ne ha hna i),P.teich_w ha i s,
        ih,List.map_cons,List.sum_cons,List.length_cons]
      push_cast
      ring
  rw [prefixLoss,prefixLoss,volumeWeight,hs,hs]
  ring

#print axioms scaled_price
end ErdosWoods.Comparison.Orders.Jet
