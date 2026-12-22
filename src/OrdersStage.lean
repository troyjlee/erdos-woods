import OrdersCommonScale

/-!
# One symmetric or scalar stage in a local packet filtration

Only the initial choice of a prism and a suitable change of rows is
arithmetic. The row norm calculation then works with any compatible
probe frame and any sector.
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


/-- The case of scalars uses n = 0 and all multiplicities on offset. -/
structure Stage (P : Prism p K) where
  main : List (Jets.Slot p K)
  offset : List (Jets.Slot p K)
  matrix : Jets.Slot p K → Pairing P.R
  det : ∀ i, P.ev i (matrix i).det ≠ 0
  flag : Pairing (𝓞 K)
  inv : Pairing P.R
  left : inv * flag.map P.of = 1
  right : flag.map P.of * inv = 1
  phase : Jets.Slot p K
  base : P.R
  base_teich : P.isTeich base
  base_ne : base ≠ 0
  z : Fin 2 → P.R
  teich : ∀ i, P.isTeich (z i)
  nz : ∀ i, z i ≠ 0
  x : ℝ
  hist : ∃ N y, History P (fun i => matrix i * (inv * Matrix.diagonal z)) main N x y

namespace Stage
variable (A : Stage P)

def turned (i : Jets.Slot p K) := A.matrix i * (A.inv * Matrix.diagonal A.z)

theorem turned_det (i : Jets.Slot p K) : P.ev i (A.turned i).det ≠ 0 := by
  have he : P.ev i (A.flag.map P.of).det * P.ev i A.inv.det = 1 := by
    rw [← map_mul,← Matrix.det_mul,A.right,Matrix.det_one,map_one]
  have ne : P.ev i A.inv.det ≠ 0 := fun h => by simp [h] at he
  rw [turned, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod]
  exact mul_ne_zero (A.det i) (mul_ne_zero ne (Finset.prod_ne_zero_iff.mpr
    (fun a _ => P.teich_ne (A.teich a) (A.nz a) i)))

def mass (n : ℕ) := volumeWeight A.main A.offset n

def cost (n : ℕ) (c : 𝓞 K) :=
  (expense P A.turned A.main A.offset A.x n + A.mass n * P.w A.phase A.base) +
    prefixLoss P A.main A.offset n (P.of c)

def orders (n : ℕ) (i : Jets.Slot p K) := order (n:=n) A.main A.offset i

def gauge (n : ℕ) := rho n A.flag

theorem inv_gauge (n : ℕ) : rho n A.inv * (A.gauge n).map P.of = 1 := by
  rw [gauge,rho_map]
  exact rho_inv n A.left

/-- Conditions on the portion of a band used for the measured leading cost. -/
structure Ready (S : Finset (Jets.Slot p K)) (D : Band) (c : 𝓞 K)
    (n : ℕ) (d : Rows n → ℝ) (f : Strip b) : Prop where
  in_slots : ∀ i ∈ A.main ++ A.offset, i ∈ S
  precision : 2*(n*A.main.length+A.offset.length) ≤ b.n
  simple : f.Simple
  high : f.High D (A.cost n c)
  tap_nonneg : ∀ i, 0 ≤ d i
  taps : ∀ i : Rows n, P.w A.phase (A.base * monomial A.z i) ≤ D.lo * d i

theorem priced (hc : c ≠ 0) (hs : ∀ s ∈ S, s.1 ≤ b.shifts) {d : Rows n → ℝ}
    (h : A.Ready S D c n d f) :
    (leadTest T I A.matrix A.main A.offset n f c).defect
      (listen I (Rows n) (p.val^b.n) (A.gauge n) d) ≤ A.mass n * f.area - D.width * A.cost n c := by
  have hn (i : Jets.Slot p K) : P.ev i (P.of c) ≠ 0 := by
    rw [P.ev_of, map_ne_zero_iff _ i.2.injective]
    exact_mod_cast hc
  obtain ⟨U,y,hy⟩ := A.hist
  refine le_trans (defect_mono le_rfl (tapsScaled_le T I A.phase A.flag A.z A.base d
    h.high.1 h.tap_nonneg h.taps)) (le_of_eq ?_)
  rw [scaled_price T I h.simple A.phase c A.right A.left A.z A.teich A.nz A.base
    A.base_teich A.base_ne]
  have hn' (i) : P.ev i (P.of c * A.base) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hn i) (P.teich_ne A.base_teich A.base_ne i)
  have hex : A.cost n c = expense P A.turned A.main A.offset A.x n +
      prefixLoss P A.main A.offset n (P.of c*A.base) := by
    rw [common_loss P hn A.base_teich A.base_ne A.phase,cost,mass]
    ring
  have hh := h.high
  rw [hex] at hh ⊢
  exact ((measured_prefix T I hn' hy A.turned_det
    (fun i hi => hs i (h.in_slots i hi)) h.precision).measure hh).2

#print axioms priced
end Stage
end ErdosWoods.Comparison.Orders.Jet
