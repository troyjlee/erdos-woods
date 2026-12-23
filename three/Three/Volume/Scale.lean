import P.M56765

/-!
# Independent scales for the local comparison

Project 11 (P.M41727, P.M38138, P.M67108) uses ε both in N = ε/A and
in the upper threshold A + εN. We keep the original atoms and choose
a separate δ for the latter. The avoidance budget uses the actual
rule size independently of the lower bound m on σ.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961 w357961.w075803 w439130.E
open w357961.w560388 (w689164)

structure Scale where
  base : w560388.w816080
  δ : ℝ
  δ_pos : 0 < δ

namespace Scale

def ofOld (s : w560388.w816080) : Scale := ⟨s, s.ε, s.ε_pos⟩

variable {ι : Type} (dep : ι → ℕ) (s : Scale) [Fintype ι] [DecidableEq ι]
  {V : Type} [Zero V]

def v129527 : w689164 (G.v995607 dep V) :=
  G.w816080.M dep s.base ⊓ .v350108 (.atom (G.w816080.v036057 dep s.base 1 1))
    ((Finset.univ : Finset (G.w036615 dep)).toList.map fun β =>
      .atom (G.w816080.w907786 dep β (s.base.A + s.δ * s.base.N)))

def S : w667447 ι V → w689164 (G.v995607 dep V)
  | .t z T θ => (G.w816080.M dep s.base ⊓ .atom (G.w816080.w305471 dep s.base z T θ)) ⊔ v129527 dep s
  | .c ω γ => (G.w816080.M dep s.base ⊓ .atom (G.w816080.v036057 dep s.base ω γ)) ⊔ v129527 dep s

end Scale

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ}

def realize (s : Scale) (ζ : w745122 W n) (E : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : w689164 (w667447 ι V)) : W.M.Sub Unit :=
  (x.v011456 fun a => Scale.S dep s (G.w984794 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (G.w616971 ζ E σ)

end

def Comparison (T : w673368) (start : T.V → ℝ) (s : Scale) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w077423 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p) (ζ : w745122 W T.n)
      (σ : ℝ) (X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ w560388.v307400 ζ (σ ^ 2) ∧
      w080701.w369767 (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        w903476 T start (fun x x' => w919496.rel (realize s ζ X σ y' x) (realize s ζ X σ y' x'))
          (fun v l => v023688 (y v l) / J) 0 (1 / m)

end ErdosWoods.Three.Volume
