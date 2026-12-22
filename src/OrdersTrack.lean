import OrdersLevelPrice

/-! # Schedules indexed by strictly increasing lists of levels -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width

variable (a : Fin n) (b : Fin c) (i : Fin (k+1))
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open Cone WindowPrice
open Filter

variable {N U ℓ ρ η : ℝ} {I : Sector}
  {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]


abbrev Turn (n c k : ℕ) := Fin n × Fin c × Fin (k+1)
abbrev Track (n c k : ℕ) := List (Turn n c k)

def Track.legal (p : Track n c k) :=
  p.Pairwise (fun u v => u.1 < v.1)

def path (p : Track n c k) :=
  p.flatMap fun z => V.level z.1 z.2.1 z.2.2 β

theorem path_append (p p' : Track n c k) :
    V.path β (p ++ p') = V.path β p ++ V.path β p' := by
  simp [path]

theorem path_one :
    V.path β [(a,b,i)] = V.level a b i β := by
  simp [path]

variable {p : Track n c k}

theorem path_stable (p : Track n c k) : Stable β (V.path β p) :=
  Stable.flatMap _ _ (fun z _ => V.level_stable z.1 z.2.1 z.2.2 β)

theorem path_ordered (h : p.legal) :
    (V.path β p).Pairwise V.scheme.before := by
  rw [path,List.pairwise_flatMap]
  exact ⟨fun z _ => V.level_ordered z.1 z.2.1 z.2.2 β,
    h.imp fun h₀ _ h₁ _ h₂ => V.different _ _ _ β h₀ h₁ h₂⟩

theorem path_paid [IsGalois ℚ K] {P : Operation K D s (V.Index n c)}
    (hp : P ∈ V.path β p) : V.scheme.Paid P := by
  obtain ⟨z,_,h⟩ := List.mem_flatMap.mp hp
  exact V.level_paid z.1 z.2.1 z.2.2 β h

theorem path_covers [IsGalois ℚ K] (Z : V.Display n c H g)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    {P : Operation K D s (V.Index n c)} (hp : P ∈ V.path β p) :
    V.scheme.Covers Z.timeAt he P := by
  obtain ⟨z,_,h⟩ := List.mem_flatMap.mp hp
  exact level_covers z.1 z.2.1 z.2.2 β Z he hd hw h

omit [Fintype α] in
theorem path_before {B : Book α (V.Index n c)}
    (hx : ∀ z, ∀ u ∈ p, (B.spot z).1 < u.1) :
    B.Before V.scheme (V.path β p) := by
  intro z P hp y hy
  obtain ⟨u,hu,hP⟩ := List.mem_flatMap.mp hp
  apply V.first
  change (B.spot z).1 < y.1
  rw [V.within u.1 u.2.1 u.2.2 β hP hy]
  exact hx z u hu

def history (p : Track n c k) :=
  Book.run (V.path β p) (Book.empty Unit (V.Index n c))

theorem history_iff {x : V.Index n c} :
    (V.history β p).Has () x ↔
      ∃ u ∈ p, ∃ P ∈ V.level u.1 u.2.1 u.2.2 β, x ∈ P.cells := by
  rw [history,Book.has_run]
  constructor
  · rintro (⟨i,_⟩|⟨P,hP,h⟩)
    · exact Empty.elim i
    obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp hP
    exact ⟨u,hu,P,he,h⟩
  · rintro ⟨u,hu,P,hP,h⟩
    exact Or.inr ⟨P,List.mem_flatMap.mpr ⟨u,hu,hP⟩,h⟩

theorem history_before {p' : Track n c k} (h : ∀ u ∈ p, ∀ w ∈ p', u.1 < w.1) :
    (V.history β p).Before V.scheme (V.path β p') := by
  apply V.path_before β
  intro z u hu
  have hz : (V.history β p).Has () ((V.history β p).spot z) :=
    ⟨z, Prod.ext (Subsingleton.elim _ _) rfl⟩
  obtain ⟨w,hw,P,hP,hx⟩ := (V.history_iff β).mp hz
  rw [V.within w.1 w.2.1 w.2.2 β hP hx]
  exact h w hw u hu

#print axioms path_ordered
#print axioms history_before
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
