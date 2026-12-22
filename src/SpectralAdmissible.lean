import SpectralApproximation

/-!
# Open conditions on both matrices and the diagonal logarithm
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {x : E}

open Filter Topology NumberField
namespace Approx
variable {n : ℕ} {M : Pairing ℂ} {f : ℂ × ℂ → Pairing ℂ} {p : ℂ × ℂ}

def Entries (f : ℂ × ℂ → Pairing ℂ) (p : ℂ × ℂ) :=
  ∀ i j, ContinuousAt (fun x => f x i j) p

theorem Entries.back (h : Entries f p) : Entries (fun x => Symmetric.back (f x)) p := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Symmetric.back] <;>
    first | exact h _ _ | exact (h _ _).neg

private theorem continuousAt_finsetSum {α : Type} {u : α → ℂ × ℂ → ℂ}
    (s : Finset α) (h : ∀ i ∈ s, ContinuousAt (u i) p) :
    ContinuousAt (fun x => ∑ i ∈ s, u i x) p := tendsto_finsetSum _ (fun i hi => (h i hi).tendsto)

theorem Entries.power (h : Entries f p) (i j : Rows n) :
    ContinuousAt (fun x => rho n (f x) i j) p := by
  unfold rho
  refine continuousAt_finsetSum _ (fun k _ => continuousAt_finsetSum _ (fun l _ => ?_))
  split
  · unfold binomial
    exact (((h _ _).pow _ |>.mul ((h _ _).pow _)).mul continuousAt_const).mul
      (((h _ _).pow _ |>.mul ((h _ _).pow _)).mul continuousAt_const)
  · exact continuousAt_const

theorem Entries.near (h : Entries f p) (he : Moderate n (f p)) :
    ∀ᶠ x in 𝓝 p, Moderate n (f x) := by
  unfold Moderate
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  exact (((h.power i j).norm.mul continuousAt_const).tendsto).eventually_lt_const (he i j)

theorem rotation (hd : M.det ≠ 0) (hp : p.1 ≠ 0) :
    Entries (fun x => rotate M x.1 x.2) p := by
  have ht : Entries (fun x => trim M x.1 x.2) p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [trim] <;> fun_prop (disch := assumption)
  intro i j
  simp only [rotate,Matrix.mul_apply]
  exact continuousAt_finsetSum _ fun k _ => (ht i k).mul continuousAt_const

def Admissible (n : ℕ) (M : Pairing ℂ) (p : ℂ × ℂ) :=
  p.1 ≠ 0 ∧ Moderate n (rotate M p.1 p.2) ∧ Moderate n (back (rotate M p.1 p.2)) ∧
    |Real.log ‖p.1‖ - Real.log (root M)| < 1 / (n+1:ℝ)

theorem admit (hd : M.det ≠ 0) (n : ℕ) :
    ((root M:ℂ),shift M) ∈ interior {p | Admissible n M p} := by
  let p : ℂ × ℂ := (root M,shift M)
  have hp : p.1 ≠ 0 := Complex.ofReal_ne_zero.mpr (root_pos M hd).ne'
  have hh := rotation hd hp
  obtain ⟨hf,hb⟩ := moderate_pair (ideal M hd) (rotate_det hd hp _) n
  have hl : ContinuousAt (fun x : ℂ × ℂ => |Real.log ‖x.1‖ - Real.log (root M)|) p :=
    (((continuousAt_fst.norm).log (norm_ne_zero_iff.mpr hp)).sub continuousAt_const).abs
  have he := hl.tendsto.eventually_lt_const (u:=1 / (n+1:ℝ)) (by
    simp [p,abs_of_pos (root_pos M hd)]
    positivity)
  rw [mem_interior_iff_mem_nhds]
  exact (continuousAt_fst.eventually_ne hp).and
    ((hh.near hf).and ((hh.back.near hb).and he))

#print axioms admit
end Approx
end ErdosWoods.Comparison.Orders.Symmetric
