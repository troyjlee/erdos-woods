import Three.Window.Comparison
import Three.Charts.Specific
import Three.Arithmetic.Adjusted

/-! # Lifting the test graph after the rounding refund -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open Bridge (scale)
open Arithmetic (OriginBound Bounded)
variable {F : ℝ} {J₀ : ℕ}

def adjusted := w405816 e table

def initial (v : adjusted.V) : ℝ := (1-e)*start v-e

theorem quarter : e ≤ 1/4 := by norm_num [e]

theorem origin : OriginBound adjusted initial := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  change 0 ≤ (1-e)*(10626/10000*e)-e ∧ (1-e)*(10626/10000*e)-e ≤ (scale:ℝ)
  unfold e
  constructor <;> linarith only [Rule.scale_big]

/-- The grid only needs nonnegative widths after adjustment. Checking this
on the atoms permits a grid order slightly below twice the tolerance. -/
private theorem valid_map {x : Rule.Expr}
    (ok : x.v783589 (fun a => Rule.Valid a ∧ Small a))
    (wide : x.v783589 (w714560 (3/2*e))) :
    (x.map (w300223 e)).v783589 (fun a => Rule.Valid a ∧ Small a) := by
  have he := e_pos
  induction x with
  | atom a =>
    cases a with
    | t z U q =>
      have h : 3/2*e ≤ q := wide
      have u : q ≤ scale := ok.1.2.2
      refine ⟨⟨ok.1.1,?_,?_⟩,ok.2⟩
      · unfold e at *
        linarith
      · unfold e at *
        linarith
    | c ω g =>
      have big : (1:ℝ) ≤ scale := by linarith only [Rule.scale_big]
      obtain ⟨⟨a,b,(c : 0 ≤ g),(d : g ≤ scale)⟩,_⟩ := ok
      refine ⟨⟨a,b,?_,?_⟩,True.intro⟩
      · unfold e
        linarith
      · unfold e
        linarith
  | sup x y ih ih' => exact ⟨ih ok.1 wide.1,ih' ok.2 wide.2⟩
  | inf x y ih ih' => exact ⟨ih ok.1 wide.1,ih' ok.2 wide.2⟩

theorem adjusted_ok : adjusted.v855993 := by
  have wf := table_ok
  refine ⟨wf.card,wf.ne,wf.dep,wf.tau,wf.zero,?_,fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg w756867 (w559550 table.o r)).trans (w935253 _ _)
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁,_,h₃⟩ := wf.rule r hr
    obtain rfl := one_rule hr
    refine ⟨⟨h₁.1,w010178 e_pos.le quarter ?_ h₁.2.2⟩,?_,fun f' hf' => ?_⟩
    · change 2*e ≤ 20002/10000*e
      linarith only [e_pos]
    · change ((w932840 e single).K .orig).v783589 (fun a => Rule.Valid a ∧ Small a)
      rw [w559550]
      exact valid_map main_ok main_width
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1,mul_nonneg (by linarith only [quarter]) (h₃ f hf).2⟩

theorem size (hs : scale ≤ k) (ha : s.A ≤ k) (he : s.ε ≤ 1)
    (hn : s.N ≤ 1) (inv : 1 ≤ k * s.N) : Bounded adjusted s k :=
  ⟨adjusted_ok,coeff_le,hs,ha,he,hn,inv⟩


def graph : Charts.Test adjusted Rule.capacity where
  r := w932840 e single
  f := ⟨factor.ϖ,(1-e)*price,combined.map (w300223 e)⟩
  single := rfl
  factor := rfl
  card := Volume.coordinate_count
  budget := by
    change 82*(2*w756867 (combined.map (w300223 e))+11) ≤ Rule.capacity
    rw [w935253, combined_count]
    exact le_rfl
  price := by
    change (1-e)*price ≤ 1
    norm_num [e,price]
  cost := by
    change (1-e)*gamma+e ≤ 1
    norm_num [e,gamma]

#print axioms graph
end ErdosWoods.Three.Window
