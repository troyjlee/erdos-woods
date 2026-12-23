import Three.Balance.ComparisonLaw
import Three.Cutoff.Ready
import Three.Refine.Estimates

/-!
# Separating local volume from the precision of the arithmetic comparison

The geometric lower bound still uses the full value of m. The factor F
normalizes all lengths. Only F times the arithmetic error needs to fit
within the remaining margin of the single rule.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 2600
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Balance
open w357961 w439130 w439130.E w439130.w873140 w357961.w075803
open w403962 w403962.w816080
open Threshold
open Bridge (scale)
open Arithmetic (Bounded adjusted initial)
open Charts (graph)
open Rule (capacity table start)
variable {s : Volume.Scale} {F J ε : ℝ} {m Q D : ℕ}

def error (s : Volume.Scale) (ε : ℝ) : ℝ :=
  13*capacity*ε/s.base.N + 6*(capacity*ε)

theorem transfer (I : Volume.Inputs s F m) (b : Bounded adjusted s.base scale)
    (hd : s.δ ≤ 1) (hn : s.base.N ≤ 1) (he : 0 ≤ ε) (hj : 0 < J)
    (pay : F * error s ε ≤ (1-e)*(5*e))
    (frames : Arithmetic.Frames adjusted s.base scale capacity m D J ε (graph.list s initial)) :
    Required D J := by
  have km := I.km
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have le := Volume.e_small
  intro M hM hM'
  obtain ⟨q,hq,hqM,cap,hy⟩ := frames M hM hM'
  refine ⟨q,hq,hqM,cap,fun y a hV => ?_⟩
  have ad := w407216 (e:=e) hV
  obtain ⟨B,p,hp,hp0,W,ζ,σ,X,away,ex,un,floor,bound,ok⟩ := hy y a ad
  have pσ : 0 < σ := pm.trans_le floor
  have σ1 : 1 ≤ σ := (show (1:ℝ) ≤ m from by exact_mod_cast (show 1 ≤ m by omega)).trans floor
  have eq : (1-e)*(s.base.N*σ) ≤ σ :=
    (mul_le_of_le_one_left (mul_nonneg s.base.w161285.le pσ.le) (by linarith only [e_pos])).trans
      (mul_le_of_le_one_left pσ.le hn)
  refine ⟨p,hp,(1-e)*(s.base.N*σ),away,?_,?_,?_,fun y' hy' => ?_⟩
  · exact_mod_cast (show (scale:ℝ)+1 ≤ m by exact_mod_cast km).trans
      (floor.trans ((le_self_pow₀ σ1 (by norm_num : (3:ℕ)≠0)).trans bound))
  · exact I.low.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left floor s.base.w161285.le)
      (by linarith only [le]))
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith only [le])
      (mul_nonneg s.base.w161285.le pσ.le)) eq 3).trans bound
  have laws := I.law p W ζ σ X y' ex un floor bound
  have rules := graph.transferAt (s:=s) (η:=error s ε) b hd Arithmetic.origin he hj ad
    hy' B (ok y' hy') le_rfl
  refine ⟨_,laws,w106077 (T:=table) e_pos.le le I.nonneg pay ?_ rules⟩
  exact laws.nonneg

#print axioms transfer
end ErdosWoods.Three.Balance
