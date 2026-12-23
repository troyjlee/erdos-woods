import Three.Balance.Separate
import Three.Window.Graph
import Three.Window.Inputs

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
namespace ErdosWoods.Three.Window
open w357961 w439130 w439130.E w439130.w873140 w357961.w075803
open w403962 w403962.w816080
open w357961.w560388 (w689164)
open Rule (capacity)
open Balance (error)
open Bridge (scale)
open Arithmetic (Bounded)
variable {s : Volume.Scale} {F J ε : ℝ} {m Q D : ℕ}

private theorem compatible {q : ℕ} {y : Rule.table.V → Rule.table.ι → ℤ}
    {a : Rule.table.V → Rule.table.ι → ℕ} (h : w077423 Rule.table D J q y a) :
    w077423 table D J q y a := by
  obtain ⟨hz,ha,hs,_,hp⟩ := h
  refine ⟨hz,ha,hs,?_,?_⟩
  · intro r hr i
    obtain rfl := one_rule hr
    exact .inl rfl
  intro r hr
  obtain rfl := one_rule hr
  refine ⟨?_, List.pairwise_singleton _ factor⟩
  intro f hf
  obtain rfl := one_factor hf
  exact (hp Rule.single (List.mem_singleton_self _)).1 Rule.factor (List.mem_singleton_self _)

/-- The only cost for undoing the contraction is e/(1-e) per rounding. -/
private theorem rate {T : w673368} {w441847 : T.V → ℝ} {e : ℝ}
    {len : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (w681963 : e ≤ 1 / 1001) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (w689164.map (w300223 e) x) (w689164.map (w300223 e) x'))
    (h : w903476 (w405816 e T) (fun v => (1 - e) * w441847 v - e) len dp 0 η) :
    w903476 T w441847 (fun x x' => F * len (x.map (w300223 e)) (x'.map (w300223 e))) dp (1001/1000 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [w559550] at h₀
  have h₁ : ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((v466245 w441847 r).map (w300223 e)) f.P +
      len ((v466245 w441847 r).map (w300223 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((v466245 w441847 r).map (w300223 e)) (f.P.map (w300223 e)) +
        F * len ((v466245 w441847 r).map (w300223 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (v466245 w441847 r) (r.K T.o)
  change F * ((((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((v466245 w441847 r).map (w300223 e)) ((r.K T.o).map (w300223 e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg he (sub_nonneg.mpr w681963)]) h₄

theorem transfer (I : Inputs s F m) (b : Bounded adjusted s.base scale)
    (hd : s.δ ≤ 1) (hn : s.base.N ≤ 1) (he : 0 ≤ ε) (hj : 0 < J)
    (pay : F * error s ε ≤ (1-e)*(e/12))
    (frames : Arithmetic.Frames adjusted s.base scale capacity m D J ε (graph.list s initial)) :
    Required D J := by
  have km := I.km
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have le := quarter
  intro M hM hM'
  obtain ⟨q,hq,hqM,cap,hy⟩ := frames M hM hM'
  refine ⟨q,hq,hqM,cap,fun y a hV => ?_⟩
  have ad := w407216 (e:=e) (compatible hV)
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
  have rules := graph.transferAt (s:=s) (η:=error s ε) b hd origin he hj ad
    hy' B (ok y' hy') le_rfl
  refine ⟨_,laws,rate (T:=table) e_pos.le (by norm_num [e]) I.nonneg pay ?_ rules⟩
  exact laws.nonneg

#print axioms transfer
end ErdosWoods.Three.Window
