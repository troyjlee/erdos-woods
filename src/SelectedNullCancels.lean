import SelectedNullVanishing

/-!
# Linear combinations on common truncations

Vanishing holds uniformly over moving bounded tests that are zero at
both endpoints. Passing to any positive multiple of the period and
taking real linear combinations preserve this property.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



structure Cancels (k : Mode) (f : ℕ → ℝ) (T : ℕ) : Prop where
  starts : f 0 = 0
  ends : ∀ i, f (T*i) = 0
  bound : ∃ C : ℝ, ∀ n, |f n| ≤ C
  vanish : ∀ (g : ℕ → ℕ → ℝ), (∀ i, g i 0 = 0) → (∀ i, g i (T*i) = 0) →
    ∀ C : ℝ, (∀ i n, |g i n| ≤ C) → Tendsto (fun i => cross k (T*i) f (g i)) atTop (𝓝 0)

namespace Cancels
variable {k : Mode} {f g : ℕ → ℝ} {T V : ℕ}

theorem of_packet (P : Packet k f (fun i => T*i)) : Cancels k f T :=
  ⟨P.starts,P.ends,P.bound,fun u hu hv _ h => P.vanishes u hu hv h⟩

theorem scalar (H : ℕ) (hH : 0 < H) : Cancels .principal (Trace.carry H) H := by
  let _ : NeZero H := ⟨hH.ne'⟩
  exact of_packet (Scalar.packet H)

theorem signed (H : ℕ) (hH : 0 < H) : Cancels .twisted (Twist.wave H) (H*4) := by
  let _ : NeZero H := ⟨hH.ne'⟩
  have eq : (fun i => H*4*i) = (fun i => H*(4*i)) := funext fun _ => mul_assoc _ _ _
  apply of_packet
  rw [eq]
  exact Twist.packet H

theorem dvd (h : Cancels k f T) (hv : 0 < V) (hd : T ∣ V) : Cancels k f V := by
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := Nat.pos_of_mul_pos_left hv
  let _ : NeZero j := ⟨hj.ne'⟩
  refine ⟨h.starts,fun i => by rw [mul_assoc];exact h.ends _,h.bound,?_⟩
  intro u hu hv C hc
  let w (i : ℕ) := if j ∣ i then u (i/j) else 0
  have hw (i : ℕ) : w i 0 = 0 := by unfold w;split <;> simp [hu]
  have he (i : ℕ) : w i (T*i) = 0 := by
    unfold w
    split
    · next hi =>
      obtain ⟨d,rfl⟩ := hi
      rw [Nat.mul_div_cancel_left _ hj,← mul_assoc,hv]
    rfl
  have hb (i n : ℕ) : |w i n| ≤ C := by
    unfold w
    split
    · exact hc _ _
    simpa [hu] using hc 0 0
  have hl := (h.vanish w hw he C hb).comp (cycles j)
  refine hl.congr' (.of_forall fun i => ?_)
  simp [w,Nat.mul_div_cancel_left _ hj,mul_assoc]

theorem zero (k : Mode) (T : ℕ) : Cancels k 0 T := by
  refine ⟨rfl,fun _ => rfl,⟨0,by simp⟩,?_⟩
  intro u _ _ _ _
  have h (i) : cross k (T*i) 0 (u i) = 0 := by
    simpa using cross_smul k (T*i) (0:ℕ → ℝ) (u i) (0:ℝ)
  simp only [h]
  exact tendsto_const_nhds

theorem add (h : Cancels k f T) (l : Cancels k g T) : Cancels k (f+g) T := by
  obtain ⟨a,ha⟩ := h.bound;obtain ⟨b,hb⟩ := l.bound
  refine ⟨by simp [h.starts,l.starts],fun i => by simp [h.ends,l.ends],
    ⟨a+b,fun n => (abs_add_le _ _).trans (add_le_add (ha n) (hb n))⟩,?_⟩
  intro u hu hv c hc
  simpa only [cross_add,zero_add] using! (h.vanish u hu hv c hc).add (l.vanish u hu hv c hc)

theorem smul (h : Cancels k f T) (a : ℝ) : Cancels k (a • f) T := by
  obtain ⟨b,hb⟩ := h.bound
  refine ⟨by simp [h.starts],fun i => by simp [h.ends],
    ⟨|a| * b,fun n => by simpa only [Pi.smul_apply,smul_eq_mul,abs_mul] using
      mul_le_mul_of_nonneg_left (hb n) (abs_nonneg a)⟩,?_⟩
  intro u hu hv c hc
  simpa only [cross_smul,mul_zero] using! (h.vanish u hu hv c hc).const_mul a

theorem sub (h : Cancels k f T) (l : Cancels k g T) : Cancels k (f-g) T := by
  simpa [sub_eq_add_neg] using h.add (l.smul (-1))

theorem sum {ι : Type} (a : Finset ι) {u : ι → ℕ → ℝ} (h : ∀ j, Cancels k (u j) T) :
    Cancels k (∑ j ∈ a, u j) T := by
  induction a using Finset.induction with
  | empty => rw [sum_empty];exact zero _ _
  | @insert i s hi ih => rw [sum_insert hi];exact (h i).add ih

theorem energy_limit (h : Cancels k f T) :
    Tendsto (fun i => energy k (T*i) f) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.bound
  have H := (h.vanish (fun _ => f) (fun _ => h.starts) h.ends C (fun _ => hC)).div_const 2
  simp only [zero_div,cross_self,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at H
  exact H

theorem insert (h : Cancels k f T) (u : ℕ → ℕ → ℝ)
    (hu : ∀ i, u i 0 = 0) (hv : ∀ i, u i (T*i) = 0)
    {C : ℝ} (hc : ∀ i n, |u i n| ≤ C) :
    Tendsto (fun i => energy k (T*i) (f+u i) - energy k (T*i) (u i)) atTop (𝓝 0) := by
  have he := h.energy_limit.add (h.vanish u hu hv C hc)
  rw [zero_add] at he
  exact he.congr' (.of_forall fun i => by dsimp only;rw [energy_add];ring)

end Cancels

end ErdosWoods.Comparison.Orders.Null
