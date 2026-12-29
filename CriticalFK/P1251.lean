import CriticalFK.P1209Plan
import CriticalFK.P1251Loss
import CriticalFK.P1251Chart

/-! P1251: **the deterministic bound if the two sides cover the sphere** (`CriticalFK.P1209.Gap3`). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1251
open S10 P801 P1209 P25 P25.Disc
open P1183 (punct bk bk_ne bk_inv)
open P1187 (up)

/-- The two sides may be exchanged. -/
theorem meet_symm {W W₂ : S10.Wall} {s s₂ : Side} {k n k' n' : ℕ} {c e : ℝ} {v : ℂ → ℝ} {z : ℂ}
    (h : Meet W W₂ s s₂ k n k' n' c e v z) : Meet W₂ W s₂ s k' n' k n e c v z :=
  ⟨h.valid₂, h.valid, h.chart₂, h.chart, ⟨h.mem.2, h.mem.1⟩, by rw [inf_comm]; exact h.harm,
    fun h1 h2 => h.bdd h2 h1, fun ε hε => by
      obtain ⟨t, h0, h1, h2⟩ := h.small ε hε
      exact ⟨t, h0, h1, h2.mono fun j hj => by rwa [add_comm]⟩⟩

/-- A cell may be moved. -/
theorem shift_cell {V : Set ℂ} {z : ℂ} {φ f : ℂ → ℂ} (h : Cell V z φ f) (b : ℂ) :
    Cell ((fun y => y - b) ⁻¹' V) (z + b) (fun y => φ (y - b)) fun x => f x + b := by
  refine ⟨h.isOpen.preimage (continuous_sub_right b), h.dφ.comp (by fun_prop) fun y hy => hy,
    fun y hy => h.mφ hy, h.df.add_const b, fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, ?_⟩
  · simpa using h.mf hx
  · simpa using h.left x hx
  · simp only [h.right _ hy, sub_add_cancel]
  · simp only [h.zero]

/-- **One side of a meeting**: circles near the unit circle with a small mean of `|v - c|`. -/
theorem side_circle {W W₂ : S10.Wall} {s s₂ : Side} {k n k' n' : ℕ} {c e : ℝ} {v : ℂ → ℝ} {z : ℂ}
    (M : Meet W W₂ s s₂ k n k' n' c e v z) (hc : ∀ p, p ∈ W.side s ∨ p ∈ W₂.side s₂) :
    ∃ φ f, Cell (points (sid (rationalPoint k) W s)) (z - rationalPoint k)⁻¹ φ f ∧
      ∀ ε : ℝ, 0 < ε → ∀ r₁ < 1, ∃ r, r₁ < r ∧ 0 < r ∧ r < 1 ∧
        (∀ x, ‖x‖ = r → f x ≠ 0) ∧
        ContinuousOn (fun x => |v (bk (rationalPoint k) (f x)) - c|) (sphere 0 r) ∧
        Real.circleAverage (fun x => |v (bk (rationalPoint k) (f x)) - c|) 0 r ≤ ε := by
  set a := rationalPoint k with ha
  set A := sid a W s with hA
  set O := A ⊓ sid a W₂ s₂ with hO
  have hoff := off_of_dsk M.valid M.chart
  have hL := lifts_of_dsk M.chart
  have hzA := (inv_mem M.valid M.mem.1 hoff).2
  have hsc : IsSimplyConnected (points A) := P1132.simply (sid_disk M.valid M.chart).1
  obtain ⟨φ, f, hf⟩ := exists_cell A.isOpen hsc.isPathConnected.isConnected hsc (fun h => by
    have h1 : Bornology.IsBounded ((A : Window) : Set ℂ) := bdd_of_dsk M.chart
    rw [h] at h1
    exact NormedSpace.unbounded_univ ℝ ℂ h1) hzA
  refine ⟨φ, f, hf, fun ε hε r₁ hr₁ => ?_⟩
  obtain ⟨R, hR0, hR1, hR⟩ := ring M.valid M.valid₂ M.chart hc hf
  set b := lft n with hb
  have eS : H \ up b A = (fun y => y - b) ⁻¹' points A := P1187.compl_up_eq hL
  have hOA : punct O ≤ A := (P1183.punct_le _).trans inf_le_left
  have eC : H \ up b (punct O) = (fun y => y - b) ⁻¹' points (punct O) :=
    P1187.compl_up_eq (hL.mono hOA)
  have hcell : Cell ((fun y => y - b) ⁻¹' points A) ((z - a)⁻¹ + b) (fun y => φ (y - b))
      fun x => f x + b := shift_cell hf b
  have ecomp : connectedComponentIn (H \ up b A) ((z - a)⁻¹ + b) =
      (fun y => y - b) ⁻¹' points A := by
    rw [eS]
    refine IsPreconnected.connectedComponentIn ?_ (by simpa using hzA)
    have e1 : (fun y => y - b) ⁻¹' points A = (fun y => y + b) '' points A := by
      ext y
      exact ⟨fun h => ⟨_, h, sub_add_cancel _ _⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [e1]
    exact hsc.isPathConnected.isConnected.isPreconnected.image _ (by fun_prop)
  rw [← ecomp] at hcell
  have hvc : ContinuousOn (fun y => v (bk a y) - c) (points (punct O)) := by
    have mt := (match_sid a M.valid s).inf (match_sid a M.valid₂ s₂)
    refine ContinuousOn.sub (ContinuousOn.comp (t := points (sideWindow W s ⊓ sideWindow W₂ s₂))
      (fun y hy => (M.harm y hy).1.continuousAt.continuousWithinAt) (fun y hy => ?_)
      fun y hy => (mt y hy.2).1 hy.1) continuousOn_const
    exact ((continuousAt_inv₀ hy.2).add continuousAt_const).continuousWithinAt
  obtain ⟨t, ht, -, hsm⟩ := M.small (ε / 2) (half_pos hε)
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := side_small (P1187.up_rel _ _).2 (P1187.up_rel _ _).2 hcell hR0
    hR1 (fun x hx hxR => by
      rw [eC]
      have := hR x hx hxR
      exact show f x + b - b ∈ points (punct O) by rw [add_sub_cancel_right]; exact this)
    (w := fun y => v (bk a (y - b)) - c) (by
      rw [eC]
      exact hvc.comp (by fun_prop) fun y hy => hy) ht (half_pos hε)
    (hsm.mono fun j hj => le_self_add.trans hj) hr₁
  have hin : ∀ x, ‖x‖ = r → f x ∈ points (punct O) := fun x hx =>
    hR x (by simpa [hx] using h4) (hx ▸ h2)
  refine ⟨r, h1, h3, h4, fun x hx => (hin x hx).2, ?_, ?_⟩
  · exact (hvc.comp (hf.df.continuousOn.mono fun x hx => by
      rw [mem_sphere_zero_iff_norm] at hx; simpa [hx] using h4)
      fun x hx => hin x (by simpa using hx)).abs
  · simp only [add_sub_cancel_right] at h5
    linarith

/-- **The annulus**: the mean lies below the larger height if the two sides cover the sphere. -/
theorem Gap3_of : CriticalFK.P1209.Gap3 := by
  intro W W₂ s s₂ k n k' n' c e v z M hc
  obtain ⟨φ, f, hf, A1⟩ := side_circle M hc
  obtain ⟨φ₂, f₂, hf₂, A2⟩ := side_circle (meet_symm M) fun p => (hc p).symm
  set a := rationalPoint k with ha
  set a' := rationalPoint k' with ha'
  have o1 := off_of_dsk M.valid M.chart
  have o2 := off_of_dsk M.valid₂ M.chart₂
  obtain ⟨u, hu, hue⟩ := extend M.valid M.valid₂ (a := a) M.harm M.bdd
  set O := sid a W s ⊓ sid a W₂ s₂ with hO
  obtain ⟨hza, hzA⟩ := inv_mem M.valid M.mem.1 o1
  have hd : ∀ y ∈ points O, 1 + (a - a') * y ≠ 0 := fun y hy => den_ne M.valid₂ o2 hy.2
  have hm : ∀ y ∈ points O, tau a a' y ∈ points (sid a' W₂ s₂) := fun y hy =>
    (mem_tau M.valid₂ s₂ (hd y hy)).2 hy.2
  have hz0 : (z - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hza)
  have hzO : (z - a)⁻¹ ∈ points O :=
    (((match_sid a M.valid s).inf (match_sid a M.valid₂ s₂)) _ hz0).2 (by
      rw [bk_inv]; exact M.mem)
  have hdt : DifferentiableOn ℂ (tau a a') (points O) := fun y hy =>
    (DifferentiableAt.div (c := fun y : ℂ => y) (d := fun y => 1 + (a - a') * y)
      (by fun_prop) (by fun_prop) (hd y hy)).differentiableWithinAt
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, -, r0, r1, r2, r3, r4⟩ := A1 (ε / 2) (half_pos hε) 0 one_pos
  obtain ⟨q, -, q0, q1, q2, q3, q4⟩ := A2 (ε / 2) (half_pos hε) 0 one_pos
  have key := max_two O.isOpen ((bdd_of_dsk M.chart).subset fun y hy => hy.1) hu
    (F₁ := φ) (F₂ := fun y => φ₂ (tau a a' y)) (hf.dφ.mono fun y hy => hy.1)
    (hf₂.dφ.comp hdt hm) r0 q0 r3 q3 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (b := max c e) (compact_lens M.valid₂ o2 hf hf₂ r1 q1)
    (fun y hy h => by
      have h1 := hf.right y hy.1
      have h2 : y ≠ 0 := h1 ▸ r2 _ h
      simp only [h1]
      rw [hue y h2]
      exact (sub_le_sub_left (le_max_left c e) _).trans (le_abs_self _))
    (fun y hy h => by
      have h1 := hf₂.right _ (hm y hy)
      have h2 : tau a a' y ≠ 0 := h1 ▸ q2 _ h
      have h3 : y ≠ 0 := by rintro rfl; exact h2 (by simp [tau])
      simp only [h1]
      rw [hue y h3, bk_tau h3]
      exact (sub_le_sub_left (le_max_right c e) _).trans (le_abs_self _))
    hzO hf.φ_zero ((congrArg φ₂ (tau_inv hza)).trans hf₂.φ_zero)
  rw [hue _ hz0, bk_inv] at key
  linarith

#print axioms Gap3_of

end CriticalFK.P1251
