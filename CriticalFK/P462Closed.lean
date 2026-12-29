import CriticalFK.S44Defs
import IGBlueprint.Lib.N35_3FinRebMrk

/-! P462, 3: two runs around one closed curve differ by an increasing change of time, if their winding numbers agree. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal Classical
namespace CriticalFK.P462
open S44

/-- A strictly monotone map onto an interval is continuous. -/
theorem mono_cont {β : Type*} [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {ρ : ℝ≥0 → β} {a b : ℝ≥0}
    (hm : StrictMonoOn ρ (Icc a b)) (hs : OrdConnected (ρ '' Icc a b)) : ContinuousOn ρ (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (hm.orderIso ρ (Icc a b)).continuous

theorem anti_cont {ρ : ℝ≥0 → ℝ≥0} {a b : ℝ≥0}
    (hm : StrictAntiOn ρ (Icc a b)) (hs : OrdConnected (ρ '' Icc a b)) : ContinuousOn ρ (Icc a b) := by
  have h : ContinuousOn (OrderDual.toDual ∘ ρ) (Icc a b) := by
    refine mono_cont (β := ℝ≥0ᵒᵈ) hm.dual_right ?_
    have e : (OrderDual.toDual ∘ ρ) '' Icc a b = OrderDual.ofDual ⁻¹' (ρ '' Icc a b) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, e⟩; exact ⟨t, ht, e⟩
    rw [e]
    exact hs.dual
  exact h

variable {f l : ℝ≥0 → ℂ} {a b c d : ℝ≥0}

/-- **Two runs around one closed curve.** -/
theorem reparam (hab : a < b) (hcd : c < d) (hf : ContinuousOn f (Icc a b)) (hl : ContinuousOn l (Icc c d))
    (hfi : InjOn f (Ico a b)) (hli : InjOn l (Ico c d)) (hfe : f a = f b) (hle : l c = l d) (h0 : f a = l c)
    (him : f '' Icc a b = l '' Icc c d) :
    ∃ ρ : ℝ≥0 → ℝ≥0, (StrictMonoOn ρ (Icc a b) ∧ ρ a = c ∧ ρ b = d ∨ StrictAntiOn ρ (Icc a b) ∧ ρ a = d ∧ ρ b = c) ∧
      ρ '' Icc a b = Icc c d ∧ ∀ t ∈ Icc a b, f t = l (ρ t) := by
  have hfn : ∀ t ∈ Ioo a b, f t ≠ l c := fun t ht e =>
    ht.1.ne' (hfi ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hab⟩ (e.trans h0.symm))
  have hln : ∀ s ∈ Ioo c d, l s ≠ f a := fun s hs e =>
    hs.1.ne' (hli ⟨hs.1.le, hs.2⟩ ⟨le_rfl, hcd⟩ (e.trans h0))
  have hex : ∀ t, ∃ s, t ∈ Ioo a b → s ∈ Ioo c d ∧ l s = f t := by
    intro t
    by_cases ht : t ∈ Ioo a b
    · obtain ⟨s, hs, e⟩ : f t ∈ l '' Icc c d := him ▸ mem_image_of_mem f (Ioo_subset_Icc_self ht)
      refine ⟨s, fun _ => ⟨⟨lt_of_le_of_ne hs.1 fun k => ?_, lt_of_le_of_ne hs.2 fun k => ?_⟩, e⟩⟩
      · exact hfn t ht (by rw [← e, k])
      · exact hfn t ht (by rw [← e, k, hle])
    · exact ⟨0, fun k => absurd k ht⟩
  choose σ hσ using hex
  have hσi : InjOn σ (Ioo a b) := fun s hs t ht e =>
    hfi ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ (by rw [← (hσ s hs).2, ← (hσ t ht).2, e])
  have hσs : ∀ s ∈ Ioo c d, ∃ t ∈ Ioo a b, σ t = s := by
    intro s hs
    obtain ⟨t, ht, e⟩ : l s ∈ f '' Icc a b := him ▸ mem_image_of_mem l (Ioo_subset_Icc_self hs)
    have ht' : t ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne ht.1 fun k => ?_, lt_of_le_of_ne ht.2 fun k => ?_⟩
      · exact hln s hs (by rw [← e, k])
      · exact hln s hs (by rw [← e, k, hfe])
    exact ⟨t, ht', hli ⟨(hσ t ht').1.1.le, (hσ t ht').1.2⟩ ⟨hs.1.le, hs.2⟩ ((hσ t ht').2.trans e)⟩
  have hσc : ContinuousOn σ (Ioo a b) := by
    rw [continuousOn_iff_isClosed]
    intro K hK
    have hc1 : IsClosed (l '' (K ∩ Icc c d)) :=
      ((isCompact_Icc.inter_left hK).image_of_continuousOn (hl.mono inter_subset_right)).isClosed
    refine ⟨Icc a b ∩ f ⁻¹' (l '' (K ∩ Icc c d)), hf.preimage_isClosed_of_isClosed isClosed_Icc hc1, ?_⟩
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Ioo_subset_Icc_self h2, σ t, ⟨h1, Ioo_subset_Icc_self (hσ t h2).1⟩, (hσ t h2).2⟩, h2⟩
    · rintro ⟨⟨-, s, ⟨h1, h2⟩, e⟩, h3⟩
      have hs : s ∈ Ico c d := ⟨h2.1, lt_of_le_of_ne h2.2 fun k => hfn t h3 (by rw [← e, k, hle])⟩
      have : σ t = s := hli ⟨(hσ t h3).1.1.le, (hσ t h3).1.2⟩ hs ((hσ t h3).2.trans e.symm)
      exact ⟨by rw [mem_preimage, this]; exact h1, h3⟩
  -- the extension to the closed interval by any two values
  have ext : ∀ p q : ℝ≥0, (p = c ∧ q = d ∨ p = d ∧ q = c) → ∃ ρ : ℝ≥0 → ℝ≥0, ρ a = p ∧ ρ b = q ∧ EqOn ρ σ (Ioo a b) ∧
      ρ '' Icc a b = Icc c d ∧ ∀ t ∈ Icc a b, f t = l (ρ t) := by
    intro p q hpq
    have hp : p ∈ Icc c d ∧ l p = l c := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨le_rfl, hcd.le⟩, rfl⟩
      · exact ⟨⟨hcd.le, le_rfl⟩, hle.symm⟩
    have hq : q ∈ Icc c d ∧ l q = l c := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨hcd.le, le_rfl⟩, hle.symm⟩
      · exact ⟨⟨le_rfl, hcd.le⟩, rfl⟩
    let ρ : ℝ≥0 → ℝ≥0 := fun t => if t = a then p else if t = b then q else σ t
    have ra : ρ a = p := by simp [ρ]
    have rb : ρ b = q := by simp [ρ, hab.ne']
    have ri : EqOn ρ σ (Ioo a b) := fun t ht => by simp [ρ, ht.1.ne', ht.2.ne]
    have cases : ∀ t ∈ Icc a b, t = a ∨ t = b ∨ t ∈ Ioo a b := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with k | k
      · exact Or.inl k.symm
      · rcases eq_or_lt_of_le ht.2 with k' | k'
        · exact Or.inr (Or.inl k')
        · exact Or.inr (Or.inr ⟨k, k'⟩)
    refine ⟨ρ, ra, rb, ri, subset_antisymm ?_ ?_, fun t ht => ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases cases t ht with rfl | rfl | k
      · rw [ra]; exact hp.1
      · rw [rb]; exact hq.1
      · rw [ri k]; exact Ioo_subset_Icc_self (hσ t k).1
    · intro s hs
      have hpq' : (s = p ∨ s = q) ∨ s ∈ Ioo c d := by
        rcases eq_or_lt_of_le hs.1 with k | k
        · left; rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, k]
          · right; rw [h2, k]
        · rcases eq_or_lt_of_le hs.2 with k' | k'
          · left; rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right; rw [h2, k']
            · left; rw [h1, k']
          · exact Or.inr ⟨k, k'⟩
      rcases hpq' with (k | k) | k
      · exact ⟨a, ⟨le_rfl, hab.le⟩, ra.trans k.symm⟩
      · exact ⟨b, ⟨hab.le, le_rfl⟩, rb.trans k.symm⟩
      · obtain ⟨t, ht, e⟩ := hσs s k
        exact ⟨t, Ioo_subset_Icc_self ht, (ri ht).trans e⟩
    · rcases cases t ht with rfl | rfl | k
      · rw [ra, hp.2, h0]
      · rw [rb, hq.2, ← hfe, h0]
      · rw [ri k, (hσ t k).2]
  rcases hσc.strictMonoOn_of_injOn_Ioo hab hσi with hm | hm
  · obtain ⟨ρ, ra, rb, ri, rs, rf⟩ := ext c d (Or.inl ⟨rfl, rfl⟩)
    refine ⟨ρ, Or.inl ⟨?_, ra, rb⟩, rs, rf⟩
    intro s hs t ht hst
    rcases eq_or_lt_of_le hs.1 with k | k
    · rcases eq_or_lt_of_le ht.2 with k' | k'
      · rw [← k, k', ra, rb]; exact hcd
      · have : t ∈ Ioo a b := ⟨k ▸ hst, k'⟩
        rw [← k, ra, ri this]; exact (hσ t this).1.1
    · have hs' : s ∈ Ioo a b := ⟨k, hst.trans_le ht.2⟩
      rcases eq_or_lt_of_le ht.2 with k' | k'
      · rw [k', rb, ri hs']; exact (hσ s hs').1.2
      · have : t ∈ Ioo a b := ⟨k.trans hst, k'⟩
        rw [ri hs', ri this]; exact hm hs' this hst
  · obtain ⟨ρ, ra, rb, ri, rs, rf⟩ := ext d c (Or.inr ⟨rfl, rfl⟩)
    refine ⟨ρ, Or.inr ⟨?_, ra, rb⟩, rs, rf⟩
    intro s hs t ht hst
    rcases eq_or_lt_of_le hs.1 with k | k
    · rcases eq_or_lt_of_le ht.2 with k' | k'
      · rw [← k, k', ra, rb]; exact hcd
      · have : t ∈ Ioo a b := ⟨k ▸ hst, k'⟩
        rw [← k, ra, ri this]; exact (hσ t this).1.2
    · have hs' : s ∈ Ioo a b := ⟨k, hst.trans_le ht.2⟩
      rcases eq_or_lt_of_le ht.2 with k' | k'
      · rw [k', rb, ri hs']; exact (hσ s hs').1.1
      · have : t ∈ Ioo a b := ⟨k.trans hst, k'⟩
        rw [ri hs', ri this]; exact hm hs' this hst

/-- Two lifts of the angle have the same total change. -/
theorem lift_change {φ ψ : ℝ≥0 → ℝ} {z : ℂ} (hab : a ≤ b) (h1 : ContinuousOn φ (Icc a b)) (h2 : ContinuousOn ψ (Icc a b))
    (e1 : ∀ t ∈ Icc a b, f t ≠ z ∧ f t - z = ‖f t - z‖ * cis (φ t))
    (e2 : ∀ t ∈ Icc a b, f t - z = ‖f t - z‖ * cis (ψ t)) : φ b - φ a = ψ b - ψ a := by
  have hm : MapsTo Real.toNNReal (Icc (a : ℝ) b) (Icc a b) := fun t ht =>
    ⟨by simpa using Real.toNNReal_le_toNNReal ht.1, by simpa using Real.toNNReal_le_toNNReal ht.2⟩
  have hc : ContinuousOn (fun t : ℝ => φ t.toNNReal - ψ t.toNNReal) (Icc (a : ℝ) b) :=
    (h1.comp continuous_real_toNNReal.continuousOn hm).sub (h2.comp continuous_real_toNNReal.continuousOn hm)
  have key : ∀ t ∈ Icc a b, cis (φ t - ψ t) = 1 := by
    intro t ht
    have hn : ((‖f t - z‖ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]; exact sub_ne_zero.2 (e1 t ht).1
    have h : cis (φ t) = cis (ψ t) := mul_left_cancel₀ hn ((e1 t ht).2.symm.trans (e2 t ht))
    unfold cis at h ⊢
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have hab' : (a : ℝ) ≤ b := hab
  have h := IGBlueprint.Lib.N35_3.Reb.const_of_cis isPreconnected_Icc hc
    (fun x hx => key _ (hm hx)) (x := (a : ℝ)) (y := (b : ℝ)) ⟨le_rfl, hab'⟩ ⟨hab', le_rfl⟩
  simp only [Real.toNNReal_coe] at h
  linarith

/-- **The change of time is increasing** if both runs wind equally often, not zero times. -/
theorem reparam_mono (hab : a < b) (hcd : c < d) (hf : ContinuousOn f (Icc a b)) (hl : ContinuousOn l (Icc c d))
    (hfi : InjOn f (Ico a b)) (hli : InjOn l (Ico c d)) (hfe : f a = f b) (hle : l c = l d) (h0 : f a = l c)
    (him : f '' Icc a b = l '' Icc c d) {z : ℂ} {k : ℤ} (hk : k ≠ 0) (w1 : Winds f a b z k) (w2 : Winds l c d z k) :
    ∃ ρ : ℝ≥0 → ℝ≥0, StrictMonoOn ρ (Icc a b) ∧ ρ a = c ∧ ρ b = d ∧
      ρ '' Icc a b = Icc c d ∧ ∀ t ∈ Icc a b, f t = l (ρ t) := by
  obtain ⟨ρ, hρ, hs, he⟩ := reparam hab hcd hf hl hfi hli hfe hle h0 him
  rcases hρ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨ρ, h1, h2, h3, hs, he⟩
  · exfalso
    obtain ⟨φ, p1, p2, p3⟩ := w1
    obtain ⟨ψ, q1, q2, q3⟩ := w2
    have hm : MapsTo ρ (Icc a b) (Icc c d) := fun t ht => hs ▸ mem_image_of_mem ρ ht
    have h := lift_change (ψ := ψ ∘ ρ) hab.le p1 (q1.comp (anti_cont h1 (hs ▸ ordConnected_Icc)) hm) p2
      fun t ht => by rw [he t ht]; exact (q2 _ (hm ht)).2
    simp only [Function.comp_apply, h2, h3] at h
    have h4 : 2 * Real.pi * (k : ℝ) = 0 := by linarith
    have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    exact mul_ne_zero (by positivity) this h4

end CriticalFK.P462
