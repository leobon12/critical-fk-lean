import CriticalFK.P31SignedAtoms
import CriticalFK.P31PastReadout
import MoT.Pf.S27_F1a

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma cadlag_eval (w : Path) : IsCadlag (eval w) :=
  w.cadlag.continuous_comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))

lemma jump_neg {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
    MoT.Lev.jump (fun u => -f u) t = -MoT.Lev.jump f t := by
  have h := jump_sub (f := fun _ => (0 : ℝ)) (g := f) continuous_const.isCadlag hf t
  simpa only [zero_sub, jump_continuous continuous_const, zero_sub] using h

lemma firstLargeJump_attained (w : Path) {δ : ℝ} (hδ : 0 < δ)
    (hex : ∃ t, δ < |MoT.Lev.jump (eval w) t|) :
    ∃ t : ℝ≥0, 0 < t ∧ firstLargeJump w δ = t ∧
      δ < |MoT.Lev.jump (eval w) t| := by
  obtain ⟨T, hT⟩ := hex
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image
    {t : ℝ≥0 | t ≤ T ∧ δ < |MoT.Lev.jump (eval w) t|} id
    (MoT.Pf.S27_F1.finite_jumps (cadlag_eval w) hδ T) ⟨T, le_rfl, hT⟩
  have hs0 : 0 < s := MoT.Pf.S27_F1.pos_of_jump
    (abs_pos.mp (hδ.trans hs.2))
  refine ⟨s, hs0, le_antisymm ?_ ?_, hs.2⟩
  · exact iInf_le_of_le ⟨s, hs0, hs.2⟩ le_rfl
  · apply le_iInf
    intro t
    apply WithTop.coe_le_coe.mpr
    by_cases ht : t.val ≤ T
    · exact hmin t.val ⟨ht, t.property.2⟩
    · exact hs.1.trans (le_of_not_ge ht)

lemma firstLargeJump_le_iff (w : Path) {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    firstLargeJump w δ ≤ T ↔
      ∃ t ∈ Ioc 0 T, δ < |MoT.Lev.jump (eval w) t| := by
  constructor
  · intro h
    have hex : ∃ t, δ < |MoT.Lev.jump (eval w) t| := by
      by_contra hn
      have he : firstLargeJump w δ = ⊤ := by
        apply le_antisymm le_top
        apply le_iInf
        intro t
        exact False.elim (hn ⟨t.val, t.property.2⟩)
      rw [he] at h
      exact WithTop.not_top_le_coe T h
    obtain ⟨t, ht0, he, ht⟩ := firstLargeJump_attained w hδ hex
    rw [he] at h
    exact ⟨t, ⟨ht0, WithTop.coe_le_coe.mp h⟩, ht⟩
  · rintro ⟨t, ht, hj⟩
    exact (iInf_le_of_le ⟨t, ht.1, hj⟩ le_rfl).trans (WithTop.coe_le_coe.mpr ht.2)

theorem firstLargeJump_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} {Y : Ω → Path}
    (hY : ∀ t, Measurable[𝓕 t] (fun ω => eval (Y ω) t)) {δ : ℝ} (hδ : 0 < δ) :
    IsStoppingTime 𝓕 (fun ω => firstLargeJump (Y ω) δ) := by
  intro T
  have hm : ∀ t ≤ T, Measurable[𝓕 T] (fun ω => eval (Y ω) t) :=
    fun t ht => (hY t).mono (𝓕.mono ht) le_rfl
  have hp := MoT.Pf.S27_F1.measurableSet_det (s := 0) (ε := δ) hm
  have hn := MoT.Pf.S27_F1.measurableSet_det (s := 0) (ε := δ) (fun t ht => (hm t ht).neg)
  convert hp.union hn using 1
  ext ω
  have hc := cadlag_eval (Y ω)
  have hneg : IsCadlag (fun t => -eval (Y ω) t) := by
    have h := (continuous_const.isCadlag.sub hc : IsCadlag ((fun _ => (0 : ℝ)) - eval (Y ω)))
    change IsCadlag (fun t => 0 - eval (Y ω) t) at h
    simpa only [zero_sub] using h
  simp only [Pi.neg_apply] at hn
  simp only [mem_setOf_eq, mem_union, Pi.neg_apply, firstLargeJump_le_iff _ hδ,
    MoT.Pf.S27_F1.det_iff hc hδ.le, MoT.Pf.S27_F1.det_iff hneg hδ.le,
    jump_neg hc, lt_abs, exists_prop, and_or_left, exists_or]

end CriticalFK.P31
