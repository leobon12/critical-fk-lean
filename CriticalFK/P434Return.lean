import CriticalFK.P434Static

/-! P434, part 7: the conditional bound for returns, for all far marks at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N61_1 InteractingSLE.LawUnique
open IGBlueprint.Lib.N8_3Fin (Hit measurableSet_hit measurable_W_at measurable_V_at cum_wd_left cum_wd_right)

/-- Words with weights at most 0 and with total at least -1 on each side, with idle marks at 0. -/
structure Mild (v : Word) : Prop where
  ready : v.ready
  hl : 0 < v.left.length
  hr : 0 < v.right.length
  left : ∀ i, v.ρL i ≤ 0
  right : ∀ j, v.ρR j ≤ 0
  suml : -1 ≤ ∑ i, v.ρL i
  sumr : -1 ≤ ∑ j, v.ρR j

theorem sum_part {ι : Type*} [Fintype ι] {ρ : ι → ℝ} (h : ∀ i, ρ i ≤ 0) (hs : -1 ≤ ∑ i, ρ i) (p : ι → Prop) [DecidablePred p] :
    -1 ≤ ∑ i, (if p i then ρ i else 0) ∧ ∑ i, (if p i then ρ i else 0) ≤ 0 := by
  refine ⟨hs.trans (Finset.sum_le_sum fun i _ => ?_), Finset.sum_nonpos fun i _ => ?_⟩
  · split_ifs
    · exact le_rfl
    · exact h i
  · split_ifs
    · exact h i
    · exact le_rfl

theorem Mild.cum {v : Word} (hv : Mild v) (s : St v.left.length v.right.length) (e : Side) (z : ℝ) :
    -1 ≤ (wd v s).cum e z ∧ (wd v s).cum e z ≤ 0 := by
  cases e
  · rw [cum_wd_left]; exact sum_part hv.left hv.suml _
  · rw [cum_wd_right]; exact sum_part hv.right hv.sumr _

/-- **Returns are unlikely, given the past.** -/
theorem bad_small (Δ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ v : Word, Mild v → ∀ t : ℝ≥0, 0 < t →
    (∀ᵐ a ∂stageLaw 4 v, (t : ℝ≥0∞) < a.life) → ∀ S : Set Past, MeasurableSet S →
      stageLaw 4 v (past t ⁻¹' S ∩ Bad v t K Δ) ≤ ENNReal.ofReal ε * stageLaw 4 v (past t ⁻¹' S) := by
  obtain ⟨K, hK, hcap⟩ := hit_small Δ (half_pos hε)
  refine ⟨K, hK, fun v hv t ht hlife S hS => ?_⟩
  have := StageLaw.isProbabilityMeasure_stageLaw ord4.1 hv.ready.1
  set i₀ : Fin v.left.length := ⟨0, hv.hl⟩
  set j₀ : Fin v.right.length := ⟨0, hv.hr⟩
  set T : PSt v t → Past := pastK v t with hT
  have hTm : Measurable T := past_killed v hv.hl hv.hr t
  have hTa : ∀ a : Stage, (t : ℝ≥0∞) < a.life → T a = past t a := fun a ha => by simp only [hT, pastK]; exact ite_eq_left ha
  have hpm : Measurable fun x : PSt v t => pos (kv v t x) := measurable_pos.comp (measurable_kv v t)
  set E : Set (PSt v t × Curve) := {x | (T x.1 ∈ S ∧ K ≤ (pos (kv v t x.1)).2 j₀ ∧ K ≤ -(pos (kv v t x.1)).1 i₀) ∧
    x.2 ∈ Hit ((pos (kv v t x.1)).2 j₀) Δ ∪ Hit ((pos (kv v t x.1)).1 i₀) Δ} with hE
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun x : PSt v t × Curve => (pos (kv v t x.1)).1 i₀ :=
      ((measurable_pi_apply i₀).comp measurable_fst).comp (hpm.comp measurable_fst)
    have h2 : Measurable fun x : PSt v t × Curve => (pos (kv v t x.1)).2 j₀ :=
      ((measurable_pi_apply j₀).comp measurable_snd).comp (hpm.comp measurable_fst)
    exact (((hTm.comp measurable_fst) hS).inter ((measurableSet_le measurable_const h2).inter (measurableSet_le measurable_const h1.neg))).inter
      (((h2.prodMk measurable_snd) (measurableSet_hit Δ)).union ((h1.prodMk measurable_snd) (measurableSet_hit Δ)))
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} := measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hPm : MeasurableSet (past t ⁻¹' S) := (measurable_past t) hS
  have hsub : (past t ⁻¹' S ∩ Bad v t K Δ : Set Stage) ≤ᵐ[stageLaw 4 v] {a : Stage | (t : ℝ≥0∞) < a.life ∧ (toP v t a, rpath v t a) ∈ E} := by
    filter_upwards [hlife] with a hl ha
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := ha
    refine ⟨hl, ⟨?_, ?_, ?_⟩, ?_⟩
    · show T a ∈ S
      rw [hTa a hl]; exact h1
    · show K ≤ (pos (kv v t a)).2 j₀
      rw [pos_kv v t hl]; exact h2
    · show K ≤ -(pos (kv v t a)).1 i₀
      rw [pos_kv v t hl]
      show K ≤ -(a.V .left 0 t - a.W t)
      rw [neg_sub]; exact h3
    · show rpath v t a ∈ Hit ((pos (kv v t a)).2 j₀) Δ ∪ Hit ((pos (kv v t a)).1 i₀) Δ
      rw [pos_kv v t hl]; exact h4
  refine (measure_mono_ae hsub).trans ?_
  rw [markov_joint ord4.1 hv.ready.1 ht hEm]
  calc ∫⁻ a in {a : Stage | (t : ℝ≥0∞) < a.life}, chordal 4 (a.reword v t) (Prod.mk (toP v t a) ⁻¹' E) ∂stageLaw 4 v
      ≤ ∫⁻ a in {a : Stage | (t : ℝ≥0∞) < a.life}, (past t ⁻¹' S).indicator (fun _ => ENNReal.ofReal ε) a ∂stageLaw 4 v := by
        refine lintegral_mono_ae ((ae_restrict_iff' hSm).2 ?_)
        filter_upwards [N15_1M.ae_ready_reword ord4.1 hv.ready.1 t] with a h2 hl
        by_cases hS' : past t a ∈ S ∧ K ≤ (stSt v t a).2 j₀ ∧ K ≤ -(stSt v t a).1 i₀
        · rw [indicator_of_mem (show a ∈ past t ⁻¹' S from hS'.1)]
          have hr := h2 hl
          have h3 := hcap (a.reword v t) hr (fun s z _ => hv.cum (stSt v t a) s z)
          have h4 := (h3 _ hS'.2.1).1
          have h5 := (h3 _ hS'.2.2).2
          rw [neg_neg] at h5
          refine (measure_mono fun c hc => ?_).trans ((measure_union_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_)))
          · have hc' : c ∈ Hit ((pos (kv v t a)).2 j₀) Δ ∪ Hit ((pos (kv v t a)).1 i₀) Δ := hc.2
            rwa [pos_kv v t hl] at hc'
          · rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
        · refine (measure_mono (t := ∅) fun c hc => hS' ?_).trans (by simp)
          have hc' : T a ∈ S ∧ K ≤ (pos (kv v t a)).2 j₀ ∧ K ≤ -(pos (kv v t a)).1 i₀ := hc.1
          rw [pos_kv v t hl] at hc'
          rwa [hTa a hl] at hc'
    _ ≤ ∫⁻ a, (past t ⁻¹' S).indicator (fun _ => ENNReal.ofReal ε) a ∂stageLaw 4 v := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ε * stageLaw 4 v (past t ⁻¹' S) := lintegral_indicator_const hPm _

end CriticalFK.P434
