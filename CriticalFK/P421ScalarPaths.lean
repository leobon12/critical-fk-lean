import CriticalFK.P34Horizon

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P421

/-- A measurable supremum on the full product space, including the terminal
value. On cadlag paths it is the ordinary compact-interval supremum. -/
def scalarSup (x : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ := max (P34.dsup x T) (x T)
def scalarMax (x : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ := scalarSup (fun t => |x t|) T
def scalarSurvives (x : ℝ≥0 → ℝ) (T : ℝ≥0) (u : ℝ) : Prop :=
  scalarSup (fun t => -x t) T ≤ u

lemma measurable_scalarSup (T : ℝ≥0) : Measurable (fun x => scalarSup x T) :=
  (P34.measurable_dsup T).max (measurable_pi_apply T)

lemma measurable_scalarMax (T : ℝ≥0) : Measurable (fun x => scalarMax x T) :=
  (measurable_scalarSup T).comp (measurable_pi_iff.mpr fun t => (measurable_pi_apply t).abs)

lemma measurableSet_scalarSurvives (T : ℝ≥0) (u : ℝ) :
    MeasurableSet {x | scalarSurvives x T u} :=
  measurableSet_le ((measurable_scalarSup T).comp
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply t).neg)) measurable_const

lemma scalarSup_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (T : ℝ≥0) :
    scalarSup x T = S22.pathSupremum x T := by
  apply le_antisymm
  · exact max_le (P34.dsup_le_sup hx T) (P34.le_sup hx le_rfl)
  apply P34.sup_le
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact le_max_right _ _
  have H := P34.tendsto_up_right hx t
  apply le_of_tendsto H
  filter_upwards [(P34.tendsto_up t).eventually_lt_const ht] with n hn
  exact (P34.le_dsup hx (P34.up_mem n t) hn.le).trans (le_max_left _ _)

lemma scalarMax_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (T : ℝ≥0) :
    scalarMax x T = S22.pathMaximum x T :=
  scalarSup_eq (hx.continuous_comp continuous_abs) T

lemma scalarMax_nonneg (x : ℝ≥0 → ℝ) (T : ℝ≥0) : 0 ≤ scalarMax x T :=
  (abs_nonneg (x T)).trans (le_max_right _ _)

lemma scalarSurvives_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (T : ℝ≥0) (u : ℝ) :
    scalarSurvives x T u ↔ S22.pathSurvives x T u := by
  rw [scalarSurvives, scalarSup_eq (x := fun t => -x t) (hx.continuous_comp continuous_neg)]
  constructor
  · intro h t ht
    have := (P34.le_sup (hx.continuous_comp continuous_neg) ht.2).trans h
    dsimp only [Function.comp_def] at this
    linarith
  · intro h
    exact P34.sup_le fun t ht => by have := h t ⟨zero_le, ht⟩; linarith

lemma scalarMax_time {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {s : ℝ≥0} (hs : 0 < s) :
    S22.pathMaximum (fun t => x (s*t)) 1 = scalarMax x s := by
  rw [scalarMax_eq hx]
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨s*t, ⟨zero_le, by simpa using (mul_le_mul le_rfl ht.2 zero_le zero_le : s*t ≤ s*1)⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t/s, ⟨zero_le, (div_le_one hs).mpr ht.2⟩, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hs.ne']

lemma scalarSurvives_time {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {s : ℝ≥0}
    (hs : 0 < s) (u : ℝ) :
    S22.pathSurvives (fun t => x (s*t)) 1 u ↔ scalarSurvives x s u := by
  rw [scalarSurvives_iff hx]
  constructor
  · intro h t ht
    have := h (t/s) ⟨zero_le, (div_le_one hs).mpr ht.2⟩
    dsimp only at this
    rwa [mul_div_cancel₀ _ hs.ne'] at this
  · intro h t ht
    exact h (s*t) ⟨zero_le, by simpa using (mul_le_mul le_rfl ht.2 zero_le zero_le : s*t ≤ s*1)⟩

lemma scalarMax_split {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s t : ℝ≥0) :
    scalarMax x t ≤ scalarMax x s + scalarMax (fun r => x (s+r)-x s) t := by
  have hshift : IsCadlag (fun r => x (s+r)-x s) := by
    refine ⟨fun r => ?_, fun r => ?_⟩
    · exact ((hx.isRightContinuous (s+r)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨((continuous_const_add s).tendsto r).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun q hq =>
            add_lt_add_right hq s⟩)).sub_const _
    · obtain ⟨v, hv⟩ := hx.tendsto_nhdsLT (s+r)
      exact ⟨v-x s, (hv.comp (tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_const_add s).tendsto r).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun q hq => add_lt_add_right hq s⟩)).sub_const _⟩
  have hmx := scalarMax_eq hx s
  have hmf := scalarMax_eq hshift t
  change scalarMax x s = S22.pathSupremum (fun r => |x r|) s at hmx
  change scalarMax (fun r => x (s+r)-x s) t =
    S22.pathSupremum (fun r => |x (s+r)-x s|) t at hmf
  rw [scalarMax_eq hx]
  apply P34.sup_le
  intro r hr
  rcases le_total r s with hrs | hsr
  · exact (P34.le_sup (hx.continuous_comp continuous_abs) hrs).trans
      (by change S22.pathSupremum (fun r => |x r|) s ≤ _; rw [← hmx]; exact le_add_of_nonneg_right (scalarMax_nonneg _ _))
  · have h1 := P34.le_sup (hshift.continuous_comp continuous_abs)
      (show r-s ≤ t from (tsub_le_self.trans hr))
    change |x (s+(r-s))-x s| ≤ S22.pathSupremum (fun r => |x (s+r)-x s|) t at h1
    rw [add_tsub_cancel_of_le hsr, ← hmf] at h1
    have h2 := P34.le_sup (hx.continuous_comp continuous_abs) (s := s) le_rfl
    change |x s| ≤ S22.pathSupremum (fun r => |x r|) s at h2
    rw [← hmx] at h2
    have h3 := abs_sub_abs_le_abs_sub (x r) (x s)
    linarith

end CriticalFK.P421
