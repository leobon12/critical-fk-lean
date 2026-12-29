import CriticalFK.P131Sample
import CriticalFK.P131Pull
import CriticalFK.S04Statements4

/-! P131: the laws of Section 4 at every parameter which is used, the access constant as one function of the field,
and the small measure theory of all three statements. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

theorem data_of (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hγ : Subcritical γ ∨ γ = 2) (hs : 0 < s) : Data γ s := by
  rcases hγ with h | rfl
  · exact ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) h.1, h.2.le, hs, diskLaw_prob h s, measurable_sample h s, diskLaw_good h hs,
      marking_identity h hs, Or.inl h⟩
  · obtain ⟨a1, a2⟩ := (h1 s hs).1 2 (Or.inr rfl)
    exact ⟨two_pos, le_rfl, hs, a2, a1, (h2 s hs).2.1.mono fun d hd => hd.1, (h2 s hs).1, Or.inr rfl⟩

/-- A property of the image of a sample is a property of its law: no measurability of the property is needed. -/
theorem ae_push {Ω F : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace F]
    [StandardBorelSpace F] {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → F} (hD : Measurable D) {p : F → Prop}
    (h : ∀ᵐ ω ∂P, p (D ω)) : ∀ᵐ x ∂P.map D, p x := by
  obtain ⟨H, mH, h2, h3⟩ := factor P hD (K := fun _ => 0) measurable_const
  have h4 := h3 (fun x T => p x ∨ T = ⊤) (h.mono fun ω h => Or.inl h)
    (fun _ T T' hT h => h.imp id fun e => top_le_iff.1 (by rw [← e]; exact hT))
    (fun x T H => by
      rcases eq_or_ne T ⊤ with h | h
      · exact Or.inr h
      · exact Or.inl ((H (T + 1) (ENNReal.lt_add_right h one_ne_zero)).resolve_right (by simp [h])))
  have h5 : ∀ᵐ x ∂P.map D, H x ≤ 0 := (ae_map_iff hD.aemeasurable (measurableSet_le mH measurable_const)).2 h2
  filter_upwards [h4, h5] with x a b
  exact a.resolve_right fun h => by rw [h] at b; exact absurd b (by simp)

theorem prob_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The law of the field on the strip. -/
def fieldLaw (γ s : ℝ) : Measure StripField := (shapeLaw γ).map (S04.diskField γ s)

theorem Data.fst (H : Data γ s) : (diskLaw γ s).map Prod.fst = fieldLaw γ s := by
  rw [diskLaw, Measure.map_map measurable_fst H.meas]; rfl

theorem Data.fieldProb (H : Data γ s) : IsProbabilityMeasure (fieldLaw γ s) := by
  have := H.shape; exact prob_map H.field

theorem Data.half (H : Data γ s) : diskHalfLaw γ s = (fieldLaw γ s).map (ofStrip γ) := by
  rw [fieldLaw, Measure.map_map (measurable_ofStrip γ) H.field]; rfl

theorem Data.halfLoc (H : Data γ s) : LocGFF hWin (diskHalfLaw γ s) := disk_loc ⟨H.pos, H.le⟩ H.field

theorem measurable_toStrip (γ : ℝ) : Measurable (toStrip γ) := measurable_chg γ S06P9.conf_exp

theorem Data.strip (H : Data γ s) : fieldLaw γ s = (diskHalfLaw γ s).map (toStrip γ) := by
  rw [H.half, Measure.map_map (measurable_toStrip γ) (measurable_ofStrip γ)]
  have : (toStrip γ ∘ ofStrip γ) = id := funext fun h => S06P9.toStrip_ofStrip γ h
  rw [this, Measure.map_id]

theorem Data.stripLoc (H : Data γ s) : LocGFF quantumStrip (fieldLaw γ s) := by
  rw [H.strip]; exact S03S2.locGFF_chg γ S06P9.conf_exp H.halfLoc

/-- **The access constant.** One function of the field, for all perimeters. -/
theorem access (e : E4_1) (m : U4_10_moments) (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) {M : ℝ} (hM : 0 < M) :
    ∃ θ ∈ Ioo (1/2 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0, ∃ H : ℝ → StripField → ℝ≥0∞, (∀ γ, Measurable (H γ)) ∧
      ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s > 0, Data γ s ∧
        ∫⁻ h, H γ (unitField γ s h) ^ M ∂fieldLaw γ s ≤ ENNReal.ofReal C ∧
        ∀ᵐ h ∂fieldLaw γ s, ∀ T > H γ (unitField γ s h), AccessBoundLocal γ θ s h (stripLength γ h) T := by
  obtain ⟨θ, hθ, g₁, hg₁, C, hC, a⟩ := m M hM
  obtain ⟨g₂, hg₂, b⟩ := e θ ⟨by linarith [hθ.1], hθ.2⟩
  have h83 : Real.sqrt (8 / 3) < 2 := by
    rw [Real.sqrt_lt' two_pos]; norm_num
  let γ₀ := max (max g₁ g₂) (Real.sqrt (8 / 3))
  have hd : ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s > 0, Data γ s := fun γ hγ s hs => data_of h1 h2 (by
    rcases hγ.2.lt_or_eq with h | h
    · exact Or.inl ⟨(le_max_right _ _).trans_lt hγ.1, h⟩
    · exact Or.inr h) hs
  have key : ∀ γ : ℝ, ∃ H : StripField → ℝ≥0∞, Measurable H ∧ (γ ∈ Ioc γ₀ (2 : ℝ) →
      (∀ᵐ ω ∂shapeLaw γ, H (S04.diskField γ 1 ω) ≤ accessVersion γ θ ω) ∧
      ∀ s > 0, ∀ᵐ ω ∂shapeLaw γ, unitField γ s (S04.diskField γ s ω) = S04.diskField γ 1 ω ∧
        ∀ T > H (unitField γ s (S04.diskField γ s ω)),
          AccessBoundLocal γ θ s (S04.diskField γ s ω) (stripLength γ (S04.diskField γ s ω)) T) := fun γ => by
    by_cases hγ : γ ∈ Ioc γ₀ (2 : ℝ)
    · have D := hd γ hγ 1 one_pos
      have := D.shape
      obtain ⟨H, c1, c2, c3⟩ := exists_access (γ := γ) (θ := θ) D.field
        ((ae_of_ae_map D.meas.aemeasurable D.circle).mono fun ω h => by
          rw [h.2.1]; simp)
        (fun s hs => b γ ⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt hγ.1, hγ.2⟩ (fun _ => s) measurable_const fun _ => hs)
        (a γ ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hγ.1, hγ.2⟩).1
        (a γ ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hγ.1, hγ.2⟩).2.1
      exact ⟨H, c1, fun _ => ⟨c2, c3⟩⟩
    · exact ⟨0, measurable_const, fun h => absurd h hγ⟩
  choose H mH hH using key
  refine ⟨θ, hθ, γ₀, ⟨(hg₁.1.trans_le (le_max_left _ _)).trans_le (le_max_left _ _), max_lt (max_lt hg₁.2 hg₂.2) h83⟩, C, hC, H, mH,
    fun γ hγ s hs => ?_⟩
  have D := hd γ hγ s hs
  have := D.shape
  obtain ⟨c1, c2⟩ := hH γ hγ
  have mu : Measurable (unitField γ s) := (measurable_unitField γ).comp measurable_prodMk_left
  refine ⟨D, ?_, ae_push D.field ((c2 s hs).mono fun ω h => h.2)⟩
  rw [fieldLaw, lintegral_map (f := fun h => H γ (unitField γ s h) ^ M) (((mH γ).comp mu).pow_const M) D.field]
  refine le_trans (lintegral_mono_ae ?_) (a γ ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hγ.1, hγ.2⟩).2.2
  filter_upwards [c1, c2 s hs] with ω h3 h4
  rw [h4.1]; exact ENNReal.rpow_le_rpow h3 hM.le

/-- Bounds `K * c` which hold above a constant hold at the constant. -/
theorem imageBound_scale {h : StripField} {A : Set ℂ} {K c : ℝ≥0∞} (hA : A ⊆ Metric.closedBall 0 1) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (H : ∀ T > K, ImageBound γ h A (T * c)) : ImageBound γ h A (K * c) := by
  refine imageBound_closed hA fun T' hT' => ?_
  have := H (T' / c) ((ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct)).2 hT')
  rwa [ENNReal.div_mul_cancel hc0 hct] at this

theorem beta_pos (hγ : 0 < γ) : 0 < S06.beta γ := div_pos (mul_pos two_pos gamma0_spec.2.2.1) hγ

/-- The perimeter read from the state. -/
def per (d : DiskState) : ℝ := ((d.2.2 : Measure ℂ) univ).toReal

theorem measurable_per : Measurable per := (measurable_mass.comp measurable_snd.snd).ennreal_toReal

theorem per_eq (hs : 0 < s) {d : DiskState} (h : CircleLength d.2.2 s) : per d = s := by
  rw [per, h.2.1, ENNReal.toReal_ofReal hs.le]

/-- The length measure of the state is the length measure of its field. -/
theorem Data.length (H : Data γ s) : ∀ᵐ d ∂diskLaw γ s, (d.2.2 : Measure ℂ) = (stripLength γ d.1).map compactify := by
  have := H.shape
  refine ae_push H.meas ?_
  filter_upwards [ae_of_ae_map H.meas.aemeasurable H.circle] with ω h
  refine (finiteVersion_pos (μ := (stripLength γ (S04.diskField γ s ω)).map compactify) ?_).2
  intro h0
  have h1 : ((diskState γ (S04.diskField γ s ω)).2.2 : Measure ℂ) univ = 0 := h0
  rw [h.2.1] at h1
  exact absurd h1 (ENNReal.ofReal_pos.2 H.s_pos).ne'

end CriticalFK.P131
