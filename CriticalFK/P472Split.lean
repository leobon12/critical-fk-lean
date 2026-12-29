import CriticalFK.P472Test
import CriticalFK.P281Presc

/-! P472, part 5b: **the two side lengths of a marked disk**: Borel, unchanged by a conformal change of the chart, and equal to the prescribed
split for almost every disk of the kernel `J 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open S04

/-- The length of the arc from the source to the target. -/
def arcM (p : FiniteMeasure ℂ × ℂ × ℂ) : ℝ≥0∞ := arcMeasure (p.1 : Measure ℂ) p.2.1 p.2.2 univ

theorem arcM_meas : Measurable arcM := by
  have he : arcM = fun p => (p.1 : Measure ℂ) univ * P91.lenKer p.1 (initialArc p.2.1 (turn p.2.1 p.2.2)) := by
    funext p
    rw [arcM, arcMeasure, Measure.restrict_apply_univ, P91.len_smul]
  rw [he]
  refine (P91.measurable_mass.comp measurable_fst).mul ?_
  have hS : MeasurableSet {q : (FiniteMeasure ℂ × ℂ × ℂ) × ℂ | q.2 ∈ initialArc q.1.2.1 (turn q.1.2.1 q.1.2.2)} :=
    (P91.measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_lt (P91.measurable_turn.comp (measurable_fst.snd.fst.prodMk measurable_snd))
        (P91.measurable_turn.comp (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd)))
  exact Kernel.measurable_kernel_prodMk_left (κ := P91.lenKer.comap (Prod.fst : FiniteMeasure ℂ × ℂ × ℂ → FiniteMeasure ℂ) measurable_fst) hS

/-- The two side lengths of a marked disk. -/
def sp (d : S05.MarkedD) : S05.Split :=
  ((arcM (d.1.1.2.2, d.1.2, d.2)).toReal, ((d.1.1.2.2 : Measure ℂ) univ).toReal - (arcM (d.1.1.2.2, d.1.2, d.2)).toReal)

theorem sp_meas : Measurable sp := by
  have h1 : Measurable fun d : S05.MarkedD => ((d.1.1.2.2, d.1.2, d.2) : FiniteMeasure ℂ × ℂ × ℂ) :=
    measurable_fst.fst.snd.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have h2 := (arcM_meas.comp h1).ennreal_toReal
  exact h2.prodMk ((P91.measurable_mass.comp measurable_fst.fst.snd.snd).ennreal_toReal.sub h2)

/-- The state of an exploration has the split of the readout. -/
theorem sp_state (γ : ℝ) (d : S05.MarkedD) (g : S05.Geometry) (s : ℝ≥0) :
    sp ((S05.stateAt γ d g s).disk, (S05.stateAt γ d g s).target) = S05.splitAt γ d g s := rfl

/-- A disk with marks on the circle. -/
def MOk (d : S05.MarkedD) : Prop := DOk d.1.1 ∧ ‖d.1.2‖ = 1 ∧ ‖d.2‖ = 1 ∧ d.1.2 ≠ d.2

theorem MOk_meas : MeasurableSet {d | MOk d} :=
  (measurable_fst.fst measurable_dok).inter ((measurableSet_eq_fun measurable_fst.snd.norm measurable_const).inter
    ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl))

theorem mok_inv {d d' : S05.MarkedD} {f : ℂ → ℂ} (hd : S05.DiskDataSupported d.1.1) (hd' : S05.DiskDataSupported d'.1.1)
    (hf : ConfOnto f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1))
    (hs : S05.markedSurface 2 d' = (S05.markedSurface 2 d).pull 2 dWin f)
    (hb : (d.1.1.2.2 : Measure ℂ) = (d'.1.1.2.2 : Measure ℂ).map f) : (MOk d ↔ MOk d') ∧ (MOk d → sp d = sp d') := by
  obtain ⟨θ, hθ⟩ := P104.exists_aut hf hc
  obtain ⟨s1, s2, s3⟩ := P104.surf_field hs
  have hD := dok_iff hd hd' hf hc s1 hb
  have mk : ∀ {x x' : ℂ}, bdryMark dWin x' = (bdryMark dWin x).comap f ⊓ 𝓟 (points dWin) → (‖x‖ ≤ 1 ∨ ‖x'‖ ≤ 1) → ‖x'‖ ≤ 1 ∧ x = autMap θ x' :=
    fun h k => by
      obtain ⟨a, b⟩ := P104.mark_map hf hc h k
      exact ⟨a, by rw [b]; exact hθ (mem_closedBall_zero_iff.2 a)⟩
  have hb1 : (d.1.1.2.2 : Measure ℂ) = (d'.1.1.2.2 : Measure ℂ).map (autMap θ) := by
    have hae : ∀ᵐ z ∂(d'.1.1.2.2 : Measure ℂ), z ∈ boundaryCircle := by rw [ae_iff]; exact hd'.2
    rw [hb]
    exact Measure.map_congr (hae.mono fun z hz => hθ (mem_closedBall_zero_iff.2 (le_of_eq (show ‖z‖ = 1 from hz))))
  have up : ∀ {x x' : ℂ}, ‖x'‖ ≤ 1 → x = autMap θ x' → (‖x‖ = 1 ↔ ‖x'‖ = 1) := fun {x x'} h e => by
    refine ⟨fun h1 => le_antisymm h (not_lt.1 fun h4 => ?_), fun h1 => by rw [e]; exact P88.autMap_circle θ h1⟩
    have := P88.autMap_lt θ h4; rw [← e, h1] at this; exact lt_irrefl _ this
  have inj : ∀ {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → autMap θ x = autMap θ y → x = y := fun {x y} hx hy e => by
    rw [← P88.autI_autMap θ hx, e, P88.autI_autMap θ hy]
  refine ⟨⟨fun ⟨h0, h1, h2, h3⟩ => ?_, fun ⟨h0, h1, h2, h3⟩ => ?_⟩, fun ⟨h0, h1, h2, h3⟩ => ?_⟩
  · obtain ⟨a1, b1⟩ := mk s3 (Or.inl h1.le)
    obtain ⟨a2, b2⟩ := mk s2 (Or.inl h2.le)
    exact ⟨hD.1 h0, (up a1 b1).1 h1, (up a2 b2).1 h2, fun e => h3 (by rw [b1, b2, e])⟩
  · obtain ⟨a1, b1⟩ := mk s3 (Or.inr h1.le)
    obtain ⟨a2, b2⟩ := mk s2 (Or.inr h2.le)
    exact ⟨hD.2 h0, (up a1 b1).2 h1, (up a2 b2).2 h2, fun e => h3 (inj a1 a2 (by rw [← b1, ← b2, e]))⟩
  · obtain ⟨a1, b1⟩ := mk s3 (Or.inl h1.le)
    obtain ⟨a2, b2⟩ := mk s2 (Or.inl h2.le)
    have e : arcM (d.1.1.2.2, d.1.2, d.2) = arcM (d'.1.1.2.2, d'.1.2, d'.2) := by
      show arcMeasure (d.1.1.2.2 : Measure ℂ) d.1.2 d.2 univ = arcMeasure (d'.1.1.2.2 : Measure ℂ) d'.1.2 d'.2 univ
      unfold arcMeasure
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hb1, b1, b2]
      exact P104.arc_mass θ hd'.2 ((up a1 b1).1 h1) ((up a2 b2).1 h2) fun k => h3 (by rw [b1, b2, k])
    have e2 : (d.1.1.2.2 : Measure ℂ) univ = (d'.1.1.2.2 : Measure ℂ) univ := by
      rw [hb1, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]
    unfold sp; rw [e, e2]

/-- **The split of almost every disk of the kernel.** -/
theorem J_split {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, MOk d ∧ sp d = z := by
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have ht : z.1 / S05.total z ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have mP : MeasurableSet {d | MOk d ∧ sp d = z} := MOk_meas.inter (sp_meas (measurableSet_singleton z))
  show ∀ᵐ d ∂prescribedTargetLaw 2 (S05.total z) (z.1 / S05.total z), MOk d ∧ sp d = z
  unfold prescribedTargetLaw
  refine (ae_map_iff (P91.measurable_mark _).aemeasurable mP).2 ?_
  rw [P91.sampled_eq]
  refine P91.ae_graph (P91.lenOf id measurable_id) ((P91.measurable_mark _) mP) ?_
  filter_upwards [disk_full hs, P149.critical_boundary_good hs] with D hD hC
  rw [P91.lenOf_apply]
  filter_upwards [P281.label_marks hs ht hC, P91.lengthProbability_circle hC] with x hx hx1
  refine ⟨⟨hD.ok, hx.1, hx.2, hx.5⟩, ?_⟩
  have h1 := P91.turn_label hs hC hx1 ⟨ht.1.le, ht.2⟩
  have h2 : (arcM (D.2.2, x, boundaryLabel D.2.2 x (z.1 / S05.total z))).toReal = z.1 := by
    show (arcMeasure (D.2.2 : Measure ℂ) x (boundaryLabel D.2.2 x (z.1 / S05.total z)) univ).toReal = _
    unfold arcMeasure
    rw [Measure.restrict_apply_univ]
    unfold P91.cdf at h1
    exact (div_left_inj' hs.ne').1 h1
  have h3 : ((D.2.2 : Measure ℂ) univ).toReal = S05.total z := by rw [hC.2.1, ENNReal.toReal_ofReal hs.le]
  show ((arcM (D.2.2, x, boundaryLabel D.2.2 x (z.1 / S05.total z))).toReal, ((D.2.2 : Measure ℂ) univ).toReal -
    (arcM (D.2.2, x, boundaryLabel D.2.2 x (z.1 / S05.total z))).toReal) = z
  rw [h2, h3]
  exact Prod.ext rfl (by show z.1 + z.2 - z.1 = z.2; ring)

end CriticalFK.P472
