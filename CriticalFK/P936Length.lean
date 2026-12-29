import CriticalFK.P626MeasureHole
import CriticalFK.P613CollarFields

/-! P936: the length on a loop is the same in every chart (`Charted`), and the matched labels of a cut say that the lengths from the two sides are
one measure on the loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P936
open S49 ST3 S04

theorem push_aem {r : ℝ} (h : Fld (ringWin r)) {f : ℂ → ℂ} (hf : ContinuousOn f boundaryCircle) :
    AEMeasurable f (circleLen 2 h) := P613.circle_aemeasurable (P625.length_supported h) hf

/-- **One length on the loop.** `a` is a chart of `V` in which lengths are covariant, `f` a map of a collar into `V` with the same edge. No root. -/
theorem physical {W : Window} {h : Fld W} {V K : Set ℂ} {p : ℂ} {a f : ℂ → ℂ} {s : ℝ}
    (ha : RingChart 0 V K p a) (hV : V ⊆ points W)
    (hinv : ContinuousOn (Function.invFunOn a (ring 0 ∪ boundaryCircle)) (a '' (ring 0 ∪ boundaryCircle)))
    (hC : Charted (chg 2 pWin a h)) (s0 : 0 ≤ s) (s1 : s < 1)
    (fd : DifferentiableOn ℂ f (ring s)) (fc : ContinuousOn f (ring s ∪ boundaryCircle))
    (fi : InjOn f (ring s ∪ boundaryCircle)) (fm : MapsTo f (ring s) V) (fe : f '' boundaryCircle = K) :
    (circleLen 2 (chg 2 (ringWin s) f h)).map f = (circleLen 2 (chg 2 pWin a h)).map a := by
  set g := Function.invFunOn a (ring 0 ∪ boundaryCircle) with hg
  let χ : ℂ → ℂ := g ∘ f
  have h1 (z : ℂ) (hz : z ∈ ring s) : χ z ∈ ring 0 ∧ a (χ z) = f z := by
    obtain ⟨w, hw, he⟩ := ha.image.symm ▸ fm hz
    have : χ z = w := by
      show g (f z) = w
      rw [← he]; exact ha.inj.leftInvOn_invFunOn (Or.inl hw)
    rw [this]; exact ⟨hw, he⟩
  have h2 (z : ℂ) (hz : z ∈ boundaryCircle) : χ z ∈ boundaryCircle ∧ a (χ z) = f z := by
    obtain ⟨w, hw, he⟩ : f z ∈ a '' boundaryCircle := by rw [ha.edge, ← fe]; exact mem_image_of_mem f hz
    have : χ z = w := by
      show g (f z) = w
      rw [← he]; exact ha.inj.leftInvOn_invFunOn (Or.inr hw)
    rw [this]; exact ⟨hw, he⟩
  have h3 (z : ℂ) (hz : z ∈ ring s ∪ boundaryCircle) : a (χ z) = f z := hz.elim (fun h => (h1 z h).2) (fun h => (h2 z h).2)
  have fm' : MapsTo f (ring s ∪ boundaryCircle) (a '' (ring 0 ∪ boundaryCircle)) := by
    rintro z (hz | hz)
    · exact ⟨χ z, Or.inl (h1 z hz).1, (h1 z hz).2⟩
    · exact ⟨χ z, Or.inr (h2 z hz).1, (h2 z hz).2⟩
  have χd : DifferentiableOn ℂ χ (ring s) :=
    (P613.inverse_hol (P615.isOpen_ring 0) subset_union_left ha.hol ha.inj).comp fd
      (fun z hz => ⟨χ z, (h1 z hz).1, (h1 z hz).2⟩)
  have χc : ContinuousOn χ (ring s ∪ boundaryCircle) := hinv.comp fc fm'
  have χi : InjOn χ (ring s ∪ boundaryCircle) := fun z hz w hw he => fi hz hw (by rw [← h3 z hz, ← h3 w hw, he])
  have χe : χ '' boundaryCircle = boundaryCircle := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (h2 z hz).1) fun w hw => ?_
    obtain ⟨z, hz, he⟩ : a w ∈ f '' boundaryCircle := by rw [fe, ← ha.edge]; exact mem_image_of_mem a hw
    refine ⟨z, hz, ha.inj (Or.inr (h2 z hz).1) (Or.inr hw) ?_⟩
    rw [(h2 z hz).2, he]
  have hcov := hC s χ s0 s1 χd χc χi (image_subset_iff.2 fun z hz => (h1 z hz).1) χe
  have hχ : Conf χ (ringWin s) pWin := by
    constructor <;> rw [P615.points_ringWin]
    · exact χd
    · exact χi.mono subset_union_left
    · rw [P615.points_ringWin]; exact fun z hz => (h1 z hz).1
  have hfield : chg 2 (ringWin s) χ (chg 2 pWin a h) = chg 2 (ringWin s) f h := by
    rw [chg_comp 2 (P613.ringChart_conf ha hV) hχ]
    apply S03S2.chg_congr'
    rw [P615.points_ringWin]
    exact fun z hz => (h1 z hz).2
  rw [hfield] at hcov
  have ma := push_aem (chg 2 pWin a h) (ha.cont.mono subset_union_right)
  rw [← hcov] at ma ⊢
  rw [AEMeasurable.map_map_of_aemeasurable ma (push_aem _ (χc.mono subset_union_right))]
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P625.length_supported (chg 2 (ringWin s) f h))] with z hz
  exact (h2 z (not_not.1 hz)).2.symm

/-- Diffuse length of finite total mass passes to another chart with the same measure on the loop. -/
theorem circleLength_other {μ ν : Measure ℂ} {s : ℝ} {a b : ℂ → ℂ} (H : CircleLength μ s) (hν : ν boundaryCircleᶜ = 0)
    (ha : ContinuousOn a boundaryCircle) (hb : ContinuousOn b boundaryCircle)
    (hia : InjOn a boundaryCircle) (hib : InjOn b boundaryCircle)
    (he : a '' boundaryCircle = b '' boundaryCircle) (hm : μ.map b = ν.map a) : CircleLength ν s := by
  obtain ⟨hc, hb', -⟩ := P626.boundary_transition ha hb hia hib he
  rw [← P626.boundary_measure_transition H.1 hν ha hb hia hm]
  exact P626.circleLength_map H hc hb'

theorem unit_reflect : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t => 1 - t) = volume.restrict (Ioo (0 : ℝ) 1) := by
  have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
  have h2 : (fun t : ℝ => 1 - t) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h2] at h1
  exact h1.map_eq

theorem circle_as_labels {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {f : ℂ → ℂ} (hf : ContinuousOn f boundaryCircle) :
    ν.map f = ENNReal.ofReal s • (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t => f (boundaryLabel ν 1 t)) := by
  have h1 : (1 : ℂ) ∈ boundaryCircle := norm_one
  have h2 : ν = ENNReal.ofReal s • lengthProbability ν := by
    rw [lengthProbability, H.2.1, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_smul]
  have hl := P91.map_label hs H h1
  have hm : AEMeasurable f ((volume.restrict (Ioo (0 : ℝ) 1)).map (boundaryLabel ν 1)) := by
    rw [hl]
    exact (P613.circle_aemeasurable H.1 hf).smul_measure _
  conv_lhs => rw [h2, Measure.map_smul _ (hl ▸ hm), ← hl,
    AEMeasurable.map_map_of_aemeasurable hm (P91.label_cont hs H h1).measurable.aemeasurable]
  rfl

/-- Opposite labels: one measure on the loop. -/
theorem measures_of_labels {μ ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength μ s) (H' : CircleLength ν s) {a b : ℂ → ℂ}
    (ha : ContinuousOn a boundaryCircle) (hb : ContinuousOn b boundaryCircle)
    (hm : ∀ t : ℝ, b (boundaryLabel μ 1 t) = a (boundaryLabel ν 1 (-t))) : μ.map b = ν.map a := by
  rw [circle_as_labels hs H hb, circle_as_labels hs H' ha]
  congr 1
  have hc : Continuous fun t => a (boundaryLabel ν 1 t) :=
    ha.comp_continuous (P91.label_cont hs H' norm_one) (P91.label_mem ν norm_one)
  conv_rhs => rw [← unit_reflect, Measure.map_map hc.measurable (by fun_prop)]
  congr 1
  funext t
  rw [hm t, Function.comp_apply, ← P91.label_fract ν 1 (-t), ← P91.label_fract ν 1 (1 - t)]
  congr 2
  rw [sub_eq_neg_add]
  exact (Int.fract_add_one (-t)).symm

end CriticalFK.P936
