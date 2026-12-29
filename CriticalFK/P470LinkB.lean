import CriticalFK.P470Link

/-! P470, part 15: link B, the view of `y` after the separation is the exploration of the disk cut off. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S05 S07 S11 S44
open S04 (DiskAut autMap)
open P112 (Cht Marks)
open P100 (Fine2 Cuts)

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- `Par` without the correspondence of the target components. -/
structure Pre (f : ℂ → ℂ) (φ : ℝ≥0 → ℝ≥0) (d d' : MarkedD) (g g' : Geometry) (x₀ : ℝ≥0) (X X' : ℝ≥0∞) : Prop where
  marks : Marks d
  marks' : Marks d'
  fin : Fine2 g
  fin' : Fine2 g'
  cht : Cht (targetComponent d g x₀) f
  mono : ∀ s t, x₀ ≤ s → s < t → (t : ℝ≥0∞) < X → φ s < φ t
  maps : ∀ s, x₀ ≤ s → (s : ℝ≥0∞) < X → (φ s : ℝ≥0∞) < X'
  onto : ∀ s' : ℝ≥0, (s' : ℝ≥0∞) < X' → ∃ s, x₀ ≤ s ∧ (s : ℝ≥0∞) < X ∧ φ s = s'
  trace : ∀ s, x₀ ≤ s → (s : ℝ≥0∞) < X → parentTrace d g s = f (parentTrace d' g' (φ s))

namespace Pre
variable (P : Pre f φ d d' g g' x₀ X X')
include P

theorem comp0 : IsComp (complementAt d g x₀) (targetComponent d g x₀) := (P112.target_spec P.marks P.fin.gen.tame x₀).1

theorem maps_in {z : ℂ} (hz : z ∈ IGBlueprint.D) : f z ∈ targetComponent d g x₀ := P.cht.bij.mapsTo hz

theorem injD {z w : ℂ} (hz : z ∈ IGBlueprint.D) (hw : ‖w‖ ≤ 1) (h : f z = f w) : z = w := by
  rcases hw.lt_or_eq with h1 | h1
  · exact P.cht.bij.injOn hz (P100.mem_D.2 h1) h
  · exact absurd (h ▸ P.maps_in hz) (P.cht.off h1)

/-- The unexplored part of the domain. -/
theorem compl {T : ℝ≥0} (hT : x₀ ≤ T) (hT' : (T : ℝ≥0∞) < X) :
    targetComponent d g x₀ ∩ complementAt d g T = f '' complementAt d' g' (φ T) := by
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := P.cht.bij.surjOn h1
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rintro ⟨s', hs', rfl⟩
    obtain ⟨s, a, b, rfl⟩ := P.onto s' ((ENNReal.coe_le_coe.2 hs'.2).trans_lt (P.maps T hT hT'))
    refine h2.2 ⟨s, ⟨zero_le, not_lt.1 fun h => ?_⟩, P.trace s a b⟩
    exact absurd (P.mono T s hT h b) (not_lt.2 hs'.2)
  · rintro ⟨z, hz, rfl⟩
    have hU := P.maps_in hz.1
    refine ⟨hU, P100.target_sub d g P.marks P.fin.fair x₀ hU, ?_⟩
    rintro ⟨s, hs, e⟩
    rcases le_total s x₀ with h | h
    · exact (P112.comp_sub P.comp0 hU).2 ⟨s, ⟨zero_le, h⟩, e⟩
    · have b := (ENNReal.coe_le_coe.2 hs.2).trans_lt hT'
      rw [P.trace s h b] at e
      refine hz.2 ⟨φ s, ⟨zero_le, ?_⟩, (P.injD hz.1 (P100.trace_le P.fin'.fair P.marks' _) e.symm).symm⟩
      rcases hs.2.lt_or_eq with k | k
      · exact (P.mono s T h k hT').le
      · rw [k]

theorem inv_cont : ContinuousOn (inverseChart f) (targetComponent d g x₀) := P112.inv_cont ⟨P.cht.diff, P.cht.bij⟩

/-- **Components correspond.** -/
theorem region {T : ℝ≥0} (hT : x₀ ≤ T) (hT' : (T : ℝ≥0∞) < X) {z : ℂ} (hz : z ∈ IGBlueprint.D) :
    connectedComponentIn (complementAt d g T) (f z) = f '' connectedComponentIn (complementAt d' g' (φ T)) z := by
  have hc := P.compl hT hT'
  by_cases hzc : z ∈ complementAt d' g' (φ T)
  swap
  · rw [connectedComponentIn_eq_empty hzc, image_empty]
    refine connectedComponentIn_eq_empty fun h => hzc ?_
    obtain ⟨w, hw, e⟩ := hc.subset ⟨P.maps_in hz, h⟩
    rwa [P.injD hz (P100.mem_D.1 hw.1).le e.symm]
  have hq : f z ∈ targetComponent d g x₀ ∩ complementAt d g T := hc ▸ mem_image_of_mem _ hzc
  have hF : IsComponentChart (targetComponent d g x₀) f := ⟨P.cht.diff, P.cht.bij⟩
  refine Subset.antisymm ?_ ?_
  · have h1 : connectedComponentIn (complementAt d g T) (f z) ⊆ targetComponent d g x₀ :=
      P104.comp_sub P.comp0 isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hT))))
        ⟨f z, mem_connectedComponentIn hq.2, hq.1⟩
    have h2 : inverseChart f '' connectedComponentIn (complementAt d g T) (f z) ⊆ connectedComponentIn (complementAt d' g' (φ T)) z := by
      refine (isPreconnected_connectedComponentIn.image _ (P.inv_cont.mono h1)).subset_connectedComponentIn ?_ ?_
      · refine ⟨f z, mem_connectedComponentIn hq.2, ?_⟩
        obtain ⟨a, b⟩ := P112.inv_spec hF hq.1
        exact P.cht.bij.injOn a hz b
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨a, b⟩ := P112.inv_spec hF (h1 hw)
        obtain ⟨v, hv, e⟩ := hc.subset ⟨h1 hw, connectedComponentIn_subset _ _ hw⟩
        rwa [P.cht.bij.injOn a hv.1 (b.trans e.symm)]
    intro w hw
    exact ⟨_, h2 (mem_image_of_mem _ hw), (P112.inv_spec hF (h1 hw)).2⟩
  · have hD : connectedComponentIn (complementAt d' g' (φ T)) z ⊆ Metric.closedBall 0 1 := fun w hw =>
      Metric.ball_subset_closedBall (connectedComponentIn_subset _ _ hw).1
    refine (isPreconnected_connectedComponentIn.image _ (P.cht.cont.mono hD)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hzc)) ?_
    exact (image_mono (connectedComponentIn_subset _ _)).trans (hc ▸ inter_subset_right)

/-- **Target components correspond** as soon as the targets do. -/
theorem dom (hy : f d'.2 = d.2) {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) :
    targetComponent d g s = f '' targetComponent d' g' (φ s) := by
  obtain ⟨z, hz, e⟩ := (P112.target_spec P.marks' P.fin'.fair.1 (φ s)).1
  have hr := P.region hs hs' hz.1
  rw [← e] at hr
  have hc := P.compl hs hs'
  refine target_of P.marks P.fin.fair.1 ⟨f z, (hc.symm.subset (mem_image_of_mem f hz)).2, hr.symm⟩ ?_
  have h1 := target_close P.marks' P.fin'.fair.1 (φ s)
  have h2 : closure (targetComponent d' g' (φ s)) ⊆ Metric.closedBall 0 1 :=
    closure_minimal ((P100.target_sub d' g' P.marks' P.fin'.fair _).trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have h3 := (P.cht.cont.mono h2).image_closure (mem_image_of_mem f h1)
  rwa [hy] at h3

end Pre

variable {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n : ℕ} {ch : PinchDisk S05.D} {t : ℝ≥0}

/-- **Link B**: after the separation the view of `y` is the exploration of the disk cut off. -/
theorem Fork.linkB (F : Fork D x y y' J n ch t) (V : Views D x y y' J) (hf : Fine2 (Fork.geom D x y y' J ch)) :
    ∃ a : ℝ≥0, 0 < a ∧ Par ch.chart (fun s => a * (s - t)) ((D, x), y) (Fork.disk D x y y' J ch) (geo 0 x y J) (Fork.geom D x y y' J ch) t ⊤ ⊤ := by
  obtain ⟨hG, hq, a, ha, h1, h2⟩ := F.cont
  obtain ⟨q, c, hb, hch, hC, hD, -⟩ := F.region V
  have hd' : Marks (Fork.disk D x y y' J ch) := hG
  have tr : ∀ s, t ≤ s → parentTrace ((D, x), y) (geo 0 x y J) s =
      ch.chart (parentTrace (Fork.disk D x y y' J ch) (Fork.geom D x y y' J ch) (a * (s - t))) := fun s hs => by
    have := h1 (s - t)
    rw [add_tsub_cancel_of_le hs] at this
    rw [same_trace, this]; exact congrArg _ (congrFun (same_trace _ _ _ _).symm _)
  have P : Pre ch.chart (fun s => a * (s - t)) ((D, x), y) (Fork.disk D x y y' J ch) (geo 0 x y J) (Fork.geom D x y y' J ch) t ⊤ ⊤ := by
    refine ⟨V.marks, hd', V.fin, hf, F.target V, fun s r hs h _ => ?_, fun s _ _ => ENNReal.coe_lt_top, fun s' _ => ?_, fun s hs _ => tr s hs⟩
    · exact mul_lt_mul_of_pos_left ((tsub_lt_tsub_iff_right hs).2 h) ha
    · refine ⟨t + s' / a, le_add_of_nonneg_right zero_le, ENNReal.coe_lt_top, ?_⟩
      simp only [add_tsub_cancel_left]
      exact mul_div_cancel₀ _ ha.ne'
  refine ⟨a, ha, ⟨P.marks, P.marks', P.fin, P.fin', P.cht, ENNReal.coe_lt_top, by simp, P.mono, P.maps, P.onto, P.trace, fun s hs hs' => P.dom hq hs hs',
    fun s hs _ => ?_, ?_⟩⟩
  · have := h2 (s - t)
    rwa [add_tsub_cancel_of_le hs] at this
  · have hconf : Conf ch.chart dWin dWin := by
      rw [hch]
      exact P104.comp_conf ⟨hch ▸ hC.diff, hch ▸ hC.bij⟩ c.sub
    show unitField 2 ch.disk.1 = _
    rw [hD]; exact P104.unit_pulled 2 D hconf

/-- No loop is being traced at the separation. -/
theorem Fork.free (F : Fork D x y y' J n ch t) {h' : HField} (H' : IsTour h' (geo 0 x y' J)) :
    ¬ InTour (geo 0 x y' J) ch.time ∧ ¬ InTour (geo 0 x y J) t := by
  have h1 : ¬ InTour (geo 0 x y' J) ch.time := (H'.zeroGap_iff _).1 F.gap
  obtain ⟨φ, -, ht, -, -, h3⟩ := F.clockA
  exact ⟨h1, fun h => h1 ((h3 _ le_rfl).2.2 (ht ▸ h))⟩

end CriticalFK.P470
