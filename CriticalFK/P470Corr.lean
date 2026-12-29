import CriticalFK.P470Law
import CriticalFK.P100Match

/-! P470, part 6: two critical disks whose fields differ by an automorphism of the disk: the measures are carried, and invariant tests
agree (`P100Child` at `γ = 2`, without a set of good fields: `Fine` is invariant). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05
open S04 (DiskAut autMap diskState)
open MoT.Anc6 (ofStrip)
open P112 (Cht)
open P88 (moved)

variable {f f' : S04.StripField} {θ : DiskAut}

/-- The boundary field of a disk is fine. -/
def FineD (D : S04.DiskState) : Prop := Fine (ofStrip 2 D.1)

theorem fine_corr (hf : Fine (ofStrip 2 f)) (hu : unitField 2 (diskState 2 f') = chg 2 dWin (autMap θ) (unitField 2 (diskState 2 f))) :
    Fine (ofStrip 2 f') ∧ DiskDataSupported (diskState 2 f) ∧ DiskDataSupported (diskState 2 f') ∧
      ((diskState 2 f).2.1 : Measure ℂ) = ((diskState 2 f').2.1 : Measure ℂ).map (autMap θ) ∧
      ((diskState 2 f).2.2 : Measure ℂ) = ((diskState 2 f').2.2 : Measure ℂ).map (autMap θ) := by
  have e : ofStrip 2 f' = moved 2 θ (ofStrip 2 f) := P100.moved_unit 2 θ hu
  have hf' : Fine (ofStrip 2 f') := by rw [e]; exact hf.moved _
  refine ⟨hf', supported hf, supported hf', ?_, ?_⟩
  · rw [state_area hf, state_area hf', e, AM_cov hf]
  · rw [state_len hf, state_len hf', e]
    exact (hf.rim.cov θ).symm

theorem fine_len (hf : Fine (ofStrip 2 f)) (hu : unitField 2 (diskState 2 f') = chg 2 dWin (autMap θ) (unitField 2 (diskState 2 f))) :
    ((diskState 2 f).2.2 : Measure ℂ) univ = ((diskState 2 f').2.2 : Measure ℂ) univ := by
  rw [(fine_corr hf hu).2.2.2.2, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]

theorem fine_root (hf : Fine (ofStrip 2 f)) (hu : unitField 2 (diskState 2 f') = chg 2 dWin (autMap θ) (unitField 2 (diskState 2 f)))
    {p p' : ℂ} (hp' : ‖p'‖ ≤ 1) (hp : autMap θ p' = p) {V : Type} {G : S05.D → V} (hG : RootInvariant 2 G) :
    G (diskState 2 f, p) = G (diskState 2 f', p') := by
  obtain ⟨-, a, b, c1, c2⟩ := fine_corr hf hu
  refine hG _ _ (autMap θ) a b (P107.aut_onto θ) (P107.cont_aut θ) ?_ c1 c2
  unfold rootSurface Srf.pull
  have e2 : bdryMark dWin p' = (bdryMark dWin p).comap (autMap θ) ⊓ 𝓟 (points dWin) := by
    rw [← hp]; exact P107.mark_aut θ hp'
  simp only
  rw [hu, e2]

theorem fine_mark (hf : Fine (ofStrip 2 f)) (hu : unitField 2 (diskState 2 f') = chg 2 dWin (autMap θ) (unitField 2 (diskState 2 f)))
    {p p' q q' : ℂ} (hp' : ‖p'‖ ≤ 1) (hp : autMap θ p' = p) (hq' : ‖q'‖ ≤ 1) (hq : autMap θ q' = q) {V : Type} {G : MarkedD → V}
    (hG : MarkInvariant 2 G) : G ((diskState 2 f, p), q) = G ((diskState 2 f', p'), q') := by
  obtain ⟨-, a, b, c1, c2⟩ := fine_corr hf hu
  refine hG _ _ (autMap θ) a b (P107.aut_onto θ) (P107.cont_aut θ) ?_ c1 c2
  unfold markedSurface Srf.pull
  have e2 : (![bdryMark dWin p', bdryMark dWin q'] : Fin 2 → Filter ℂ) =
      fun i => (![bdryMark dWin p, bdryMark dWin q] i).comap (autMap θ) ⊓ 𝓟 (points dWin) := by
    funext i; fin_cases i
    · show bdryMark dWin p' = _; rw [← hp]; exact P107.mark_aut θ hp'
    · show bdryMark dWin q' = _; rw [← hq]; exact P107.mark_aut θ hq'
  simp only
  rw [hu, e2]

/-- The two arcs of a boundary of a critical disk. -/
theorem fine_split (hf : Fine (ofStrip 2 f)) (hu : unitField 2 (diskState 2 f') = chg 2 dWin (autMap θ) (unitField 2 (diskState 2 f)))
    {p p' q q' : ℂ} (hp' : ‖p'‖ = 1) (hp : autMap θ p' = p) (hq' : ‖q'‖ = 1) (hq : autMap θ q' = q) (hne : p' ≠ q') :
    S04.arcMeasure ((diskState 2 f).2.2 : Measure ℂ) p q univ = S04.arcMeasure ((diskState 2 f').2.2 : Measure ℂ) p' q' univ := by
  obtain ⟨-, a, b, c1, c2⟩ := fine_corr hf hu
  rw [c2, ← hp, ← hq]
  unfold S04.arcMeasure
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  exact P104.arc_mass θ b.2 hp' hq' hne

/-! ### Charts of regions which correspond under a chart -/

variable {W U U' : Set ℂ} {F F' h : ℂ → ℂ}

theorem chart_comp (hh : Cht W h) (hF : Cht U F) (hF' : Cht U' F') (hU' : U' ⊆ IGBlueprint.D) (e : h '' U' = U) :
    ∃ θ : DiskAut, ∀ z : ℂ, ‖z‖ ≤ 1 → F (autMap θ z) = h (F' z) := by
  have hC : IsComponentChart U F := ⟨hF.diff, hF.bij⟩
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (F' z) ∈ U := fun z hz => e ▸ mem_image_of_mem _ (hF'.bij.mapsTo hz)
  have hd : DifferentiableOn ℂ (fun z => inverseChart F (h (F' z))) (Metric.ball 0 1) :=
    (P104.inverse_diff hC).comp (hh.diff.comp hF'.diff fun z hz => hU' (hF'.bij.mapsTo hz)) hin
  have hb : BijOn (fun z => inverseChart F (h (F' z))) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => (P112.inv_spec hC (hin z hz)).1, fun z hz w hw he => ?_, fun y hy => ?_⟩
    · have h1 := congrArg F he
      simp only at h1
      rw [(P112.inv_spec hC (hin z hz)).2, (P112.inv_spec hC (hin w hw)).2] at h1
      exact hF'.bij.injOn hz hw (hh.bij.injOn (hU' (hF'.bij.mapsTo hz)) (hU' (hF'.bij.mapsTo hw)) h1)
    · have h1 := hF.bij.mapsTo hy
      rw [← e] at h1
      obtain ⟨u, hu, eu⟩ := h1
      obtain ⟨z, hz, rfl⟩ := hF'.bij.surjOn hu
      refine ⟨z, hz, hF.bij.injOn (P112.inv_spec hC (hin z hz)).1 hy ?_⟩
      rw [(P112.inv_spec hC (hin z hz)).2, eu]
  obtain ⟨θ, hθ⟩ := P100.exists_aut_ball hd hb
  have h1 : EqOn (fun z => F (autMap θ z)) (fun z => h (F' z)) (Metric.ball 0 1) := fun z hz => by
    show F (autMap θ z) = _
    rw [← hθ hz]; exact (P112.inv_spec hC (hin z hz)).2
  have c1 : ContinuousOn (fun z => F (autMap θ z)) (Metric.closedBall 0 1) :=
    hF.cont.comp (P100.aut_cont θ) fun z hz => mem_closedBall_zero_iff.2 (P100.aut_le θ (mem_closedBall_zero_iff.1 hz))
  have c2 : ContinuousOn (fun z => h (F' z)) (Metric.closedBall 0 1) :=
    hh.cont.comp hF'.cont fun z hz => mem_closedBall_zero_iff.2 (P100.Cht.closed hF' hU' (mem_closedBall_zero_iff.1 hz))
  have h2 := h1.of_subset_closure c1 c2 Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  exact ⟨θ, fun z hz => h2 (mem_closedBall_zero_iff.2 hz)⟩

/-- The fields of two disks on corresponding regions. -/
theorem field_comp {D D' : S04.DiskState} (hh : Cht W h) (hW : W ⊆ IGBlueprint.D) (hF : Cht U F) (hU : U ⊆ IGBlueprint.D) (hF' : Cht U' F')
    (hU' : U' ⊆ IGBlueprint.D) (hf : unitField 2 D' = chg 2 dWin h (unitField 2 D)) (hθ : ∀ z : ℂ, ‖z‖ ≤ 1 → F (autMap θ z) = h (F' z)) :
    unitField 2 (pulledDisk 2 D' F') = chg 2 dWin (autMap θ) (unitField 2 (pulledDisk 2 D F)) := by
  rw [P104.unit_pulled 2 D' (P100.Cht.conf hF' hU'), P104.unit_pulled 2 D (P100.Cht.conf hF hU), hf,
    chg_comp 2 (P100.Cht.conf hh hW) (P100.Cht.conf hF' hU'), chg_comp 2 (P100.Cht.conf hF hU) (P88.conf_aut θ)]
  exact S03S2.chg_congr' 2 (fun z hz => (hθ z (P88.mem_disk.1 hz).le).symm) _

/-! ### The incoming access -/

/-- The incoming prime end is the only access to the pinch point near which late values of the path are seen. -/
theorem prime_acc {d : MarkedD} {g : Geometry} (hd : P112.Marks d) (hg : P100.Fair g) {n : ℕ} {x : PinchDisk S05.D}
    (hx : rawCut 2 d g n = some x) : ‖incomingPrime d g x‖ = 1 ∧ x.chart (incomingPrime d g x) = parentTrace d g x.time ∧
      P112.Acc x.chart (parentTrace d g) x.time (incomingPrime d g x) := by
  obtain ⟨h1, h2, h3, h4⟩ := P112.pinch_run hd hg.1 hg.2 hx
  have hr : x.root = parentTrace d g x.time := by obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  obtain ⟨k1, -, k3⟩ := P100.raw_iff.1 hx
  have hF : Cht (bornRegion d g (rationalPoint n)) x.chart := by rw [k3]; exact k1.chart hd hg
  refine ⟨h3, h4.trans hr, fun m hm O hO hp => ?_⟩
  have h5 := (h2.eventually (hO.mem_nhds hp)).and ((eventually_mem_nhdsWithin (a := x.time) (s := incomingTimes d g x)).and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hm)))
  obtain ⟨s, h6, h7, h8⟩ := h5.exists
  obtain ⟨p, hp', -⟩ := h7.2.2
  obtain ⟨a, b⟩ := P112.prime_spec hF ⟨p, hp'⟩
  exact ⟨s, ⟨h8, h7.1⟩, _, h6, a, b⟩

end CriticalFK.P470
