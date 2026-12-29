import CriticalFK.P1862Marks
import CriticalFK.P212CaptureAe
import CriticalFK.P212Mesh

/-! P1862: a fresh disk has the whole context of P212 (`P212.Ctx`) and the mesh of the pieces (`S10.UncapturedMesh`). The proof is the one of
`P212.P6_7_capture_of`, where the context is built but not exported. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1862
open P211 P212
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

/-- **The context of a fresh disk.** -/
theorem fresh_ctx (hL : CriticalFK.S04.L4_4_limit) (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.U6_2a) (h3 : CriticalFK.S10.L6_5)
    (h4 : CriticalFK.S10.P5_7_line) (h5 : CriticalFK.S44.CritMap_exists) (h6 : CriticalFK.S07.P5_7a) :
    OnFresh fun m c h => P212.Ctx m.1 c m.2.1 m.2.2 h ∧ S10.UncapturedMesh m.1 c m.2.1 m.2.2 h := by
  intro P hF' c
  have hP := ordinary hL hF'
  have hR := readable hL hF'
  have := hP.1
  have := prob_gff (c * heightGap)
  have hsnd : ∀ {p : Fld dWin → Prop}, (∀ᵐ k ∂gffLaw dWin (fun _ => c * heightGap), p k) →
      ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)), p w.2 := fun hp =>
    Measure.quasiMeasurePreserving_snd.ae hp
  -- the marks of one line
  have hL : ∀ j, Measurable fun m : MarkSample => (m.2.1, m.2.2 j) := fun j =>
    measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  have hC : MeasurableSet S04.boundaryCircle := by
    have : IsClosed S04.boundaryCircle := isClosed_eq continuous_norm continuous_const
    exact this.measurableSet
  have hmk : ∀ j, ∀ᵐ e ∂P.map (fun m : MarkSample => (m.2.1, m.2.2 j)),
      e.1 ∈ S04.boundaryCircle ∧ e.2 ∈ S04.boundaryCircle ∧ e.1 ≠ e.2 := fun j =>
    (ae_map_iff (hL j).aemeasurable ((measurable_fst hC).inter ((measurable_snd hC).inter
      (measurableSet_eq_fun measurable_fst measurable_snd).compl))).2 (hP.2.mono fun m hm => ordinary_marks hm j)
  have htour := ae_all_iff.2 fun j => ae_image (P := P) (hL j) (h4.1 c _ (prob_map (hL j)) (hmk j))
  have hgeo := ae_all_iff.2 fun j => ae_image (P := P) (hL j) (ae_geo h5 h6 c (prob_map (hL j)) (hmk j))
  -- the junk curve is no line
  have hjunk : ∀ᵐ k ∂gffLaw dWin (fun _ => c * heightGap), ∀ z ∈ D, pt z ∈ junk.trace →
      ∃ z' ∈ D, pt z' ∈ junk.trace ∧ z' ∉ (halfLayer dWin c k).trace := by
    by_cases hz : ∃ z ∈ D, pt z ∈ junk.trace
    · obtain ⟨z, hz, hz'⟩ := hz
      exact (point_off h1 c hz).mono fun k hk _ _ _ => ⟨z, hz, hz', hk⟩
    · exact .of_forall fun k z hz1 hz2 => absurd ⟨z, hz1, hz2⟩ hz
  filter_upwards [fan_marks h3 hP c, raw_marks hP c, hsnd (ae_gen h1 h2 h3 round_isJordanWindow c),
    Measure.quasiMeasurePreserving_fst.ae hP.2, htour, hgeo, hsnd (full_disjoint h1 round_isJordanWindow c),
    hsnd (rimAvoidance_of h1 h2 h3 dWin round_isJordanWindow c), hsnd (E6_1_of h1 h2 h3 dWin round_isJordanWindow c),
    compact_stabilization h1 h2 h3 (levelLineTrunk_of h4) hP c, h4.2 P hP hR c, hsnd hjunk, P6_7_stabilization_of h1 h2 h3 h4 P hP c]
    with w hF hr hG hm hT hg hdis hrim hret hst hline hju hmesh
  obtain ⟨⟨d, x, y⟩, h⟩ := w
  dsimp only at hF hr hG hm hT hg hdis hrim hret hst hline hju hmesh ⊢
  have hmark : ∀ j, Marks ((d, x), y j) := fun j => ordinary_marks hm j
  have hloops : Loops c h := ⟨hdis, fun n hn => (hrim n hn).trans pD.subset⟩
  have hgen : ∀ j, P106.Gen (geo c x (y j) h) ∧ Tour c h (y j) (geo c x (y j) h)
      (parentTrace ((d, x), y j) (geo c x (y j) h)) (branch dWin c (pt x) (pt (y j)) h) := by
    intro j
    obtain ⟨a1, a2, a3, a4⟩ := hT j
    -- continuity: both alternatives have a continuous trace
    have hcont : Continuous (parentTrace ((d, x), y j) (geo c x (y j) h)) := by
      rcases hg j with k | k
      · exact P103.parentTrace_continuous _ k.tame
      · have : parentTrace ((d, x), y j) (geo c x (y j) h) = fun _ => parentTrace ((d, x), y j) (geo c x (y j) h) 0 :=
          funext fun t => by unfold parentTrace; rw [k, k]
        rw [this]; exact continuous_const
    have T : Tour c h (y j) (geo c x (y j) h) (parentTrace ((d, x), y j) (geo c x (y j) h))
      (branch dWin c (pt x) (pt (y j)) h) := ⟨hcont, a1, a2, a3, a4⟩
    exact ⟨T.gen (d := ((d, x), y j)) (hmark j) (hr j).2.1 (hg j), T⟩
  have hhalf : ∀ j, ∀ z ∈ D, pt z ∈ (branch dWin c (pt x) (pt (y j)) h).trace → z ∈ (halfLayer dWin c h).trace := by
    intro j z hz hzp
    have hU : IsOpen (onSphere dWin) := P211.isOpen_onSphere dWin
    have hcirc : ∀ v ∈ S04.boundaryCircle, pt v ∈ frontier (onSphere dWin) := fun v hv => by
      rw [P212.frontier_onSphere]; exact ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩
    obtain ⟨g1, g2, -⟩ := ordinary_marks hm j
    obtain ⟨e, he, hze⟩ := P213.exists_excursion hU (hr j).1 (by
      show (branch dWin c (pt x) (pt (y j)) h).start ∈ _; rw [(hr j).2.1]; exact hcirc _ g1) (by
      show (branch dWin c (pt x) (pt (y j)) h).finish ∈ _; rw [(hr j).2.2.1]; exact hcirc _ g2)
      (by rw [onSphere_dWin]; exact (hr j).2.2.2) hzp ⟨z, pD ▸ hz, rfl⟩
    have h5 : pt z ∈ fanTrace dWin (fan dWin c (pt x) (fun n => pt (y n)) h) :=
      subset_closure (Or.inr (mem_iUnion₂.2 ⟨e, ⟨j, he⟩, hze⟩))
    rw [hF.2.2.2] at h5
    obtain ⟨v, hv, e⟩ := h5
    exact P202.pt_inj e ▸ hv
  have X : Ctx d c x y h :=
    { G := hG, ret := hret, loops := hloops, mark := hmark, gen := fun j => (hgen j).1, tour := fun j => (hgen j).2,
      half := hhalf, sep := hF.2.1, raw := hr, stab := hst
      cut := fun j z hz hzp => by
        refine exists_cut d c h (hmark j).2.2 (hmark j).1 (hmark j).2.1 (hr j).2.1 (hr j).2.2.1 (fun e => ?_) (hline j) hzp
          (mem_ball_zero_iff.1 hz)
        obtain ⟨z', hz', hz1, hz2⟩ := hju z hz (e ▸ hzp)
        exact hz2 (hhalf j z' hz' (by rw [e]; exact hz1)) }
  exact ⟨X, hmesh.2⟩

end CriticalFK.P1862
#print axioms CriticalFK.P1862.fresh_ctx
