import CriticalFK.P1138Cells

/-! P1138: the actual labelled carpet readout is measurable up to null sets. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1138
open S10 P801

/-- The complement of the carpet in the plane: the opposite side and all pieces. -/
def holes (s : Side) (x : PalmSample) : Window :=
  sideWindow x.2 s.opp ⊔ ⨆ i : ℕ × Side,
    if Act s i x then sideWindow (slot i.1 x) i.2 else ⊥

theorem measurable_holes (s : Side) : Measurable (holes s) := by
  have h1 : ∀ i : ℕ × Side, Measurable fun x : PalmSample =>
      if Act s i x then sideWindow (slot i.1 x) i.2 else ⊥ := fun i =>
    Measurable.ite (measurableSet_act s i)
      ((measurable_sideWindow i.2).comp (measurable_slot i.1)) measurable_const
  have h2 : Measurable fun x : PalmSample => ⨆ b : Bool,
      if b then sideWindow x.2 s.opp else ⨆ i : ℕ × Side,
        if Act s i x then sideWindow (slot i.1 x) i.2 else ⊥ := by
    refine measurable_iSup_window fun b => ?_
    cases b
    · simpa using measurable_iSup_window h1
    · simpa [Function.comp_def] using (measurable_sideWindow s.opp).comp
        (measurable_snd (α := WallSample) (β := S10.Wall))
  convert h2 using 1
  funext x
  rw [iSup_bool_eq]
  simp [holes]

theorem holes_eq {p : Bool} {x : PalmSample} (hS : ValidSystem p x.1.2)
    (hP : Occurs x.1.2 x.2) (s : Side) :
    pt ⁻¹' sideCarpet x.1.2 x.2 s = (points (holes s x))ᶜ := by
  have hv := P202.valid_of hS hP
  have h1 := P209.sides hv s
  have hc : closure (x.2.side s) = (x.2.side s.opp)ᶜ := by
    ext z
    constructor
    · exact fun hz hn => (h1.disj.closure_left h1.openB).le_bot ⟨hz, hn⟩
    · intro hn
      rw [h1.closureA]
      by_cases ht : z ∈ x.2.loop.trace
      · exact Or.inr ht
      · exact Or.inl ((h1.union ▸ ht : z ∈ x.2.side s ∪ x.2.side s.opp).resolve_right hn)
  have hp : points (holes s x) = pt ⁻¹' x.2.side s.opp ∪
      ⋃ i : ℕ × Side, points (if Act s i x then sideWindow (slot i.1 x) i.2 else ⊥) := by
    rw [← P206.points_side]
    unfold holes
    exact (TopologicalSpace.Opens.coe_sup _ _).trans
      (congrArg _ (TopologicalSpace.Opens.coe_iSup _))
  rw [P209.sideCarpet_eq hS hP, hc, hp]
  ext z
  simp only [mem_preimage, Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion, not_or]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨V, u, hV, hz⟩
    obtain ⟨m, hm, he⟩ := exists_slot hV.1
    have ha : Act s (m, u) x := (act_iff hS hP _).2
      ⟨hm, by show P209.Inn _ _ _ (slot m x) u; rw [he]; exact hV⟩
    refine ⟨(m, u), ?_⟩
    rw [ite_eq_left ha, P206.points_side]
    show pt z ∈ (slot m x).side u
    rw [he]; exact hz
  · rintro ⟨i, hi⟩
    by_cases ha : Act s i x
    · rw [ite_eq_left ha, P206.points_side] at hi
      exact ⟨_, _, ((act_iff hS hP i).1 ha).2, hi⟩
    · rw [ite_eq_right ha] at hi
      exact hi.elim

/-- The layer with the measurable trace and given labels. -/
def coded (s : Side) (l : ℕ → PalmSample → ℝ) (x : PalmSample) : Layer :=
  ⟨⟨(points (holes s x))ᶜ, (holes s x).isOpen.isClosed_compl⟩, fun n => l n x⟩

theorem measurable_coded (s : Side) {l : ℕ → PalmSample → ℝ} (hl : ∀ n, Measurable (l n)) :
    Measurable (coded s l) := by
  refine P212.measurable_layer_of (fun O hO => ?_) hl
  have e : {x | ((coded s l x).trace ∩ O).Nonempty} =
      holes s ⁻¹' {V : Window | (O \ points V).Nonempty} := by
    ext x
    show ((points (holes s x))ᶜ ∩ O).Nonempty ↔ (O \ points (holes s x)).Nonempty
    rw [inter_comm]; rfl
  rw [e]
  exact measurable_holes s (P202.meas_miss_window hO)

/-- The real height of a child, read from two lifts of the same field. -/
theorem label_eq {p : Bool} {x : PalmSample} (hS : ValidSystem p x.1.2)
    (hP : Occurs x.1.2 x.2)
    (hL : ∀ V, Occurs x.1.2 V → LiftAtWall x.1.1 V (liftAtWall x.1.1 V))
    {φ : PlaneTest} (hφ : mass φ = 1) {s : Side} {n : ℕ} {i : ℕ × Side} (h : Top s n i x) :
    P1086.carpetLabel x s n = (slot i.1 x).datum i.2 +
      (liftAtWall x.1.1 x.2 φ - liftAtWall x.1.1 (slot i.1 x) φ) := by
  have hc := childAt_of_top hS hP h
  have he : P1086.carpetChild x s n = (slot i.1 x, i.2) := by
    have hex : ∃ q, P1086.ChildAt x s n q := ⟨_, hc⟩
    unfold P1086.carpetChild
    rw [dite_eq_left hex]
    exact childAt_unique hS hP (Classical.choose_spec hex) hc
  unfold P1086.carpetLabel
  rw [ite_eq_left ⟨_, hc⟩, he]
  show sideHeight (actualLevel _ (slot i.1 x)) i.2 = _
  rw [(P205.actualLevel_eq (P202.valid_of hS hc.1.1) (hL _ hP).1 (hL _ hc.1.1) hφ).2]
  unfold S10.Wall.datum sideHeight
  ring

theorem label_aem {p : Bool} {Q : Measure WallSample}
    (hg : ∀ᵐ x ∂wallCampbell Q, ValidSystem p x.1.2 ∧ Occurs x.1.2 x.2 ∧
      ∀ V, Occurs x.1.2 V → LiftAtWall x.1.1 V (liftAtWall x.1.1 V))
    (hF : AEMeasurable (fun x : PalmSample => liftAtWall x.1.1 x.2) (wallCampbell Q))
    (s : Side) (n : ℕ) :
    AEMeasurable (fun x => P1086.carpetLabel x s n) (wallCampbell Q) := by
  obtain ⟨φ, hφ, -⟩ := P205.exists_mass_one 0 one_pos
  have hφF : AEMeasurable (fun x : PalmSample => liftAtWall x.1.1 x.2 φ) (wallCampbell Q) :=
    (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hF
  let D : Option (ℕ × Side) → Set PalmSample := fun o =>
    o.elim (⋂ i, {x | Top s n i x}ᶜ) fun i => {x | Top s n i x}
  have hcov : ⋃ o, D o = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases h : ∃ i, Top s n i x
    · obtain ⟨i, hi⟩ := h
      exact ⟨some i, hi⟩
    · exact ⟨none, mem_iInter.2 fun i hi => h ⟨i, hi⟩⟩
  rw [← Measure.restrict_univ (μ := wallCampbell Q), ← hcov, aemeasurable_iUnion_iff]
  rintro (_ | i)
  · refine (aemeasurable_const (b := (0 : ℝ))).congr ?_
    have hm : MeasurableSet (D none) :=
      MeasurableSet.iInter fun i => (measurableSet_top s n i).compl
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem hm] with x hx hn
    have hne : ¬ ∃ q, P1086.ChildAt x s n q := by
      rintro ⟨q, hq⟩
      obtain ⟨m, -, ht⟩ := top_of_childAt hx.1 hx.2.1 hq
      exact mem_iInter.1 hn (m, q.2) ht
    unfold P1086.carpetLabel
    rw [ite_eq_right hne]
  · have hsub : D (some i) ⊆ slotOn i.1 := fun x hx => hx.1.1
    have h1 : AEMeasurable (fun x : PalmSample => (slot i.1 x).datum i.2 +
        (liftAtWall x.1.1 x.2 φ - liftAtWall x.1.1 (slot i.1 x) φ))
        ((wallCampbell Q).restrict (D (some i))) :=
      ((P202.measurable_datum i.2).comp (measurable_slot i.1)).aemeasurable.add
        (hφF.restrict.sub ((slot_aem hφF i.1).mono_measure (Measure.restrict_mono hsub le_rfl)))
    refine h1.congr ?_
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem (measurableSet_top s n i)] with x hx ht
    exact (label_eq hx.1 hx.2.1 hx.2.2 hφ ht).symm

/-- Only the lift, Gaussian, counting and validity premises are used. -/
theorem carpetReadout_aem {p : Bool} {Q : Measure WallSample}
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2)
    (hL : ∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2))
    (hG : SideGaussian (wallCampbell Q)) (hs : SigmaFinite ((wallCampbell Q).map Prod.snd))
    (s : Side) : AEMeasurable (P1086.carpetReadout s) (wallCampbell Q) := by
  have hg : ∀ᵐ x ∂wallCampbell Q, ValidSystem p x.1.2 ∧ Occurs x.1.2 x.2 ∧
      ∀ V, Occurs x.1.2 V → LiftAtWall x.1.1 V (liftAtWall x.1.1 V) := by
    apply (P208.ae_wallCampbell_iff Q _).2
    filter_upwards [hv, (P208.ae_wallCampbell_iff Q _).1 hL] with x h1 h2 W hW
    exact ⟨h1, hW, h2⟩
  have hF := lift_aem hL hG hs (hg.mono fun x hx => P202.valid_of hx.1 hx.2.1)
  have hl := label_aem hg hF s
  refine measurable_snd.aemeasurable.prodMk (hF.prodMk ?_)
  refine ⟨coded s fun n => (hl n).mk _, measurable_coded s fun n => (hl n).measurable_mk, ?_⟩
  filter_upwards [hg, ae_all_iff.2 fun n => (hl n).ae_eq_mk] with x hx hlab
  have hc : IsClosed (pt ⁻¹' sideCarpet x.1.2 x.2 s) :=
    (P208.sideCarpet_closed hx.1 hx.2.1).preimage OnePoint.continuous_coe
  unfold P1086.carpetLayer
  rw [dite_eq_left hc]
  unfold coded
  congr 1
  · exact TopologicalSpace.Closeds.ext (holes_eq hx.1 hx.2.1 s)
  · exact funext hlab

theorem Gap1_of : CriticalFK.P1086.Gap1 := fun _ _ h s =>
  carpetReadout_aem h.geometry.valid h.lift h.gaussian h.counting.1 s

end CriticalFK.P1138
