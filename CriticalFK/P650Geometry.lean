import CriticalFK.P650Split
import CriticalFK.P157Inside
import CriticalFK.P158Glue

/-! P650: `S48.StepGeometry` for the step of a sample, from the facts on the exploration and on the pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P650
open S48 (StepData LoopDisk CutDisk LoopsSplit cutLength RegularDisk StepGeometry PieceGeometry LoopDisk)
open S04 (CircleLength diskState boundaryLabel)
open S09 (GoodReading unitChart)
open S44 (levelLaw)

/-- The place of the pieces: disjoint, not containing an image of a label, finitely many large ones, full area. -/
structure Placed (w : Smp) : Prop where
  disj : ∀ n m, n ≠ m → (pc w n).isSome → (pc w m).isSome → Disjoint (cht w n '' Metric.ball 0 1) (cht w m '' Metric.ball 0 1)
  label : ∀ n, (pc w n).isSome → ∀ u : S07.Occurrence (path w), S07.occurrenceImage (br w) u ∉ cht w n '' Metric.ball 0 1
  small : ∀ ε > 0, {n | (pc w n).isSome ∧ ε ≤ Metric.diam (cht w n '' Metric.closedBall 0 1)}.Finite
  rest : (w.1.1.1.2.1 : Measure ℂ) (Metric.ball 0 1 \ ⋃ n ∈ {n | (pc w n).isSome}, cht w n '' Metric.ball 0 1) = 0

/-- What is used of the disk itself. -/
structure DiskOK (d : S05.D) : Prop where
  root : d.2 ∈ Metric.sphere (0 : ℂ) 1
  len : CircleLength (d.1.2.2 : Measure ℂ) 1
  off : (d.1.2.1 : Measure ℂ) (Metric.ball 0 1)ᶜ = 0
  pos : ∀ U : Set ℂ, IsOpen U → U.Nonempty → U ⊆ Metric.ball 0 1 → 0 < (d.1.2.1 : Measure ℂ) U
  read : GoodReading d.1.1
  form : d.1 = diskState 2 d.1.1

/-- Simple disjoint loops in the open disk. -/
def LoopsIn (Γ : ST3.LoopCollection) : Prop :=
  Γ.IsSimpleDisjoint ∧ ∀ i : ST3.Occurrence Γ, (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1

theorem ae_diskOK : ∀ᵐ d ∂S05.K 2 1, DiskOK d := by
  have h1 := P91.sampled_good one_pos (P101.disk_good P158.l44 (Or.inr rfl) one_pos)
  have h2 : ∀ᵐ d ∂S05.K 2 1, GoodReading d.1.1 :=
    ae_of_ae_map (p := fun d : S04.DiskState => GoodReading d.1) measurable_fst.aemeasurable
      ((P158.K_fst one_pos).symm ▸ P189.criticalDisk_good P192.intrinsic_version_closed one_pos)
  filter_upwards [h1, h2, P475.ae_OK one_pos, P158.K_fine one_pos] with d a b c f
  have hD : points dWin = Metric.ball 0 1 := P189.points_disk
  refine ⟨mem_sphere_zero_iff_norm.2 a.2, a.1, ?_, fun U hU hn hs => ?_, b, c.form⟩
  · have := P158.fine_null f
    rwa [show IGBlueprint.D = Metric.ball 0 1 from P158.dball] at this
  · rw [f.2]
    exact f.1.2.1.2.2 U hU (hs.trans hD.ge) hn

theorem ae_loopsIn : ∀ᵐ h ∂levelLaw 0, LoopsIn (nst h) := by
  have hν : S43.IsNestedCLE4In (S43.disk 1) (ST3.nestedDiskLaw 1 zero_lt_one) := by
    have h := (P723.nestedDisk.1 dWin P465.dom_disk).exists
    rw [P475.disk_one] at h
    exact Classical.epsilon_spec h
  have h1 := P157.nested_inside P201.U6_1a_new hν
  rw [← nst_spec.2.1] at h1
  filter_upwards [ae_of_ae_map nst_spec.1.aemeasurable h1, nst_spec.2.2] with h a b
  exact ⟨b.2, a⟩

variable {w : Smp}

theorem regular_disk (hd : DiskOK w.1.1) (hl : LoopsIn (nst w.1.2.2)) : RegularDisk (step w).disk := by
  refine ⟨hd.root, hd.len, hd.off, ?_, hl.1, hl.2⟩
  have h := hd.pos _ Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩ subset_rfl
  exact ENNReal.toReal_pos (h.trans_le (measure_mono (subset_univ _))).ne' (measure_ne_top (w.1.1.1.2.1 : Measure ℂ) _)

theorem map_image {n : ℕ} (hc : ContinuousOn (cht w n) (Metric.closedBall 0 1)) {A : Set ℂ} (hA : A ⊆ Metric.closedBall 0 1) :
    (step w).map n '' A = cht w n '' A := image_congr fun _ hz => step_map hc (hA hz)

/-- The change of the proxy sees the map on the open disk only. -/
theorem proxy_congr {d d' : S04.DiskState} {F G : ℂ → ℂ} (h : EqOn F G IGBlueprint.D) (hG : S07.ProxyChange d d' G) : S07.ProxyChange d d' F := by
  intro p
  have hO : IsOpen IGBlueprint.D := Metric.isOpen_ball
  have mem : ∀ {n : ℕ} {t : ℕ → ℝ}, Monotone t → t 0 = 0 → t n = 1 → ∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1 := fun {n t} m a b i hi =>
    ⟨a ▸ m (Nat.zero_le i), b ▸ m hi⟩
  have e1 : S06.length (S06.unitProxy 2 d.1) (F ∘ p.val) 0 1 = S06.length (S06.unitProxy 2 d.1) (G ∘ p.val) 0 1 := by
    unfold S06.length
    refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun m => iSup_congr fun a => iSup_congr fun b =>
      Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [Function.comp_apply]
    rw [h (p.2 _ (mem m a b i hi'.le)), h (p.2 _ (mem m a b (i + 1) hi'))]
  have e2 : S06.weightedLength (S06.unitProxy 2 d'.1) (fun z => ENNReal.ofReal (Real.rpow ‖deriv F z‖ (S06.xi0 * (S06.Q0 - 2)))) p.val =
      S06.weightedLength (S06.unitProxy 2 d'.1) (fun z => ENNReal.ofReal (Real.rpow ‖deriv G z‖ (S06.xi0 * (S06.Q0 - 2)))) p.val := by
    unfold S06.weightedLength
    refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun m => iSup_congr fun a => iSup_congr fun b =>
      Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    congr 1
    refine iInf_congr fun u => iInf_congr fun hu => ?_
    have hp := p.2 u ⟨(mem m a b i hi'.le).1.trans hu.1, hu.2.trans (mem m a b (i + 1) hi').2⟩
    show ENNReal.ofReal (Real.rpow ‖deriv F (p.1 u)‖ _) = ENNReal.ofReal (Real.rpow ‖deriv G (p.1 u)‖ _)
    rw [(h.eventuallyEq_of_mem (hO.mem_nhds hp)).deriv_eq]
  rw [e1, e2]; exact hG p

theorem piece_geometry {n : ℕ} {c : S05.PinchDisk S05.D} (hd : DiskOK (dsk w n)) (h : Fits w n c)
    (hp : S07.ProxyChange w.1.1.1 (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1) (cht w n)) : PieceGeometry (step w) n c := by
  have e : EqOn ((step w).map n) (cht w n) (Metric.closedBall 0 1) := fun z hz => step_map h.cont hz
  have e' : EqOn ((step w).map n) (cht w n) (Metric.ball 0 1) := e.mono Metric.ball_subset_closedBall
  have hD : points dWin = Metric.ball 0 1 := P189.points_disk
  have him := map_image h.cont Metric.ball_subset_closedBall
  refine ⟨h.per, fun z hz => ?_, ⟨h.cut.1.congr e', h.cut.2.1.congr e'.symm, ?_, h.cut.2.2.2⟩, fun t ht => ?_, ?_, ?_⟩
  · rw [e' hz]; have := h.conf.maps (hD.symm ▸ hz : z ∈ points dWin); rwa [hD] at this
  · refine h.cut.2.2.1.trans (S03S2.chg_congr' 2 (fun z hz => ?_) _)
    have : S04.compactify z ∈ Metric.ball (0 : ℂ) 1 := hD ▸ P107.conf_compactify.maps hz
    show Complex.log (S04.uncayley (cht w n (S04.compactify z))) = _
    rw [e' this]
  · have hm : boundaryLabel ((dsk w n).1.2.2 : Measure ℂ) (dsk w n).2 (if S48.forward c then t else -t) ∈ Metric.closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (le_of_eq (P91.label_mem _ (mem_sphere_zero_iff_norm.1 hd.root) _))
    refine Eq.trans ?_ (h.label t ht)
    exact e hm
  · rw [him]
    refine h.area.trans ?_
    congr 1
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    exact (e' hz).symm
  · exact proxy_congr (P158.dball ▸ e') hp

theorem dense_pieces (hd : DiskOK w.1.1) (hP : Placed w) :
    Metric.closedBall 0 1 ⊆ closure (⋃ n ∈ {n | (pc w n).isSome}, cht w n '' Metric.ball 0 1) := by
  rw [← closure_ball _ one_ne_zero]
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  by_contra hn
  have ho : IsOpen (Metric.ball (0 : ℂ) 1 ∩ (closure (⋃ n ∈ {n | (pc w n).isSome}, cht w n '' Metric.ball 0 1))ᶜ) :=
    Metric.isOpen_ball.inter isClosed_closure.isOpen_compl
  have := hd.pos _ ho ⟨z, hz, hn⟩ inter_subset_left
  refine this.ne' (measure_mono_null (fun x hx => ?_) hP.rest)
  exact ⟨hx.1, fun h => hx.2 (subset_closure h)⟩

/-- What the exploration of the sample gives. -/
structure Explored (w : Smp) : Prop where
  labels : S09.LabelInput (br w)
  polar : S07.Polarity (path w)
  simple : S07.CompletedSimpleTrunk (br w)
  jumps : S07.JumpGeometry (br w)
  matched : S07.MatchedJumps (br w)
  source : (br w).exploration.geometry.trunk 0 = w.1.1.2
  start : (path w).2.val 0 = (w.1.2.1, 1 - w.1.2.1)

theorem piece_some (h : Explored w) (n : ℕ) (hn : (S07.jumpEnumeration (path w) n).isSome) : (pc w n).isSome := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨m, ⟨c, h1, h2, h3⟩, -⟩ := h.matched.2 j (((P142.isJumpEnumeration.2 (path w)).1 j).2 ⟨n, hj⟩)
  have hx : ∃ n c, (br w).exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = S07.toBool j.2 := ⟨m, c, h1, h2, h3⟩
  unfold pc
  rw [hj]
  show (S07.jumpComponent (br w) j.1 j.2).isSome = true
  unfold S07.jumpComponent
  rw [dite_eq_left hx]
  obtain ⟨c', h', -⟩ := Nat.find_spec hx
  rw [h']; rfl

/-- **The geometry of the step.** -/
theorem step_geometry (hd : DiskOK w.1.1) (hl : LoopsIn (nst w.1.2.2)) (hk : ∀ n, DiskOK (dsk w n) ∧ LoopsIn (nst (fld w n)))
    (hE : Explored w) (hF : ∀ n c, pc w n = some c → Fits w n c)
    (hX : ∀ n c, pc w n = some c → S07.ProxyChange w.1.1.1 (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1) (cht w n))
    (hP : Placed w) (hL : Loops w) : StepGeometry (step w) := by
  have hc : ∀ n, (pc w n).isSome → ContinuousOn (cht w n) (Metric.closedBall 0 1) := fun n hn => by
    obtain ⟨c, h⟩ := Option.isSome_iff_exists.1 hn; exact (hF n c h).cont
  have eb : ∀ n, (pc w n).isSome → (step w).map n '' Metric.ball 0 1 = cht w n '' Metric.ball 0 1 := fun n hn =>
    map_image (hc n hn) Metric.ball_subset_closedBall
  have eu : (⋃ n ∈ {n | ((step w).piece n).isSome}, (step w).map n '' Metric.ball 0 1) = ⋃ n ∈ {n | (pc w n).isSome}, cht w n '' Metric.ball 0 1 :=
    iUnion₂_congr fun n hn => eb n hn
  refine ⟨regular_disk hd hl, ⟨(S07.freshMarked w.1.1 w.1.2.1).2, ?_, rfl, hE.source⟩, hE.labels, hE.polar, hE.simple, hE.jumps, hE.matched, ?_,
    piece_some hE, fun n c h => piece_geometry (hk n).1 (hF n c h) (hX n c h), fun n m h h1 h2 => ?_, fun n h u => ?_, fun ε hε => ?_, ?_, ?_, ?_⟩
  · exact mem_sphere_zero_iff_norm.2 (P91.label_mem _ (mem_sphere_zero_iff_norm.1 hd.root) _)
  · show ((path w).2.val 0).1 + ((path w).2.val 0).2 = 1
    rw [hE.start]; ring
  · rw [eb n h1, eb m h2]; exact hP.disj n m h h1 h2
  · rw [eb n h]; exact hP.label n h u
  · refine (hP.small ε hε).subset fun n hn => ⟨hn.1, ?_⟩
    rw [← map_image (hc n hn.1) subset_rfl]; exact hn.2
  · rw [eu]; exact dense_pieces hd hP
  · rw [eu]; exact hP.rest
  · exact loops_split hF (fun n => ⟨(hk n).1.read, (hk n).1.form, (hk n).1.len, (hk n).2.1, (hk n).2.2⟩) hl.1 hL hP.disj

end CriticalFK.P650
