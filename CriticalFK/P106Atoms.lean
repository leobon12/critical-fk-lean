import CriticalFK.P106Clock
import CriticalFK.P106Side
import CriticalFK.P106Prime

/-! P106: the observed cuts are a measurable function of field and branch, up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05

/-- What is needed of a branch. -/
def Fine (g : Geometry) : Prop := Gen g ∧ Continuous g.force ∧ Uq g

theorem ae_fine (h : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) : ∀ᵐ g ∂branchLaw (kappa γ), Fine g :=
  (ae_gen h hγ).and (ae_exc h hγ)

theorem ct_pos {g : Geometry} (hg : Gen g) {n : ℕ} (hv : Vd n g) : 0 < ct (rationalPoint n) g :=
  (comp_cut hg hv).pos

theorem pin_ae {β : Measure Geometry} [IsFiniteMeasure β] {G₀ : Set Geometry} (h0 : MeasurableSet G₀)
    (h1 : ∀ g ∈ G₀, Gen g) (n : ℕ) :
    AEMeasurable ((G₀ ∩ {g | Vd n g}).indicator (PN n)) β := by
  set s := G₀ ∩ {g | Vd n g}
  have hs : MeasurableSet s := h0.inter (Vd_meas n)
  rw [aemeasurable_indicator_iff hs, ← map_comap_subtype_coe hs β]
  have : IsFiniteMeasure (Measure.comap ((↑) : s → Geometry) β) := ⟨by
    rw [comap_subtype_coe_apply hs]; exact measure_lt_top _ _⟩
  refine (MeasurableEmbedding.subtype_coe hs).aemeasurable_map_iff.2 ?_
  refine PN_meas measurable_subtype_coe (fun ω => ⟨h1 _ ω.2.1, ω.2.2⟩) _ fun ω => ?_
  have hg := h1 _ ω.2.1
  rcases cut_iff hg 1 0 n with ⟨-, c, hc, e1, -, -, -, -, e2, e3⟩ | ⟨h, -⟩
  · obtain ⟨k1, k2, -⟩ := P112.pinch_run (P107.marks 0) hg.tame hg.full0 hc
    have k3 : incomingTimes (fieldParent 0) ω c = {s | IT n ω s} := by
      unfold incomingTimes IT
      rw [e1, e2, e3]; rfl
    have k4 : incomingPrime (fieldParent 0) ω c = PN n ω := PN_eq e1 e2 e3
    rw [k3, e1] at k1
    rw [k3, k4, e1, e3] at k2
    exact ⟨k1, k2⟩
  · exact absurd ω.2.2 h

/-- The time of the cut on the quantum clock. -/
def QT (γ : ℝ) (n : ℕ) (p : S04.StripField × Geometry) : ℝ≥0 := (QC γ (p, ct (rationalPoint n) p.2)).toNNReal
theorem QT_meas (γ : ℝ) (n : ℕ) : Measurable (QT γ n) :=
  ((QC_meas γ fun _ => positive_meas (ct_meas _)).comp
    (measurable_id.prodMk ((ct_meas _).comp measurable_snd))).real_toNNReal

/-- The atom of a cut. -/
def AT (γ : ℝ) (n : ℕ) (p : S04.StripField × Geometry) : CutAtom :=
  ((QT γ n p : ℝ), decide (p.2 ∈ SL (rationalPoint n)), decide (Ps n p.2), FL γ n p, (FD γ n p, PN n p.2))

def OB (γ : ℝ) (t : ℝ≥0) (n : ℕ) (p : S04.StripField × Geometry) : Measure CutAtom :=
  if Vd n p.2 ∧ QT γ n p ≤ t then Measure.dirac (AT γ n p) else 0

theorem observed_eq {g : Geometry} (hg : Fine g) (γ : ℝ) (t : ℝ≥0) (h : S04.StripField) :
    observedCuts (pinchRun γ (fieldParent h) g) t = Measure.sum fun n => OB γ t n (h, g) := by
  unfold observedCuts
  congr 1
  funext n
  show ((rawCut γ (fieldParent h) g n).map (pinchChild γ (fieldParent h) g)).elim 0 _ = _
  unfold OB
  rcases cut_iff hg.1 γ h n with ⟨hv, c, hc, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hv, h0⟩
  · rw [hc]
    have k : (pinchChild γ (fieldParent h) g c).time = QT γ n (h, g) := by
      show (quantumClock γ (fieldParent h) g c.time).toNNReal = _
      rw [QC_eq hg.1, e1]; rfl
    have k2 : cutAtom (pinchChild γ (fieldParent h) g c) = AT γ n (h, g) := by
      have k3 : (pinchChild γ (fieldParent h) g c).disk = (FD γ n (h, g), PN n g) := by
        show (c.disk.1, incomingPrime (fieldParent h) g c) = _
        rw [e5, prime_field, PN_eq e1 e6 e7]
      have k4 : c.side = decide (g ∈ SL (rationalPoint n)) := by
        rw [e2, Bool.eq_iff_iff, decide_eq_true_eq]
        exact side_iff hg.1 hg.2.1 hg.2.2 hv.1 (ct_pos hg.1 hv)
      unfold cutAtom AT
      rw [k, k3]
      show (_, c.side, c.positive, c.perimeter, _) = _
      rw [k4, e3, e4]; rfl
    show (if _ ≤ t then _ else _) = _
    rw [k, k2]
    simp only [hv, true_and]
  · rw [h0]
    simp [hv]

variable {μ : Measure (S04.StripField × Geometry)} {P : Measure S04.StripField} {β : Measure Geometry}

theorem decide_null {S : Set Geometry} (h : NullMeasurableSet S β) : AEMeasurable (fun g => decide (g ∈ S)) β := by
  obtain ⟨T, hT, hST⟩ := h
  refine ⟨fun g => decide (g ∈ T), ?_, ?_⟩
  · exact measurable_to_bool (by convert hT using 1; ext g; simp)
  · filter_upwards [hST] with g hg
    have : g ∈ S ↔ g ∈ T := iff_of_eq hg
    simp only [this]

theorem OB_ae [SFinite P] [IsFiniteMeasure β] (hF : ∀ᵐ g ∂β, Fine g) (γ : ℝ) (t : ℝ≥0) (n : ℕ) :
    AEMeasurable (OB γ t n) (P.prod β) := by
  obtain ⟨G₀, h0, m0, h1⟩ := hF.exists_measurable_mem
  have q : Measure.QuasiMeasurePreserving Prod.snd (P.prod β) β := Measure.quasiMeasurePreserving_snd
  have a1 : AEMeasurable (fun p : S04.StripField × Geometry => (G₀ ∩ {g | Vd n g}).indicator (PN n) p.2) (P.prod β) :=
    (pin_ae m0 (fun g hg => (h1 g hg).1) n).comp_quasiMeasurePreserving q
  have a2 : AEMeasurable (fun p : S04.StripField × Geometry => decide (p.2 ∈ SL (rationalPoint n))) (P.prod β) :=
    (decide_null (SL_null (rationalPoint n) β)).comp_quasiMeasurePreserving q
  have a3 : Measurable fun p : S04.StripField × Geometry => decide (Ps n p.2) :=
    (measurable_to_bool (f := fun g : Geometry => decide (Ps n g)) (by
      convert positive_meas (ct_meas (rationalPoint n)) using 1; ext g
      exact iff_of_eq (decide_eq_true_eq (p := Ps n g)))).comp measurable_snd
  have a4 : AEMeasurable (fun p : S04.StripField × Geometry => (((QT γ n p : ℝ), decide (p.2 ∈ SL (rationalPoint n)),
      decide (Ps n p.2), FL γ n p, (FD γ n p, (G₀ ∩ {g | Vd n g}).indicator (PN n) p.2)) : CutAtom)) (P.prod β) :=
    (measurable_coe_nnreal_real.comp (QT_meas γ n)).aemeasurable.prodMk (a2.prodMk (a3.aemeasurable.prodMk
      ((FL_meas γ n).aemeasurable.prodMk ((FD_meas γ n).aemeasurable.prodMk a1))))
  have hS : MeasurableSet {p : S04.StripField × Geometry | Vd n p.2 ∧ QT γ n p ≤ t} :=
    (measurable_snd (Vd_meas n)).inter
      (show MeasurableSet {p : S04.StripField × Geometry | QT γ n p ≤ t} from
        (QT_meas γ n) (measurableSet_Iic (a := t)))
  have a5 := (Measure.measurable_dirac.comp_aemeasurable a4).indicator hS
  refine a5.congr ?_
  filter_upwards [q.ae h0] with p hp
  unfold OB
  by_cases h : Vd n p.2 ∧ QT γ n p ≤ t
  · rw [indicator_of_mem (show p ∈ {p : S04.StripField × Geometry | Vd n p.2 ∧ QT γ n p ≤ t} from h), ite_eq_left h]
    have k : (G₀ ∩ {g | Vd n g}).indicator (PN n) p.2 = PN n p.2 :=
      indicator_of_mem (show p.2 ∈ G₀ ∩ {g | Vd n g} from ⟨hp, h.1⟩) _
    simp only [Function.comp_apply, k]
    rfl
  · rw [indicator_of_notMem (show p ∉ {p : S04.StripField × Geometry | Vd n p.2 ∧ QT γ n p ≤ t} from h), ite_eq_right h]

theorem sum_ae {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {μ : Measure Z} {m : ℕ → Z → Measure Y}
    (h : ∀ n, AEMeasurable (m n) μ) : AEMeasurable (fun z => Measure.sum fun n => m n z) μ := by
  refine ⟨fun z => Measure.sum fun n => (h n).mk _ z, ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.sum_apply _ hA]
    exact Measurable.tsum fun n => (Measure.measurable_coe hA).comp (h n).measurable_mk
  · filter_upwards [ae_all_iff.2 fun n => (h n).ae_eq_mk] with z hz
    simp only [hz]

theorem observed_ae [SFinite P] [IsFiniteMeasure β] (hF : ∀ᵐ g ∂β, Fine g) (γ : ℝ) (t : ℝ≥0) :
    AEMeasurable (fun p : S04.StripField × Geometry => observedCuts (pinchRun γ (fieldParent p.1) p.2) t) (P.prod β) := by
  refine (sum_ae fun n => OB_ae hF γ t n).congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := β)).ae hF] with p hp
  exact (observed_eq hp γ t p.1).symm

end CriticalFK.P106
