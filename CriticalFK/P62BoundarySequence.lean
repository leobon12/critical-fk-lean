import CriticalFK.P62BoundaryProbability
import MoT.S03S2F

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03A1B

theorem below_restrict {U V : Window} (hVU : V ≤ U) {I J : Set ℝ}
    (hI : FlatEdge V I) (hIJ : I ⊆ J) {γ : ℝ} {h : Fld U} (H : EdgeEvent γ J h) :
    S04.boundaryBelow γ I (restrictField V h) = (S04.boundaryBelow γ J h).restrict I := by
  simp only [S04.boundaryBelow, (edge_loc hVU hI hIJ H).2, Measure.restrict_smul]

theorem below_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {γ : ℝ} {h : Fld U}
    (H : EdgeEvent γ I h) {w : ℂ → ℝ} (hw : ContinuousOn w (points U ∪ onLine I)) :
    S04.boundaryBelow γ I (h + regular U w) =
      (S04.boundaryBelow γ I h).withDensity (fun x => ENNReal.ofReal (Real.exp (γ / 2 * w x))) := by
  simp only [S04.boundaryBelow, (edge_weyl hI H hw).2, withDensity_smul_measure]

theorem vague_restrict_source {I : Set ℝ} {m : ℕ → Measure ℝ} {μ : Measure ℝ} :
    Vg I (fun n => (m n).restrict I) μ ↔ Vg I m μ := by
  constructor <;> rintro ⟨h0, hf, ht⟩ <;> refine ⟨h0, hf, fun f hc hs hI => ?_⟩
  · simpa only [integral_restrict_tsupport hI] using ht f hc hs hI
  · simpa only [integral_restrict_tsupport hI] using ht f hc hs hI

def Limit {U : Window} (I : Set ℝ) (a : ℕ → ℝ) (h : Fld U) (μ : Measure ℝ) : Prop :=
  Vg I (fun n => S04.boundaryBelow (a n) I h) μ

def selected {U : Window} (I : Set ℝ) (a : ℕ → ℝ) : Fld U → Measure ℝ :=
  reader I (fun n => S04.boundaryBelow (a n) I)

theorem below_locFin {U : Window} (I : Set ℝ) {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (h : Fld U) :
    LocFin I (fun n => S04.boundaryBelow (a n) I h) :=
  fun K hK hKI => Eventually.of_forall fun n => (below_local (ha n) I h).2 K hK hKI

theorem selected_measurable {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) : Measurable (selected (U := U) I a) :=
  reader_measurable hI.1 (fun n => measurable_below (a n) hI) (below_locFin I ha)

theorem exists_limit_measurable {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) : MeasurableSet {h : Fld U | ∃ μ, Limit I a h μ} :=
  measurableSet_exists_vague hI.1 (fun n => measurable_below (a n) hI) (below_locFin I ha)

theorem selected_eq {U : Window} {I : Set ℝ} (hI : IsOpen I) {a : ℕ → ℝ}
    {h : Fld U} {μ : Measure ℝ} (H : Limit I a h μ) : selected I a h = μ := reader_eq hI H

theorem selected_spec {U : Window} {I : Set ℝ} (hI : IsOpen I) {a : ℕ → ℝ}
    {h : Fld U} (H : ∃ μ, Limit I a h μ) : Limit I a h (selected I a h) := by
  rw [selected_eq hI H.choose_spec]
  exact H.choose_spec

theorem selected_local {U : Window} (I : Set ℝ) (a : ℕ → ℝ) (h : Fld U) :
    S04.LocalFiniteOn I (selected I a h) := by
  unfold selected reader
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · exact ⟨by simp, by simp⟩

theorem limit_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝 2))
    {h : Fld U} {μ : Measure ℝ} (H : Limit I a h μ)
    (hgood : ∀ n, EdgeEvent (a n) I h)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points U ∪ onLine I)) :
    Limit I a (h + regular U w) (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (w x)))) := by
  have hwR : ContinuousOn (fun x : ℝ => w x) I :=
    hw.comp Complex.continuous_ofReal.continuousOn (fun x hx => Or.inr ⟨x, hx, rfl⟩)
  have ht' : Tendsto (fun n => a n / 2) atTop (𝓝 1) := by simpa using ht.div_const 2
  have HV := vague_exp hI.1 H (fun n => below_local (ha n) I h) hwR ht'
  simpa only [Limit, below_add hI (hgood _) hw, one_mul] using HV

theorem limit_restrict {U V : Window} (hVU : V ≤ U) {I J : Set ℝ}
    (hI : FlatEdge V I) (hIJ : I ⊆ J) {a : ℕ → ℝ} {h : Fld U}
    {μ : Measure ℝ} (H : Limit J a h μ) (hgood : ∀ n, EdgeEvent (a n) J h) :
    Limit I a (restrictField V h) (μ.restrict I) := by
  change Vg I _ _
  simp only [below_restrict hVU hI hIJ (hgood _)]
  exact vague_restrict_source.mpr (H.restrict hI.1 hIJ)

theorem limit_subseq {U : Window} {I : Set ℝ} {a : ℕ → ℝ} {h : Fld U}
    {μ : Measure ℝ} (H : Limit I a h μ) {b : ℕ → ℕ} (hb : StrictMono b) :
    Limit I (a ∘ b) h μ := ⟨H.1, H.2.1, fun f hf hc hs => (H.2.2 f hf hc hs).comp hb.tendsto_atTop⟩

theorem disk_gff (z r : ℝ) : GFF (S01.diskLaw z r) id (fun _ => 0) :=
  Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
    (S03S2.loc_cont continuousOn_const)

theorem disk_edge {z r : ℝ} {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ Z ∂S01.diskLaw z r, ∀ n, EdgeEvent (a n) (edgeInterval z r)
      (S03F1.evenFld (halfBallW z r) Z) := by
  apply ae_all_iff.2
  intro n
  exact ae_of_ae_map (S03A9A.meas_even (disk_gff z r)).aemeasurable
    ((edge_class (ha n) _ _ _ (S03A9A.flat_half z r) (S03A9A.loc_even (disk_gff z r))).mono
      fun h hh => hh.self)

theorem plane_edge {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ h ∂S01.wholePlaneLaw, ∀ n, EdgeEvent (a n) univ (S03F1.evenFld hWin h) := by
  have hFree := S03F1.free_even S03A8.freeLaw_free
  apply ae_all_iff.2
  intro n
  exact ae_of_ae_map hFree.meas
    ((edge_class (ha n) _ _ _ (by exact ⟨isOpen_univ, fun x _ => ⟨1, zero_lt_one, by ext z; exact and_comm⟩⟩)
      (S03S2.edge_free hFree univ)).mono fun h hh => hh.self)

end CriticalFK.P62.Boundary
