import CriticalFK.P655Law
import CriticalFK.P655Slots
import CriticalFK.P655Measurable
import CriticalFK.P481Cap
import CriticalFK.P482Main
import CriticalFK.P484Seam

/-! P655: `S48.FanStart`, the fan at depth 0. -/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S48

local instance closedsMS_start : MeasurableSpace (Closeds ST3.Sphere) := borel _
local instance closedsBS_start : BorelSpace (Closeds ST3.Sphere) := ⟨rfl⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- At depth 0 the whole disk is unresolved, so only the boundary counts. -/
theorem spatial_zero (h : CapSphere) {D : S08.Filling} (hD : 0 < D.1) {y : LoopDisk} (hy : RegularDisk y) {ε : ℝ} (hε : 0 < ε)
    (F : Frame D) (hs : ∀ z ∈ capSide F.cap, F.place z ∈ closedDisc) (hF : BoundaryNear ε F y) :
    SpatialNear ε {Metric.closedBall 0 1} F y := by
  have hin : ∀ S ⊆ closedDisc, InsideOne ε {Metric.closedBall 0 1} S := by
    intro S hS
    refine ⟨_, rfl, fun z hz => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hS hz
    exact ⟨u, hu, by rwa [dist_self]⟩
  refine ⟨hF, fun t => .inr (hin _ inter_subset_right), ∅, ∅, Equiv.equivOfIsEmpty _ _, fun h => h.elim, fun i => i.2.elim,
    fun i _ hi => .inr (hin _ ?_), fun j _ => .inr (hin _ ?_)⟩
  · rw [(F.tour_spec i).2]
    rintro _ ⟨z, hz, rfl⟩
    exact hs z (P484.trace_side h hD i hi hz)
  · exact (hy.2.2.2.2.2 j).trans (image_mono Metric.ball_subset_closedBall)

/-- The samples which are near to every large disk without pinches, and whose first `N` entries are not cut by the seam. -/
def Fine (Φ : FanSpace T Z) (N : ℕ) (ε : ℝ) (m : ℕ) : Set Z :=
  {z | Unwrapped Φ N m z ∧ ∀ D : S08.Filling, m + 1 ≤ D.1 → D.2 ∉ S09.pinchEvent D.1 (1 / ((m : ℝ) + 1)) →
    ∃ F : Frame D, I01.joinedDisk D.2 = some F.cap ∧ SpatialNear ε {Metric.closedBall 0 1} F (Φ.rooted z [])}

theorem fine_mono (Φ : FanSpace T Z) (N : ℕ) (ε : ℝ) : Monotone (Fine Φ N ε) := by
  rintro m m' h z ⟨⟨h0, h1⟩, h2⟩
  have hR : (m : ℝ) ≤ m' := by exact_mod_cast h
  refine ⟨⟨h0, fun j hj => le_trans (by gcongr) (h1 j hj)⟩, fun D hD hp => h2 D (by omega) fun hp' => hp ?_⟩
  have h3 : (1 : ℝ) / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
  exact (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)).trans hp'

theorem null_fine {Φ : FanSpace T Z} (h : IsFan Φ) (N : ℕ) (ε : ℝ) (m : ℕ) : NullMeasurableSet (Fine Φ N ε m) Φ.law := by
  have := h.2.2.2.1
  have h0 := marks_measurable h []
  refine NullMeasurableSet.inter (NullMeasurableSet.inter (h0 0 measurableSet_Ico).nullMeasurableSet
    (P484.null_all fun j => P484.null_all fun _ => ?_)) (P484.null_all fun D => P484.null_all fun _ => P484.null_all fun _ => ?_)
  · exact (measurableSet_le measurable_const (measurable_fract.comp ((h0 (j + 1)).add (h0 0)))).nullMeasurableSet
  · cases hJ : I01.joinedDisk D.2 with
    | none => simp
    | some J =>
      have hn := null_frames (I := Unit) Φ.law J (fun z => Φ.rooted z []) (rooted_measurable h) (fun _ _ => Metric.closedBall 0 1)
        (fun _ _ => ⟨closedDisc, P484.isCompact_closedDisc.isClosed⟩) (fun _ => measurable_const) (fun _ _ => rfl) (rooted_regular h) ε
        (fun _ _ => True) fun F _ => MeasurableSet.const True
      convert hn using 1
      ext z
      refine exists_congr fun F => ?_
      rw [range_const, Option.some.injEq, eq_comm, and_true]

theorem marks_law {Φ : FanSpace T Z} (h : IsFan Φ) : Φ.law.map (fun z => Φ.marks z []) = numbersLaw := by
  have hu : IsProbabilityMeasure unitLaw := by
    have := h.1.1
    rw [← h.1.2.2.2.2.2.1]; exact (Measure.isProbabilityMeasure_map_iff h.1.2.1.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (unitLaw.map LoopDisk.totalArea) := (Measure.isProbabilityMeasure_map_iff P484.measurable_area.aemeasurable).2 inferInstance
  have h1 := congrArg (Measure.map Prod.snd) (limRead_law h)
  rw [Measure.map_map measurable_snd (limRead_measurable h)] at h1
  refine h1.trans ?_
  change Measure.snd _ = _
  rw [Measure.snd_prod]

theorem ae_unwrapped {Φ : FanSpace T Z} (h : IsFan Φ) (N : ℕ) : ∀ᵐ z ∂Φ.law, ∀ᶠ m in atTop, Unwrapped Φ N m z := by
  have h0 : AEMeasurable (fun z => Φ.marks z []) Φ.law := ((measurable_pi_apply []).comp h.2.2.2.2.2.1).aemeasurable
  have h1 : ∀ᵐ m ∂Φ.law.map (fun z => Φ.marks z []), m 0 ∈ Ico (0 : ℝ) 1 ∧ ∀ j, Int.fract (m (j + 1) + m 0) ≠ 0 := by
    rw [marks_law h]
    exact source_range.and (ae_all_iff.2 no_wrap)
  filter_upwards [ae_of_ae_map h0 h1] with z ⟨hz, hz'⟩
  have h2 : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa only [mul_one_div, mul_zero] using this
  have h3 : ∀ᶠ m : ℕ in atTop, ∀ j ∈ {j | j < N}, 2 / ((m : ℝ) + 1) ≤ Int.fract (Φ.marks z [] (j + 1) + Φ.marks z [] 0) :=
    (eventually_all_finite (finite_lt_nat N)).2 fun j _ =>
      h2.eventually_le_const (lt_of_le_of_ne (Int.fract_nonneg _) (hz' j).symm)
  filter_upwards [h3] with m hm
  exact ⟨hz, hm⟩

theorem ae_fine {Φ : FanSpace T Z} (h : IsFan Φ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᵐ z ∂Φ.law, ∃ m, z ∈ Fine Φ N ε m := by
  have hc := P481.CapSphere_of
  filter_upwards [rooted_regular h, ae_unwrapped h N] with z hz hu
  obtain ⟨η, hη, K, hK⟩ := P482.UnpinchedFrame_of hc _ hz ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  obtain ⟨m, hm, hmn⟩ := (hu.and (eventually_ge_atTop (max K n))).exists
  refine ⟨m, hm, fun D hD hp => ?_⟩
  have hD0 : 0 < D.1 := by omega
  have hp' : D.2 ∉ S09.pinchEvent D.1 η := fun h => hp (by
    change η * D.1 ≤ (S09.maximalPinch D.2 : ℝ) at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
    refine le_trans ?_ hn.le
    have : (n : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hmn
    gcongr)
  obtain ⟨J, hJ, hJ'⟩ := I01.joinedDisk_spec D.2 (hc D hD0).1
  obtain ⟨F, rfl, hF⟩ := hK D (((le_max_left _ _).trans hmn).trans (by omega)) hp' J hJ'
  exact ⟨F, hJ, spatial_zero hc hD0 hz hε F (fun z hz => (P484.side_iff F.place F.seam F.outer z).2 hz) hF⟩

theorem cells_zero (Φ : FanSpace T Z) (z : Z) : Φ.cells 0 z = {Metric.closedBall 0 1} := by
  ext K
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 ha
    exact image_id _
  · rintro rfl
    exact ⟨[], rfl, (image_id _).symm⟩

theorem fan_fst (k : ℕ) : (fanLaw k).map Prod.fst = (finiteLaw k).map Prod.fst := by
  rw [P484.finiteLaw_fst]
  change Measure.fst _ = _
  rw [fanLaw, Measure.fst_prod]

/-- The numbers read by the coupling are those of the chosen cap. -/
theorem same_numbers {Φ : FanSpace T Z} {x : FanInput} {z : Z} {J : I01.JoinedDisk x.1.1 x.1.2} (hJ : I01.joinedDisk x.1.2 = some J)
    (h : (finRead x).2 = (limRead Φ z).2) : SameNumbers J Φ x.2 z := by
  have hk : rootKey x.1 = J.interior.key := by unfold rootKey; rw [hJ]; rfl
  have h1 : ∀ n, x.2 (slotKey (rootKey x.1) n) = Φ.marks z [] n := fun n => congrFun h n
  rw [hk] at h1
  exact ⟨h1 0, fun j => h1 (j + 1)⟩

/-- **T5.** -/
theorem FanStart_of : CriticalFK.S48.FanStart := by
  intro Ω _ _ T Z _ _ Φ h ε hε
  refine ⟨1, one_pos, ?_⟩
  have := h.2.2.2.1
  have hδ : 0 < ε / 3 := by positivity
  let N := ⌈1 / ε⌉₊
  obtain ⟨m, hm⟩ : ∃ m, Φ.law (Fine Φ N ε m)ᶜ ≤ ENNReal.ofReal (ε / 3) := by
    have h3 := tendsto_measure_iInter_atTop (μ := Φ.law) (s := fun m => (Fine Φ N ε m)ᶜ)
      (fun m => (null_fine h N ε m).compl) (fun m m' h => compl_subset_compl.2 (fine_mono Φ N ε h)) ⟨0, measure_ne_top _ _⟩
    have h4 : Φ.law (⋂ m, (Fine Φ N ε m)ᶜ) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (ae_fine h N hε))
      rintro ⟨m, hm⟩
      exact mem_iInter.1 hz m hm
    rw [h4] at h3
    exact (h3.eventually_le_const (ENNReal.ofReal_pos.2 hδ)).exists
  have hlen : ∀ᶠ k : ℕ in atTop, 2 / (k : ℝ) < ε :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_lt_const hε
  filter_upwards [couple_roots h hε hδ, P484.pinch_small (η := 1 / ((m : ℝ) + 1)) (by positivity) hδ, eventually_ge_atTop (m + 1), hlen]
    with k ⟨Q, q1, q2, q3, q4⟩ hp hk hk2 w hw
  have hw' : w = none ↔ Φ.start = none := by
    cases w with
    | none => exact iff_of_true rfl hw
    | some q =>
      obtain ⟨-, -, p, hp, -⟩ := hw
      simp [hp]
  refine ⟨Q, q1, q2, q3, ?_⟩
  let B : Set S08.Filling := {D | ¬ (D.1 = k ∧ D.2 ∉ S09.pinchEvent D.1 (1 / ((m : ℝ) + 1)))}
  have mB : MeasurableSet B := .of_discrete
  have hsub : {q : FanInput × Z | ¬ FanNear Φ w 0 ε q.1 q.2} ⊆ ((fun q => q.1.1) ⁻¹' B ∪ Prod.snd ⁻¹' (Fine Φ N ε m)ᶜ) ∪
      {q | ¬ (|(finRead q.1).1 - (limRead Φ q.2).1| < ε ∧ (finRead q.1).2 = (limRead Φ q.2).2)} := by
    rintro ⟨⟨D, u⟩, z⟩ hz
    by_contra hc
    simp only [mem_union, not_or, mem_preimage, mem_compl_iff, not_not, mem_ofPred_eq, B] at hc
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6, h7⟩ := hc
    have hD : m + 1 ≤ D.1 := hk.trans h3.ge
    obtain ⟨F, hJ, hF⟩ := h5.2 D hD h4
    refine hz ⟨F, hJ, by rw [cells_zero]; exact hF, ?_⟩
    exact callers_root P481.CapSphere_of h.2.2.1 hε F (same_numbers (x := (D, u)) hJ h7) h5.1 hD (by rw [h3]; exact hk2) h6 w hw'
  have e1 : Q ((fun q => q.1.1) ⁻¹' B) ≤ ENNReal.ofReal (ε / 3) := by
    have e : (fun q : FanInput × Z => q.1.1) ⁻¹' B = Prod.fst ⁻¹' (Prod.fst ⁻¹' B : Set FanInput) := rfl
    rw [e, ← Measure.map_apply measurable_fst (measurable_fst mB), q2, ← Measure.map_apply measurable_fst mB, fan_fst,
      Measure.map_apply measurable_fst mB]
    exact hp
  have e2 : Q (Prod.snd ⁻¹' (Fine Φ N ε m)ᶜ) ≤ ENNReal.ofReal (ε / 3) := by
    rw [← Measure.map_apply₀ measurable_snd.aemeasurable (by rw [q3]; exact (null_fine h N ε m).compl), q3]; exact hm
  calc Q {q | ¬ FanNear Φ w 0 ε q.1 q.2} ≤ _ := measure_mono hsub
    _ ≤ (Q _ + Q _) + Q _ := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) + ENNReal.ofReal (ε / 3) := by gcongr
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]; congr 1; ring

end CriticalFK.P655
#print axioms CriticalFK.P655.FanStart_of
