import CriticalFK.P475Cover
import CriticalFK.P465Push
import CriticalFK.P38ConformalCells
import CriticalFK.P38ConformalDomains
import CriticalFK.P201Conn
import CriticalFK.P110Mob

/-! P475, part 20: **random charts.** The image of the disk under a random chart, and the preimage of a random open set, are measurable. The set of
cells of a layer with their labels, and how it moves under a conformal bijection. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S10

/-! ## Measurability -/

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ}

theorem conf_open {g : ℂ → ℂ} (hg : MoT.Conf g dWin dWin) {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ points dWin) : IsOpen (g '' U) :=
  QuantumZipper.CA.isOpen_image_of_injOn dWin.isOpen hg.diff hg.inj hU hUD

/-- The image of the disk. -/
def wimg (g : ℂ → ℂ) : Window := win (g '' points dWin)

theorem wimg_pts {g : ℂ → ℂ} (hg : MoT.Conf g dWin dWin) : points (wimg g) = g '' points dWin :=
  (conf_open hg dWin.isOpen Subset.rfl).interior_eq

theorem wimg_le {g : ℂ → ℂ} (hg : MoT.Conf g dWin dWin) : wimg g ≤ dWin := fun z hz => by
  have h : z ∈ points (wimg g) := hz
  rw [wimg_pts hg] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact hg.maps hw

theorem wimg_bij {g : ℂ → ℂ} (hg : MoT.Conf g dWin dWin) : IsConformalBijection g (points dWin) (points (wimg g)) := by
  rw [wimg_pts hg]; exact ⟨hg.diff, hg.inj.bijOn_image⟩

theorem meas_wimg (hf : ∀ ω, MoT.Conf (f ω) dWin dWin) (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) :
    Measurable fun ω => wimg (f ω) := by
  obtain ⟨h1, h2, h3⟩ := P465.good_one
  have hm1 := P101.mid_norm (1 : ℂ) (-1)
  have hm := P101.mid_im h1 h2 h3
  set M := P110.Mo 1 (P101.mid 1 (-1))
  have hb : BijOn M IGBlueprint.H (points dWin) := by
    have := P110.mo_bij h1 hm1 hm; rw [P131.points_dWin]; exact this
  have hd : ∀ z ∈ IGBlueprint.H, DifferentiableAt ℂ M z := fun z hz => P110.mo_cont hm (le_of_lt (show 0 < z.im from hz))
  have hH : IsOpen IGBlueprint.H := P106.isOpen_H
  have key : ∀ ω, f ω '' points dWin = (f ω ∘ M) '' IGBlueprint.H := fun ω => by rw [image_comp, hb.image_eq]
  have h := P106.measurable_image (f := fun ω => f ω ∘ M)
    (fun ω => (hf ω).diff.continuousOn.comp (fun z hz => (hd z hz).continuousAt.continuousWithinAt) hb.mapsTo)
    (fun ω U hU ho => by
      rw [image_comp]
      refine conf_open (hf ω) ?_ ((image_mono hU).trans hb.mapsTo.image_subset)
      exact QuantumZipper.CA.isOpen_image_of_injOn hH (fun z hz => (hd z hz).differentiableWithinAt) hb.injOn ho hU)
    (fun z hz => mf _ (hb.mapsTo hz))
  unfold wimg
  simp only [key]
  exact h

/-- A compact set is mapped into a random open set. -/
theorem meas_into (hf : ∀ ω, MoT.Conf (f ω) dWin dWin) (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) {O : Ω → Window} (mO : Measurable O)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ points dWin) : MeasurableSet {ω | ∀ z ∈ K, f ω z ∈ O ω} := by
  obtain ⟨T, hTK, hTc, hTd⟩ := TopologicalSpace.IsSeparable.exists_countable_dense_subset (TopologicalSpace.IsSeparable.of_separableSpace K)
  have e : {ω | ∀ z ∈ K, f ω z ∈ O ω} = ⋃ F : Finset ℕ, (⋂ i ∈ F, {ω | closure (P201.bl i : Set ℂ) ⊆ points (O ω)}) ∩
      ⋂ p ∈ T, {ω | f ω p ∈ ⋃ i ∈ F, closure (P201.bl i : Set ℂ)} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      have hc : IsCompact (f ω '' K) := hK.image_of_continuousOn ((hf ω).diff.continuousOn.mono hKD)
      have h1 : ∀ w ∈ f ω '' K, ∃ i, w ∈ P201.bl i ∧ closure (P201.bl i : Set ℂ) ⊆ points (O ω) := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (O ω).isOpen _ (h z hz)
        obtain ⟨i, hi, hi'⟩ := P201.exists_bl Metric.isOpen_ball (Metric.mem_ball_self (x := f ω z) (half_pos hε))
        refine ⟨i, hi, (closure_mono hi').trans (Metric.closure_ball_subset_closedBall.trans ?_)⟩
        exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hb
      choose! i hi1 hi2 using h1
      obtain ⟨t, ht1, ht2⟩ := hc.elim_nhds_subcover (fun w => (P201.bl (i w) : Set ℂ)) fun w hw => (P201.bl (i w)).isOpen.mem_nhds (hi1 w hw)
      refine ⟨t.image i, fun j hj => ?_, fun p hp => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hj
        exact hi2 w (ht1 w hw)
      · obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.1 (ht2 (mem_image_of_mem _ (hTK hp)))
        exact ⟨i w, Finset.mem_image_of_mem _ hw, subset_closure hw'⟩
    · rintro ⟨F, h1, h2⟩ z hz
      have hcl : IsClosed (⋃ i ∈ F, closure (P201.bl i : Set ℂ)) := isClosed_biUnion_finset fun i _ => isClosed_closure
      have h3 : f ω z ∈ closure (f ω '' T) := by
        have hz' : z ∈ closure T := hTd hz
        exact ((hf ω).diff.continuousOn z (hKD hz)).mono (hTK.trans hKD) |>.mem_closure_image hz'
      have h4 : f ω z ∈ ⋃ i ∈ F, closure (P201.bl i : Set ℂ) := by
        refine closure_minimal ?_ hcl h3
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨i, hi, hi'⟩ := h2 p hp
        exact mem_iUnion₂.2 ⟨i, hi, hi'⟩
      obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 h4
      exact h1 i hi hi'
  rw [e]
  refine MeasurableSet.iUnion fun F => (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_).inter
    (MeasurableSet.biInter hTc fun p hp => ?_)
  · exact mO (P201.meas_closed isClosed_closure)
  · exact (mf p (hKD (hTK hp))) (isClosed_biUnion_finset fun i _ => isClosed_closure).measurableSet

/-- The preimage of an open set. -/
def wpre (g : ℂ → ℂ) (O : Window) : Window := win {z | z ∈ points dWin ∧ g z ∈ O}

theorem wpre_pts {g : ℂ → ℂ} (hg : MoT.Conf g dWin dWin) (O : Window) : points (wpre g O) = {z | z ∈ points dWin ∧ g z ∈ O} :=
  (hg.diff.continuousOn.isOpen_inter_preimage dWin.isOpen O.isOpen).interior_eq

theorem meas_wpre (hf : ∀ ω, MoT.Conf (f ω) dWin dWin) (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) {O : Ω → Window} (mO : Measurable O) :
    Measurable fun ω => wpre (f ω) (O ω) := by
  refine P201.meas_win_iff fun n => ?_
  by_cases hn : (P201.bl n : Set ℂ) ⊆ points dWin
  · have e : {ω | (P201.bl n : Set ℂ) ⊆ points (wpre (f ω) (O ω))} =
        ⋂ m : {m : ℕ // closure (P201.bl m : Set ℂ) ⊆ P201.bl n}, {ω | ∀ z ∈ closure (P201.bl m : Set ℂ), f ω z ∈ O ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, wpre_pts (hf ω)]
      constructor
      · exact fun h m hm z hz => (h (hm hz)).2
      · intro h z hz
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (P201.bl n).isOpen z hz
        obtain ⟨i, hi, hi'⟩ := P201.exists_bl Metric.isOpen_ball (Metric.mem_ball_self (x := z) (half_pos hε))
        exact ⟨hn hz, h i ((closure_mono hi').trans (Metric.closure_ball_subset_closedBall.trans
          ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hb))) z (subset_closure hi)⟩
    rw [e]
    refine MeasurableSet.iInter fun m => meas_into hf mf mO ?_ (m.2.trans hn)
    have hb : Bornology.IsBounded (P201.bl m : Set ℂ) := by unfold P201.bl; exact Metric.isBounded_ball
    exact hb.isCompact_closure
  · have e : {ω | (P201.bl n : Set ℂ) ⊆ points (wpre (f ω) (O ω))} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω h => hn fun z hz => ?_
      have := h hz
      rw [wpre_pts (hf ω)] at this
      exact this.1
    rw [e]; exact MeasurableSet.empty

end Meas

end CriticalFK.P475
