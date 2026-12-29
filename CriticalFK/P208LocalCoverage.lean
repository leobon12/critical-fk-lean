import CriticalFK.P208Contained
import CriticalFK.P208Basis
import CriticalFK.P208LocalGerms

noncomputable section
open MeasureTheory ProbabilityTheory Set Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- A countable ball basis detects every wall point in the observation window.
The alternative retains a common directed arc unless the complete wall was
already transferred by the full-loop intensity. -/
theorem local_match_of_counts {p q : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem q T) (U : Window)
    (hwhole : ∀ W, Occurs S W → W.loop.trace ⊆ onSphere U →
      ∃ V, Occurs T V ∧ SameWall W V)
    (harc : ∀ b : BallCode, ∀ a : ArcData, a.arc.trace ⊆ onSphere U →
      CountedArc (codedBall b) S a → CountedArc (codedBall b) T a)
    {W : Wall} (hW : Occurs S W) {z : Sph} (hz : z ∈ W.loop.trace ∩ onSphere U) :
    ∃ V, Occurs T V ∧ z ∈ V.loop.trace ∧ W.level = V.level ∧
      (SameWall W V ∨ ∃ b : BallCode, ∃ a : Curve,
        ProperArc (codedBall b) W a ∧ ProperArc (codedBall b) V a ∧
        z ∈ a.openTrace ∧ a.trace ⊆ onSphere U) := by
  by_cases hWU : W.loop.trace ⊆ onSphere U
  · obtain ⟨V, hV, he⟩ := hwhole W hW hWU
    exact ⟨V, hV, he.1 ▸ hz.1, he.2.2, Or.inl he⟩
  · obtain ⟨w, hw, hwe⟩ := hz.2
    obtain ⟨b, hzb, hbU⟩ := codedBall_basis
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen) (hwe ▸ hz.2)
    have hmiss : ¬ W.loop.trace ⊆ closure (onSphere (codedBall b)) :=
      fun h => hWU (h.trans hbU)
    obtain ⟨a, ha, hza⟩ := properArc_at (hS.1 W hW).1 (codedBall b)
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (codedBall b).isOpen)
      ⟨hz.1, hwe ▸ hzb⟩ hmiss
    have haU := (properArc_in_closure ha).trans hbU
    obtain ⟨V, hV, haV, hl⟩ := harc b ⟨a, W.level⟩ haU ⟨W, hW, ha, rfl⟩
    refine ⟨V, hV, ?_, hl, Or.inr ⟨b, a, ha, haV, hza, haU⟩⟩
    exact directedOn_trace (hT.1 V hV).1 haV.2.2.1
      ((image_mono Ioo_subset_Icc_self) hza)

/-- Local Campbell identities transfer every point and its level. This
also records the shared directed component needed for physical side germs. -/
theorem resampled_local_match_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (U : Window) {J : ℕ → Ω → AuxiliaryField} (hJ : CountableExtensions P U J) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ p : Bool, ∀ W,
      Occurs (walls p (J m ω)) W → ∀ z ∈ W.loop.trace ∩ onSphere U,
      ∃ V, Occurs (walls p (J n ω)) V ∧ z ∈ V.loop.trace ∧ W.level = V.level ∧
        (SameWall W V ∨ ∃ b : BallCode, ∃ a : Curve,
          ProperArc (codedBall b) W a ∧ ProperArc (codedBall b) V a ∧
          z ∈ a.openTrace ∧ a.trace ⊆ onSphere U) := by
  have hvalid : ∀ᵐ ω ∂P, ∀ p : Bool, ∀ n : ℕ, ValidSystem p (walls p (J n ω)) := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro n
    have h := (hh p).1.2.2
    rw [← (hJ.1 n).2] at h
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable h
  have hwhole : ∀ᵐ ω ∂P, ∀ p : Bool, ∀ m n : ℕ, ∀ W,
      Occurs (walls p (J m ω)) W → W.loop.trace ⊆ onSphere U →
      ∃ V, Occurs (walls p (J n ω)) V ∧ SameWall W V :=
    ae_all_iff.mpr (fun p => resampled_containedWalls_of hb hh hl U hJ p)
  have harc : ∀ᵐ ω ∂P, ∀ p : Bool, ∀ b : BallCode, ∀ m n : ℕ,
      ∀ a : ArcData, a.arc.trace ⊆ onSphere U →
        (CountedArc (codedBall b) (walls p (J m ω)) a ↔
          CountedArc (codedBall b) (walls p (J n ω)) a) := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro b
    exact resampled_countedArcs_of hb hh hl U (codedBall b) (codedBall_coordinate b) hJ p
  filter_upwards [hvalid, hwhole, harc] with ω hv hw ha
  intro m n p W hW z hz
  exact local_match_of_counts (hv p m) (hv p n) U (hw p m n)
    (fun b a hU => (ha p b m n a hU).mp) hW hz

/-- All curves supported locally on a wall transfer to one wall with the
same level. Countable disjointness prevents a curve from switching parents. -/
theorem resampled_tracePortions_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (U : Window) {J : ℕ → Ω → AuxiliaryField} (hJ : CountableExtensions P U J) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ p : Bool, ∀ W,
      Occurs (walls p (J m ω)) W → ∀ a : Curve,
      a.openTrace ⊆ onSphere U → a.trace ⊆ W.loop.trace →
      ∃ V, Occurs (walls p (J n ω)) V ∧ a.trace ⊆ V.loop.trace ∧ W.level = V.level := by
  have hvalid : ∀ᵐ ω ∂P, ∀ p : Bool, ∀ n : ℕ, ValidSystem p (walls p (J n ω)) := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro n
    have h := (hh p).1.2.2
    rw [← (hJ.1 n).2] at h
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable h
  filter_upwards [hvalid, resampled_local_match_of hb hh hl U hJ] with ω hv hm
  intro m n p W hW a haU haW
  have hopen : a.openTrace ⊆ W.loop.trace := (image_mono Ioo_subset_Icc_self).trans haW
  obtain ⟨V, hV, haV⟩ := curve_in_one_wall (hv p n) a (fun z hz => by
    obtain ⟨V, hV, hzV, -⟩ := hm m n p W hW z ⟨hopen hz, haU hz⟩
    exact ⟨V, hV, hzV⟩)
  have hmid : a.run (1 / 2) ∈ a.openTrace := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨V', hV', hzV', he, -⟩ := hm m n p W hW _ ⟨hopen hmid, haU hmid⟩
  have heV := wall_eq_of_common_point (hv p n) hV' hV hzV'
    (haV ((image_mono Ioo_subset_Icc_self) hmid))
  exact ⟨V, hV, haV, he.trans (congrArg Wall.level heV)⟩

end CriticalFK.P208
