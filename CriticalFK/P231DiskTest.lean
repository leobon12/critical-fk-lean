import CriticalFK.P231Intrinsic
import CriticalFK.P228Circle
import CriticalFK.P101DiskLaw

/-! P231: the regularity of a rooted disk which the comparison of two charts uses: intrinsic boundary measure, root on the circle, boundary
measure diffuse with full support. It is a measurable root-invariant test, and it holds almost surely for the critical disk of any length. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open IGBlueprint (dWin points)
open S04 (DiskAut autMap CircleLength)

/-- A regular rooted disk. -/
structure RootOK (d : S05.D) : Prop where
  intr : Intr d.1
  root : ‖d.2‖ = 1
  mass : 0 < (d.1.2.2 : Measure ℂ) univ
  circle : P228.CircleGood (d.1.2.2 : Measure ℂ)

theorem RootOK.len {d : S05.D} (h : RootOK d) : ∃ s, 0 < s ∧ CircleLength (d.1.2.2 : Measure ℂ) s :=
  ⟨_, ENNReal.toReal_pos h.mass.ne' (measure_ne_top _ _), h.circle.length⟩

theorem measurableSet_rootOK : MeasurableSet {d : S05.D | RootOK d} := by
  have m1 : Measurable fun d : S05.D => d.1.2.2 := measurable_fst.snd.snd
  have e : {d : S05.D | RootOK d} = {d | Intr d.1} ∩ ({d | ‖d.2‖ = 1} ∩ ({d | 0 < (d.1.2.2 : Measure ℂ) univ} ∩
      {d | P228.CircleGood (d.1.2.2 : Measure ℂ)})) := by
    ext d; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [e]
  exact (measurable_fst measurableSet_intr).inter ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter
    ((measurableSet_lt measurable_const (P91.measurable_mass.comp m1)).inter (m1 P228.measurableSet_circleGood)))

/-- One direction of the invariance. -/
theorem RootOK.move {d d' : S05.D} (h : RootOK d') {θ : DiskAut} (hi : Intr d.1) (hr : d.2 = autMap θ d'.2)
    (hb : (d.1.2.2 : Measure ℂ) = (d'.1.2.2 : Measure ℂ).map (autMap θ)) : RootOK d := by
  refine ⟨hi, hr ▸ P88.autMap_circle θ h.root, ?_, hb ▸ h.circle.map_aut θ⟩
  rw [hb, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]; exact h.mass

theorem back_measure {D D' : S04.DiskState} (hs : (D'.2.2 : Measure ℂ) S04.boundaryCircleᶜ = 0) {θ : DiskAut}
    (hb : (D.2.2 : Measure ℂ) = (D'.2.2 : Measure ℂ).map (autMap θ)) :
    (D'.2.2 : Measure ℂ) = (D.2.2 : Measure ℂ).map (autMap (P88.autI θ)) := by
  have hae : ∀ᵐ z ∂(D'.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by rw [ae_iff]; exact hs
  rw [hb, Measure.map_map (P88.measurable_autMap _) (P88.measurable_autMap θ)]
  symm
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact hae.mono fun z hz => P88.autI_autMap θ (le_of_eq (show ‖z‖ = 1 from hz))

theorem rootOK_iff {d d' : S05.D} {f : ℂ → ℂ} (hd : DiskDataSupported d.1) (hd' : DiskDataSupported d'.1)
    (hf : ConfOnto f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1))
    (hr : rootSurface 2 d' = (rootSurface 2 d).pull 2 dWin f)
    (hb : (d.1.2.2 : Measure ℂ) = (d'.1.2.2 : Measure ℂ).map f) : RootOK d ↔ RootOK d' := by
  obtain ⟨θ, hθ⟩ := P104.exists_aut hf hc
  have h := hr; unfold rootSurface Srf.pull at h
  injection h with _ h2 h3
  have hm : IGBlueprint.dWin = IGBlueprint.dWin := rfl
  have hk := congrFun h3 0
  have hi := intr_iff hd hd' hf hc h2 hb
  have hae : ∀ᵐ z ∂(d'.1.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by rw [ae_iff]; exact hd'.2
  have hb1 : (d.1.2.2 : Measure ℂ) = (d'.1.2.2 : Measure ℂ).map (autMap θ) := by
    rw [hb]
    exact Measure.map_congr (hae.mono fun z hz => hθ (mem_closedBall_zero_iff.2 (le_of_eq (show ‖z‖ = 1 from hz))))
  constructor
  · intro H
    obtain ⟨n1, n2⟩ := P104.mark_map hf hc hk (.inl H.root.le)
    rw [hθ (mem_closedBall_zero_iff.2 n1)] at n2
    exact H.move (θ := P88.autI θ) (hi.1 H.intr) (by rw [n2, P88.autI_autMap θ n1]) (back_measure hd'.2 hb1)
  · intro H
    obtain ⟨n1, n2⟩ := P104.mark_map hf hc hk (.inr H.root.le)
    rw [hθ (mem_closedBall_zero_iff.2 n1)] at n2
    exact H.move (hi.2 H.intr) n2 hb1

/-- The test. -/
def okTest (d : S05.D) : ℝ≥0∞ := if RootOK d then 0 else 1

theorem measurable_okTest : Measurable okTest := Measurable.ite measurableSet_rootOK measurable_const measurable_const
theorem okTest_le (d : S05.D) : okTest d ≤ 1 := by unfold okTest; split_ifs <;> simp
theorem okTest_zero {d : S05.D} : okTest d = 0 ↔ RootOK d := by unfold okTest; split_ifs with h <;> simp [h]
theorem okTest_invariant : RootInvariant 2 okTest := by
  intro d d' f hd hd' hf hc hr _ hb
  unfold okTest
  rw [propext (rootOK_iff hd hd' hf hc hr hb)]

theorem ae_K (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {l : ℝ} (hl : 0 < l) : ∀ᵐ d ∂S05.K 2 l, RootOK d := by
  have hg := P101.disk_good hL (γ := 2) (Or.inr rfl) hl
  have h1 := P91.sampled_good (γ := 2) hl hg
  have h2 : ∀ᵐ p ∂S04.sampledRootLaw 2 l, Intr p.1 := by
    have h3 : ∀ᵐ d ∂S04.diskLaw 2 l, Intr d := ae_intr hL hI hl
    rw [P91.sampled_eq]
    exact P91.ae_graph (P91.lenOf id measurable_id) (p := fun p : S05.D => Intr p.1) (measurable_fst measurableSet_intr)
      (h3.mono fun d hd => ae_of_all _ fun _ => hd)
  filter_upwards [h1, h2] with p a b
  exact ⟨b, a.2, by rw [a.1.2.1]; exact ENNReal.ofReal_pos.2 hl, P228.circleGood_of_length a.1⟩

theorem okTest_K (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {l : ℝ} (hl : 0 < l) : ∫⁻ d, okTest d ∂S05.K 2 l = 0 := by
  rw [lintegral_eq_zero_iff measurable_okTest]
  exact (ae_K hL hI hl).mono fun d hd => okTest_zero.2 hd

theorem markTest_J (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∫⁻ d, markTest d ∂S05.J 2 z = 0 := by
  have hl : 0 < S05.total z := add_pos hz.1 hz.2
  rw [lintegral_eq_zero_iff measurable_markTest]
  have h1 := ae_K hL hI hl
  have h2 : (S05.J 2 z).map Prod.fst = S05.K 2 (S05.total z) := P91.prescribed_fst _
  rw [← h2] at h1
  exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun d hd => markTest_zero.2 hd.intr

end CriticalFK.P231
