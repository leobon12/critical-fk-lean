import CriticalFK.P1872Weyl
import CriticalFK.P1818Disk
import CriticalFK.P430Len
import CriticalFK.P495Charts
import CriticalFK.P569Area

/-! P1872: the length of a loop of the sphere under a small shift of the field. The push forward of the intrinsic boundary measure
to the plane has no atoms, so a shift in a small disk with centre in a compact set changes the length only a little. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open S04 S08 S09 P484 P487

theorem field_refl (s : ST2.State) : P487.fieldAt s (Homeomorph.refl _) = ST2.localField 2 s.1 := by
  have hq : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
  unfold P487.fieldAt; rw [P65.recoordinate_id, hq]

/-- A good reading of a regular field has no atoms. -/
theorem reading_ok {d : DiskState} (h : GoodReading d.1) (N : P291.Nice (P639.hf d)) : unitChart d.1 ∈ P430.okDisk := by
  refine ⟨h.1, fun z => ?_⟩
  rw [h.2, diskChartBoundary, P1818.hf_eq', Measure.map_apply P88.measurable_circleMap (measurableSet_singleton z)]
  have hs : (fun x : ℝ => S04.cayley x) ⁻¹' {z} ⊆ {P99.line z} := fun x hx => by
    have hx : S04.cayley x = z := hx
    rw [mem_singleton_iff, ← hx, P430.line_cayley]
  refine measure_mono_null hs ?_
  simp only [halfLength, boundaryInitial, ite_true, Measure.smul_apply]
  rw [show S04.boundaryCritical hWin {0}ᶜ (P639.hf d) {P99.line z} = 0 from N.atom _, smul_zero]

/-- A chart of the bounded side of a loop, with its boundary values. -/
structure Chart (s : ST2.State) (η : ST3.Loop) (ρ : ℂ → ℂ) (E : ℂ → ST3.Sphere) : Prop where
  conf : Conf ρ dWin ⊤
  cont : ContinuousOn E (Metric.closedBall 0 1)
  inj : InjOn E (Metric.closedBall 0 1)
  inner : ∀ z ∈ Metric.ball (0:ℂ) 1, E z = pt (ρ z)
  image : (fun z => pt (ρ z)) '' Metric.ball 0 1 = sideDomain η false
  ok : chg 2 dWin ρ (ST2.localField 2 s.1) ∈ P430.okDisk

theorem side_finite {η : ST3.Loop} (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) :
    (OnePoint.infty : ST3.Sphere) ∉ sideDomain η false := fun h => by
  have h1 : (OnePoint.infty : ST3.Sphere) ∈ (η.trace ∪ connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere))ᶜ := h
  exact h1 (Or.inr (mem_connectedComponentIn hi))

theorem chart_of_cut {s : ST2.State} {η : ST3.Loop} (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) {b : Bool} {d : DiskState}
    {e : SphereClosureMap} (h : InteriorCut 2 (s,η,b) false d e) (he : Function.Injective e) (hg : GoodReading d.1)
    (N : P291.Nice (P639.hf d)) : ∃ (ρ : ℂ → ℂ) (E : ℂ → ST3.Sphere), Chart s η ρ E := by
  have hcut := h
  obtain ⟨M, φ, hM, hd, hinj, him, hE, hf, -⟩ := h
  have hfin : ∀ z ∈ Metric.ball (0:ℂ) 1, M (pt (φ z)) ≠ OnePoint.infty := fun z hz h0 =>
    side_finite hi (h0 ▸ him ▸ ⟨z, hz, rfl⟩)
  let W : Window := ⟨φ '' Metric.ball 0 1, P189.image_open hd hinj⟩
  have cφW : Conf φ dWin W := ⟨by rwa [P189.points_disk], by rwa [P189.points_disk],
    fun z hz => ⟨z, by rwa [P189.points_disk] at hz, rfl⟩⟩
  have hpt : ∀ z ∈ Metric.ball (0:ℂ) 1, pt (P46.planeMap M (φ z)) = M (pt (φ z)) := fun z hz => by
    unfold P46.planeMap
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
    rw [← hw]; rfl
  have cM : Conf (P46.planeMap M) W ⊤ := P46.planeMap_conf M hM fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨_, trivial, hpt w hw⟩
  have cρ : Conf (P46.planeMap M ∘ φ) dWin ⊤ := cM.comp cφW
  have hρi : (fun z => pt ((P46.planeMap M ∘ φ) z)) '' Metric.ball 0 1 = sideDomain η false := by
    rw [← him]; exact image_congr hpt
  refine ⟨P46.planeMap M ∘ φ, closureExtension e, cρ, P495.closureExtension_continuous e, P495.closureExtension_injective he,
    fun z hz => (hE z hz).trans (hpt z hz).symm, hρi, ?_⟩
  have hD := P189.points_disk
  obtain ⟨a, ha⟩ := chart_automorphism s (M := M) (M' := Homeomorph.refl _) (φ := φ) (φ' := P46.planeMap M ∘ φ) hM hd hinj
    P46.isMobius_id (by have := cρ.diff; rwa [hD] at this) (by have := cρ.inj; rwa [hD] at this) (him.trans hρi.symm)
  have hu : unitChart d.1 = chg 2 dWin φ (P487.fieldAt s M) := by rw [hf]; exact P189.unitChart_chg (conf_top hd hinj) _
  have h1 := reading_ok hg N
  rw [hu, ha, P430.ok_iff, field_refl] at h1
  exact h1

theorem chart_exists {s : ST2.State} {η : ST3.Loop} (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) (h : P1818.Cuts (s,η)) :
    ∃ (ρ : ℂ → ℂ) (E : ℂ → ST3.Sphere), Chart s η ρ E := by
  obtain ⟨b, p, e, ⟨-, -, -, -, -, a2, a3, i1, i2, -⟩, g, n1, n2⟩ := h
  cases b
  · exact chart_of_cut hi a2 i1 g.1 n1
  · exact chart_of_cut hi a3 i2 g.2 n2

/-- The length of a cut loop is read in every chart of its bounded side. -/
theorem length_chart {s s' : ST2.State} {η : ST3.Loop} (h : P1818.Cuts (s',η)) {ρ : ℂ → ℂ} {E : ℂ → ST3.Sphere}
    (H : Chart s η ρ E) : 0 < intrinsicLength s' η ∧ intrinsicLength s' η = mass (chg 2 dWin ρ (ST2.localField 2 s'.1)) := by
  obtain ⟨b, p, e, h1, h2, -, -⟩ := h
  rw [P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ h1 h2]
  refine ⟨h1.1, ?_⟩
  obtain ⟨M, φ, a1, a2, a3, a4, a5⟩ := pair_side h1 h2 false
  have hD := P189.points_disk
  rw [← a5, ← field_refl]
  exact mass_chart s' a1 a2 a3 P46.isMobius_id (by have := H.conf.diff; rwa [hD] at this)
    (by have := H.conf.inj; rwa [hD] at this) (a4.trans H.image.symm)

/-- A function with compact support, seen as a function on the sphere. -/
def up (f : ℂ → ℝ) (x : ST3.Sphere) : ℝ := x.elim 0 f

theorem up_continuous {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (up f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 (tendsto_const_nhds.congr' ?_)
    have h1 : (tsupport f)ᶜ ∈ coclosedCompact ℂ := hc.compl_mem_coclosedCompact_of_isClosed (isClosed_tsupport f)
    filter_upwards [h1] with z hz
    exact (image_eq_zero_of_notMem_tsupport hz).symm
  | coe z => exact OnePoint.continuousAt_coe.2 hf.continuousAt

theorem up_pt (f : ℂ → ℝ) (z : ℂ) : up f (pt z) = f z := rfl

/-- **Lengths are stable.** -/
theorem length_near {s : ST2.State} {η : ST3.Loop} (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) (h : P1818.Cuts (s,η)) (t : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : ℂ → ℝ) (c : ℂ) (s' : ST2.State) (t' : ℝ), Continuous f → HasCompactSupport f → (∀ z, |f z| ≤ M) →
      c ∈ K → (∀ z ∉ Metric.closedBall c r, f z = 0) → P1818.Cuts (s',η) →
      shift (ST2.localField 2 s'.1) t' = shift (ST2.localField 2 s.1) t + regular ⊤ f →
      |Real.exp t' * intrinsicLength s' η - Real.exp t * intrinsicLength s η| ≤ ε := by
  obtain ⟨ρ, E, H⟩ := chart_exists hi h
  set u := chg 2 dWin ρ (ST2.localField 2 s.1) with hu
  have hgood := (good_shift H.ok.1 t)
  have : IsFiniteMeasure (intrinsicDiskBoundary 2 u) := H.ok.1.2.1
  let B : Set ℂ := Metric.closedBall 0 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let G : ℂ → ℂ := B.piecewise (fun z => P48.finiteCoordinate (E z)) fun _ => 0
  have hG : Measurable G := by
    have h1 : Measurable (B.piecewise E fun _ => OnePoint.infty) := H.cont.measurable_piecewise continuousOn_const hB
    have h2 : G = fun z => P48.finiteCoordinate (B.piecewise E (fun _ => OnePoint.infty) z) := by
      funext z
      by_cases hz : z ∈ B
      · simp only [G, piecewise_eq_of_mem _ _ _ hz]
      · simp only [G, piecewise_eq_of_notMem _ _ _ hz]; rfl
    rw [h2]; exact P48.measurable_finiteCoordinate.comp h1
  let ν : Measure ℂ := ((intrinsicDiskBoundary 2 u).restrict B).map G
  have hν : ∀ z, ν {z} = 0 := fun z => by
    rw [Measure.map_apply hG (measurableSet_singleton z), Measure.restrict_apply (hG (measurableSet_singleton z))]
    have key : ∀ x : ST3.Sphere, intrinsicDiskBoundary 2 u (B ∩ E ⁻¹' {x}) = 0 := fun x => by
      have hs : (B ∩ E ⁻¹' {x}).Subsingleton := fun a ha b hb => H.inj ha.1 hb.1 (Eq.trans ha.2 (Eq.symm hb.2))
      rcases hs.eq_empty_or_singleton with h0 | ⟨a, h0⟩
      · rw [h0, measure_empty]
      · rw [h0]; exact H.ok.2 a
    refine measure_mono_null (t := (B ∩ E ⁻¹' {pt z}) ∪ (B ∩ E ⁻¹' {OnePoint.infty})) (fun w hw => ?_)
      (measure_union_null (key _) (key _))
    have hw1 : P48.finiteCoordinate (E w) = z := by
      have : G w = z := hw.1
      simpa only [G, piecewise_eq_of_mem _ _ _ hw.2] using this
    by_cases h0 : E w = OnePoint.infty
    · exact Or.inr ⟨hw.2, h0⟩
    · left
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 h0
      refine ⟨hw.2, ?_⟩
      rw [← hy] at hw1
      have : y = z := hw1
      rw [mem_preimage, mem_singleton_iff, ← hy, this]; rfl
  set C : ℝ := Real.exp M * Real.exp t with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨r, hr, hsmall⟩ := P569.small_balls hν hK (ε := ENNReal.ofReal (ε / C)) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨r, hr, fun f c s' t' hf hfc hfM hcK hf0 hcut heq => ?_⟩
  have hv : ContinuousOn (fun z => up f (E z)) (Metric.closedBall 0 1) := (up_continuous hf hfc).comp_continuousOn H.cont
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hvM : ∀ z, |up f (E z)| ≤ M := fun z => by
    generalize E z = x
    induction x using OnePoint.rec with
    | infty => simpa [up] using hM0
    | coe y => exact hfM y
  let A : Set ℂ := B ∩ G ⁻¹' Metric.closedBall c r
  have hA : MeasurableSet A := hB.inter (hG Metric.isClosed_closedBall.measurableSet)
  have hA0 : ∀ z ∈ Metric.closedBall (0:ℂ) 1, z ∉ A → up f (E z) = 0 := fun z hz hzA => by
    have h1 : G z = P48.finiteCoordinate (E z) := piecewise_eq_of_mem _ _ _ hz
    by_cases h0 : E z = OnePoint.infty
    · rw [h0]; rfl
    · obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 h0
      rw [← hy] at h1 ⊢
      refine hf0 y fun hyc => hzA ⟨hz, ?_⟩
      rw [mem_preimage, h1]; exact hyc
  have hAs : intrinsicDiskBoundary 2 u A ≤ ENNReal.ofReal (ε / C) := by
    refine le_trans (le_of_eq ?_) (hsmall c hcK)
    rw [Measure.map_apply hG Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_apply (hG Metric.isClosed_closedBall.measurableSet), inter_comm]
  have e1 : Real.exp t * intrinsicLength s η = mass (shift u t) := by rw [mass_shift, (length_chart h H).2]
  have e2 : Real.exp t' * intrinsicLength s' η = mass (shift u t + regular dWin fun z => up f (E z)) := by
    rw [(length_chart hcut H).2, ← mass_shift, ← P65.chg_shift 2 H.conf, heq, S03S2.chg_add 2 H.conf _ hf.continuousOn,
      P65.chg_shift 2 H.conf]
    congr 2
    refine S03S2.reg_congr fun z hz => ?_
    rw [P189.points_disk] at hz
    rw [H.inner z hz, up_pt]
  rw [e1, e2]
  refine (mass_near hgood.1 hv hvM hA hA0).trans ?_
  rw [hgood.2, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le, ← mul_assoc, ← hC]
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAs
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  calc C * _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left h3 hC0.le
    _ = ε := mul_div_cancel₀ _ hC0.ne'

end CriticalFK.P1872
#print axioms CriticalFK.P1872.length_near
