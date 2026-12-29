import CriticalFK.P1856Defs
import CriticalFK.P1314Walk
import CriticalFK.P1830Near
import CriticalFK.P543Borel
import CriticalFK.P556Moved
import CriticalFK.P595Scheme

/-! P1856: the costs of a scene of a `Case` against the costs of the surface, for tests moved by w ↦ z + a w. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01 P705

/-- The unit in which a cost is divided. -/
def unitOf (T : CostUnits) (l : ℕ) (e : Bool) (j : ℕ) : ℝ := if e then T.length l j else T.passage l j

namespace Case
variable (C : Case)

theorem move_pt (w : ℂ) : C.move (pt w) = pt (C.z + C.a * w) := by rw [C.move_eq]; rfl

/-- The chart of the scene, read from the uniformized sphere. -/
theorem coordinate_symm (j : ℕ) (s : C.Ω × MosaicMarks) (y : ST1.Sphere) :
    (C.scene j s).real.coordinate.symm y = C.move.symm (surfaceMap C.g C.x s.1 j y) := by
  have hr : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z, f z = ST4.uniformization
      (ST1.representative (C.scene j s).real.sample.2.1.1.1).1 (C.scene j s).real.sample.2.1.1.2
        ((C.scene j s).real.placement.symm z) := by
    refine ⟨(C.move.trans (gaugeMap C.g (C.x.sphere s.1).1).symm).trans (primaryCoordinate C.x.primary s.1 j), fun z => ?_⟩
    simp only [Homeomorph.trans_apply, P1830.coordinate_eq]
    rfl
  have hc : ∀ z, (C.scene j s).real.coordinate z = primaryCoordinate C.x.primary s.1 j
      ((gaugeMap C.g (C.x.sphere s.1).1).symm (C.move z)) := by
    intro z
    rw [ChartRealization.coordinate, dite_eq_left hr, hr.choose_spec z, P1830.coordinate_eq]
    rfl
  rw [Homeomorph.symm_apply_eq, hc]
  have hg : surfaceMap C.g C.x s.1 j y = gaugeMap C.g (C.x.sphere s.1).1 ((primaryCoordinate C.x.primary s.1 j).symm y) := by
    simp only [surfaceMap, stageMap, ite_eq_right C.spatial]; rfl
  simp [hg]

/-- A walk of the map in the chart g is the walk of the scene, moved. -/
theorem walk_point (j : ℕ) (s : C.Ω × MosaicMarks) (w : WalkCode) (t : ℝ) :
    surfaceMap C.g C.x s.1 j (walkPoint (surfaceStage C.x s.1 j).2 w t) =
      C.move ((C.scene j s).real.placement (walkSpherePoint (C.scene j s).real.sample.2.1 w t)) := by
  have h1 : (primaryCoordinate C.x.primary s.1 j).symm (walkPoint (surfaceStage C.x s.1 j).2 w t) =
      C.x.primary.placement s.1 j (walkSpherePoint (C.x.primary.finite j s.1).2.1 w t) := by
    rw [Homeomorph.symm_apply_eq, P1830.coordinate_eq, Homeomorph.symm_apply_apply, P1314.walk_lift]
    exact P502.walkPoint_eq _ _ _
  have hg (y : ST1.Sphere) : surfaceMap C.g C.x s.1 j y =
      gaugeMap C.g (C.x.sphere s.1).1 ((primaryCoordinate C.x.primary s.1 j).symm y) := by
    simp only [surfaceMap, stageMap, ite_eq_right C.spatial]; rfl
  rw [hg, h1]
  exact (C.move.apply_symm_apply _).symm

end Case

theorem cost_walk (S : Scene) (q k : ℕ) : S.cost false q k =
    ⨅ w : {w : WalkCode // w.Valid S.real.sample.2.1 ∧
      (tests q k).Reads (fun s => S.real.placement (walkSpherePoint S.real.sample.2.1 w s))}, (w.val.steps.length : ℝ≥0∞) := by
  have h1 : (Nat.pair q (Nat.pair k 0)).unpair.1 = q := by simp
  have h2 : (Nat.pair q (Nat.pair k 0)).unpair.2.unpair.1 = k := by simp
  have h3 : (Nat.pair q (Nat.pair k 0)).unpair.2.unpair.2 = 0 := by simp
  unfold Scene.cost buffered
  simp only [Bool.false_eq_true, ite_false, h3, subset_univ, ite_true]
  exact Equiv.iInf_congr (Equiv.subtypeEquivRight fun w => by
    simp only [Bool.false_eq_true, ite_false, h1, h2]) fun w => rfl

theorem iInf_walk {V p p' : WalkCode → Prop} (h : ∀ w, p w → p' w) :
    ⨅ w : {w : WalkCode // V w ∧ p' w}, (w.val.steps.length : ℝ≥0∞) ≤ ⨅ w : {w : WalkCode // V w ∧ p w}, (w.val.steps.length : ℝ≥0∞) :=
  le_iInf fun w => iInf_le_of_le ⟨w.1, w.2.1, h _ w.2.2⟩ le_rfl

theorem cost_length (S : Scene) (q k : ℕ) : S.cost true q k = S15.extremalLength S15.roundArea
    {γ | (tests q k).Accepts (S12.curveRead ((⟨S.real.coordinate.symm, S.real.coordinate.symm.continuous⟩ :
      C(ST1.Sphere,ST1.Sphere)).comp γ))} := by
  simp [Scene.cost, buffered]

theorem reads_through (A : ST1.Sphere ≃ₜ ST1.Sphere) {q k q' k' : ℕ}
    (h : P704.Fits A (testCode q) (slack k) (testCode q') (slack k')) {p : ℝ → ST1.Sphere} (hp : (tests q k).Reads p) :
    (tests q' k').Reads fun t => A (p t) := P704.fits_reads A h hp

theorem accepts_through {A : ST1.Sphere → ST1.Sphere} {q k q' k' : ℕ}
    (h : P704.Fits A (testCode q) (slack k) (testCode q') (slack k')) {p : ℝ → ST1.Sphere} (hp : (tests q k).Accepts p) :
    (tests q' k').Accepts fun t => A (p t) := P704.fits_accepts h hp

theorem curve_read (f : C(ST1.Sphere,ST1.Sphere)) (γ : S15.Curve ST1.Sphere) (t : ℝ) :
    S12.curveRead (f.comp γ) t = f (S12.curveRead γ t) := by
  unfold S12.curveRead; split_ifs <;> rfl

theorem length_mono {Γ Γ' : Set (S15.Curve ST1.Sphere)} (h : Γ ⊆ Γ') :
    S15.extremalLength S15.roundArea Γ' ≤ S15.extremalLength S15.roundArea Γ := by
  unfold S15.extremalLength
  refine iSup₂_mono fun ρ _ => ENNReal.div_le_div_right (pow_le_pow_left' ?_ 2) _
  exact biInf_mono h

namespace Case
variable (C : Case)

theorem value_walk (j : ℕ) (s : C.Ω × MosaicMarks) (l q k : ℕ) (hT : 0 < C.T.passage l j) :
    (surfaceValues C.g C.x C.T j s.1 l q k).1 =
      (⨅ w : {w : WalkCode // w.Valid (C.scene j s).real.sample.2.1 ∧ (tests q k).Reads fun t => C.move
        ((C.scene j s).real.placement (walkSpherePoint (C.scene j s).real.sample.2.1 w t))}, (w.val.steps.length : ℝ≥0∞)) /
          ENNReal.ofReal (C.T.passage l j) := by
  have h0 : (ENNReal.ofReal (C.T.passage l j))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hT).ne'
  have h1 : (ENNReal.ofReal (C.T.passage l j))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [div_eq_mul_inv, ENNReal.iInf_mul_of_ne h1 h0]
  have h2 (w : WalkCode) : ENNReal.ofReal ((w.steps.length : ℝ) / C.T.passage l j) =
      (w.steps.length : ℝ≥0∞) * (ENNReal.ofReal (C.T.passage l j))⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_natCast, div_eq_mul_inv]
  simp only [surfaceValues, valuesOf, S12.ObservationArray.value, placedPassage, h2]
  refine le_antisymm (le_iInf fun w => ?_) (le_iInf fun w => ?_)
  · exact iInf_le_of_le ⟨w.1, w.2.1, by simp only [C.walk_point]; exact w.2.2⟩ le_rfl
  · exact iInf_le_of_le ⟨w.1, w.2.1, by have := w.2.2; simp only [C.walk_point] at this; exact this⟩ le_rfl

theorem value_length (j : ℕ) (s : C.Ω × MosaicMarks) (l q k : ℕ) (hT : 0 < C.T.length l j) :
    (surfaceValues C.g C.x C.T j s.1 l q k).2 = S15.extremalLength S15.roundArea
      {γ | (tests q k).Accepts fun t => C.move ((C.scene j s).real.coordinate.symm (S12.curveRead γ t))} /
        ENNReal.ofReal (C.T.length l j) := by
  rw [← P543.extremalLength_smul (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top]
  have h : ∀ γ : S15.Curve ST1.Sphere, S12.curveRead ((surfaceMap C.g C.x s.1 j).comp γ) =
      fun t => C.move ((C.scene j s).real.coordinate.symm (S12.curveRead γ t)) := fun γ => by
    funext t
    rw [curve_read, C.coordinate_symm, Homeomorph.apply_symm_apply]
  simp only [surfaceValues, valuesOf, S12.VariationalArray.value, placedLength, h]

theorem positive : C.T.Positive := C.blocks.2.1

theorem unit_pos (l j : ℕ) (e : Bool) : 0 < unitOf C.T l e j := by
  cases e
  · exact (C.positive l j).1
  · exact (C.positive l j).2

/-- If the move takes the test q' back into q, then the scene pays at most the price of q'. -/
theorem cost_from {j : ℕ} {s : C.Ω × MosaicMarks} {l q k q' k' : ℕ} (e : Bool)
    (h : P704.Fits C.move.symm (testCode q') (slack k') (testCode q) (slack k)) :
    (C.scene j s).cost e q k / ENNReal.ofReal (unitOf C.T l e j) ≤
      P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k') := by
  have hu := C.unit_pos l j e
  cases e
  · simp only [P595.side, unitOf, Bool.false_eq_true, ite_false] at hu ⊢
    rw [C.value_walk j s l q' k' hu, cost_walk]
    refine ENNReal.div_le_div_right (iInf_walk fun w hw => ?_) _
    have := reads_through C.move.symm h hw
    simp only [Homeomorph.symm_apply_apply] at this
    exact this
  · simp only [P595.side, unitOf, ite_true] at hu ⊢
    rw [C.value_length j s l q' k' hu, cost_length]
    refine ENNReal.div_le_div_right (length_mono fun γ hγ => ?_) _
    have hγ' : (tests q' k').Accepts fun t => C.move ((C.scene j s).real.coordinate.symm (S12.curveRead γ t)) := hγ
    have := accepts_through h hγ'
    simp only [Homeomorph.symm_apply_apply] at this
    change (tests q k).Accepts _
    convert this using 1
    funext t
    rw [curve_read]; rfl

/-- If the move takes the test q into q', then the scene pays at least the price of q'. -/
theorem cost_into {j : ℕ} {s : C.Ω × MosaicMarks} {l q k q' k' : ℕ} (e : Bool)
    (h : P704.Fits C.move (testCode q) (slack k) (testCode q') (slack k')) :
    P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k') ≤
      (C.scene j s).cost e q k / ENNReal.ofReal (unitOf C.T l e j) := by
  have hu := C.unit_pos l j e
  cases e
  · simp only [P595.side, unitOf, Bool.false_eq_true, ite_false] at hu ⊢
    rw [C.value_walk j s l q' k' hu, cost_walk]
    exact ENNReal.div_le_div_right (iInf_walk fun w hw => reads_through C.move h hw) _
  · simp only [P595.side, unitOf, ite_true] at hu ⊢
    rw [C.value_length j s l q' k' hu, cost_length]
    refine ENNReal.div_le_div_right (length_mono fun γ hγ => ?_) _
    have hγ' : (tests q k).Accepts fun t => (C.scene j s).real.coordinate.symm (S12.curveRead γ t) := by
      have h0 : (tests q k).Accepts (S12.curveRead ((⟨(C.scene j s).real.coordinate.symm,
        (C.scene j s).real.coordinate.symm.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ)) := hγ
      convert h0 using 1
      funext t
      rw [curve_read]; rfl
    exact accepts_through h hγ'

/-- Some test q' of the chart contains the image of q and costs at least as much as q in the scene. -/
theorem below (q k : ℕ) : ∃ q' k', TestInto C.z C.a (testCode q) (testCode q') ∧ ∀ j s l e,
    (C.scene j s).cost e q k / ENNReal.ofReal (unitOf C.T l e j) ≤
      P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k') := by
  obtain ⟨d, h1, h2⟩ := P704.fits_between C.move.symm (testCode q) (slack_lt k)
  obtain ⟨k', h2⟩ := h2.exists
  rw [Homeomorph.symm_symm] at h1
  have hd : testCode (Encodable.encode d) = d := testCode_encode d
  have go {c c' : RegionCode} (h : MapsTo C.move (region c (slack (k+1))) (region c' 0)) : RegionInto C.z C.a c c' :=
    ⟨k+1, fun w hw => by rw [← C.move_pt]; exact h hw⟩
  refine ⟨Encodable.encode d, k', ?_, fun j s l e => C.cost_from e (by rw [hd]; exact h2)⟩
  rw [hd]
  exact ⟨h1.1.imp fun _ _ h => go h, go h1.2.1, h1.2.2.imp fun _ _ h => ⟨h.1, h.2.1, go h.2.2⟩⟩

theorem fits_shrink {A : ST1.Sphere → ST1.Sphere} {c d : TestCode} {a a' b : ℝ} (h : P704.Fits A c a d b) (ha : a' ≤ a) :
    P704.Fits A c a' d b :=
  ⟨h.1.imp fun r _ h => h.mono_left (P704.region_mono r ha), h.2.1.mono_left (P704.region_mono _ ha),
    h.2.2.imp fun r _ h => ⟨h.1, h.2.1, h.2.2.mono_left (P704.region_mono r.2.2 ha)⟩⟩

/-- A test q' which contains the image of q costs at most as much as q in the scene, if the buffers of q are small. -/
theorem above {q q' : ℕ} (h : TestInto C.z C.a (testCode q) (testCode q')) : ∃ k₁, ∀ k ≥ k₁, ∀ k' j s l e,
    P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k') ≤
      (C.scene j s).cost e q k / ENNReal.ofReal (unitOf C.T l e j) := by
  obtain ⟨m, hm⟩ := P556.into_fits C.move_pt h
  exact ⟨m, fun k hk k' j s l e => C.cost_into e (fits_shrink (hm k') (slack_anti hk))⟩

end Case
end CriticalFK.P1856
