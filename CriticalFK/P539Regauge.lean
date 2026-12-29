import CriticalFK.P539Length
import CriticalFK.P495ChartOrientation
import CriticalFK.P191Comparison
import CriticalFK.I01DefsOrdinary

/-! P539: finite maps which converge to a marked sphere converge to every other Möbius chart of it. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

/-- The finite map with its central loop, blue side. -/
def markOf (z : PalmSample) : FiniteMarked := ⟨⟨ST4.size z.1,z.2.1.1⟩,((markedLoop z).loop,false)⟩

/-- `OrdinaryData.NormalizedComparison` for one sequence of maps and one marked sphere. -/
def Normalizes (z : ℕ → PalmSample) (S : SphereMarked) : Prop :=
  ∃ H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST1.Sphere,
    (∀ j, PositivePlacement (markOf (z j)).1 (H j)) ∧
    placedFlagMesh (fun j => (markOf (z j)).1) H ∧
    FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) (S.1.1.1.2 : Measure ST1.Sphere) ∧
    FullLoopComparison (fun j => (markOf (z j)).1) S.1 H ∧
    (∀ k : Fin 3, Tendsto (fun j => H j ((z j).2.1.1.2.val k)) atTop (𝓝 (S.1.2 k))) ∧
    TendstoUniformly (fun j w =>
      ST4.uniformization (ST1.representative (z j).2.1.1.1).1 (z j).2.1.1.2 ((H j).symm w))
      (S16.prescribedNormalization S.1.2) atTop

/-- What is used about the limit; almost sure on the event of opposite ends. -/
structure GoodLimit (S : SphereMarked) : Prop where
  marks : ST2.DistinctMarks S.1.2
  simple : ∀ i : Occurrence S.1.1.2, (occurrenceLoop i).IsSimple
  planar : ∀ i : Occurrence S.1.1.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace
  null : ∀ i : Occurrence S.1.1.2, (S.1.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0
  length : ∀ i : Occurrence S.1.1.2, 0 < intrinsicLength S.1.1.1 (occurrenceLoop i)
  central : ∃ i : Occurrence S.1.1.2, occurrenceLoop i = S.2.1
  blue : S.2.2 = false

/-- Two Möbius charts of one marked sphere: state, loops and central loop agree after normalization by the marks. -/
structure SameSurface (S S' : SphereMarked) : Prop where
  state : P513.normalized S.1 = P513.normalized S'.1
  loop : S.2.1.map (S16.prescribedNormalization S.1.2) = S'.2.1.map (S16.prescribedNormalization S'.1.2)
  sides : ∀ b, (S.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain S.2.1 b) =
    (S'.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain S'.2.1 b)

/-- The change of chart. -/
def change (S S' : SphereMarked) : ST3.Sphere ≃ₜ ST3.Sphere :=
  (ST2.normalizingMap S.1.2).symm.trans (ST2.normalizingMap S'.1.2)

variable {S S' : SphereMarked}

theorem change_mobius (S S' : SphereMarked) : ST2.IsMobius (change S S') :=
  P46.isMobius_trans _ _ (P46.normalizingMap_mobius _) (P46.isMobius_symm _ (P46.normalizingMap_mobius _))

theorem change_marks (h : GoodLimit S) (h' : GoodLimit S') (k : Fin 3) : change S S' (S.1.2 k) = S'.1.2 k := by
  have h1 := (ST2.normalizingMap_spec h.marks).2 k
  have h2 := (ST2.normalizingMap_spec h'.marks).2 k
  change ST2.normalizingMap S'.1.2 ((ST2.normalizingMap S.1.2).symm (S.1.2 k)) = _
  rw [← h2, ← h1, Homeomorph.symm_apply_apply]

theorem loop_back {f : ST3.Sphere ≃ₜ ST3.Sphere} (g : ST3.Sphere ≃ₜ ST3.Sphere) {a b : Loop} (h : a.map f = b.map g.symm) :
    b = a.map (f.trans g) := by
  rw [P38.loop_map_trans, h, ← P38.loop_map_trans, Homeomorph.symm_trans_self, P38.loop_map_refl]

theorem change_loop (h : SameSurface S S') : S'.2.1 = S.2.1.map (change S S') := loop_back _ h.loop

theorem change_loops (h : SameSurface S S') : ∃ e : Occurrence S.1.1.2 ≃ Occurrence S'.1.1.2,
    ∀ i, occurrenceLoop (e i) = (occurrenceLoop i).map (change S S') := by
  have h1 : mapCollection (S16.prescribedNormalization S.1.2) S.1.1.2 =
    mapCollection (S16.prescribedNormalization S'.1.2) S'.1.1.2 := congrArg Prod.snd h.state
  have h2 : S'.1.1.2 = mapCollection (change S S') S.1.1.2 := by
    rw [change, P38.mapCollection_trans]
    change _ = mapCollection _ (mapCollection (S16.prescribedNormalization S.1.2) S.1.1.2)
    rw [h1, ← P38.mapCollection_trans, S16.prescribedNormalization, Homeomorph.symm_trans_self, P38.mapCollection_refl]
  rw [h2]
  exact mapCollection_spec _ _

theorem change_area (h : SameSurface S S') :
    (S.1.1.1.2 : Measure ST3.Sphere).map (change S S') = (S'.1.1.1.2 : Measure ST3.Sphere) := by
  have h1 := congrArg (fun q => (q.1.2 : Measure ST3.Sphere)) h.state
  have h2 : (S.1.1.1.2 : Measure ST3.Sphere).map (ST2.normalizingMap S.1.2).symm =
      (S'.1.1.1.2 : Measure ST3.Sphere).map (ST2.normalizingMap S'.1.2).symm := by
    rw [← P49.reembeddedArea_exact, ← P49.reembeddedArea_exact]
    exact h1
  have e : (change S S' : ST3.Sphere → ST3.Sphere) = ST2.normalizingMap S'.1.2 ∘ (ST2.normalizingMap S.1.2).symm := rfl
  rw [e, ← Measure.map_map (ST2.normalizingMap S'.1.2).continuous.measurable
    (ST2.normalizingMap S.1.2).symm.continuous.measurable, h2,
    Measure.map_map (ST2.normalizingMap S'.1.2).continuous.measurable
      (ST2.normalizingMap S'.1.2).symm.continuous.measurable]
  convert Measure.map_id
  ext z
  simp

theorem change_length (h : GoodLimit S) (h' : GoodLimit S') (hs : SameSurface S S') {i : Occurrence S.1.1.2}
    {j : Occurrence S'.1.1.2} (hj : occurrenceLoop j = (occurrenceLoop i).map (change S S')) :
    intrinsicLength S'.1.1.1 (occurrenceLoop j) = intrinsicLength S.1.1.1 (occurrenceLoop i) := by
  have h1 := congrArg (fun q => q.1.1) hs.state
  have h2 := h'.length j
  have h3 := h'.planar j
  rw [hj] at h2 h3 ⊢
  exact length_moved (P46.normalizingMap_mobius _) (P46.normalizingMap_mobius _) h1 (h.simple i) (h.planar i) h3
    (h.length i) h2

/-- One modulus for a homeomorphism of the sphere. -/
theorem modulus (m : ST3.Sphere ≃ₜ ST3.Sphere) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ST3.Sphere, dist x y < δ → dist (m x) (m y) < ε := by
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous m.continuous) ε hε
  exact ⟨δ, hδ, fun x y h => hm h⟩

def moved (m : ST3.Sphere ≃ₜ ST3.Sphere) (η : ParametrizedLoop) : ParametrizedLoop :=
  (⟨m, m.continuous⟩ : C(ST3.Sphere,ST3.Sphere)).comp η

theorem moved_loop (m : ST3.Sphere ≃ₜ ST3.Sphere) (η : ParametrizedLoop) : loopOf (moved m η) = (loopOf η).map m :=
  (loop_map_wellDefined m η).symm

theorem moved_spec (m : ST3.Sphere ≃ₜ ST3.Sphere) {η : ParametrizedLoop} {X : Type} {H : X → ST3.Sphere} {T : Set X}
    (h : Function.Injective η ∧ range η = H '' T) :
    Function.Injective (moved m η) ∧ range (moved m η) = (fun x => m (H x)) '' T := by
  refine ⟨m.injective.comp h.1, ?_⟩
  change range (m ∘ η) = _
  rw [range_comp, h.2, image_image]

/-- The clauses common to all comparisons, in the new chart. -/
theorem move_spatial (h : GoodLimit S) (h' : GoodLimit S') (hs : SameSurface S S') {x : ℕ → FiniteSample}
    {H : ∀ n, Source (x n) ≃ₜ ST3.Sphere} :
    ((∀ n, PositivePlacement (x n) (H n)) → ∀ n, PositivePlacement (x n) ((H n).trans (change S S'))) ∧
    (placedFlagMesh x H → placedFlagMesh x fun n => (H n).trans (change S S')) ∧
    (FiniteWeakly (fun n => placedArea (x n) (H n)) (S.1.1.1.2 : Measure ST3.Sphere) →
      FiniteWeakly (fun n => placedArea (x n) ((H n).trans (change S S'))) (S'.1.1.1.2 : Measure ST3.Sphere)) ∧
    (FullLoopComparison x S.1 H → FullLoopComparison x S'.1 fun n => (H n).trans (change S S')) := by
  set m := change S S' with hm
  refine ⟨fun h1 n => P495.PositivePlacement.post (h1 n) (P495.mobius_positive (change_mobius S S')),
    fun h1 ε hε => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨δ, hδ, hmod⟩ := modulus m hε
    filter_upwards [h1 δ hδ] with n hn t p q using hmod _ _ (hn t p q)
  · have h2 := P352.area_transfer (f := fun _ => m) (m := m) (fun u hu => .of_forall fun _ _ => refl_mem_uniformity hu) h1
    rw [change_area hs] at h2
    simp only [P192.placed_trans]
    exact h2
  · obtain ⟨η, hη, hlim⟩ := h1
    obtain ⟨e₀, he₀⟩ := change_loops hs
    refine ⟨fun n i => moved m (η n i), fun n i => moved_spec m (hη n i), fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hmod⟩ := modulus m (half_pos hε)
    filter_upwards [hlim (min (δ / 2) (ε / 2)) (by positivity)] with n hn
    obtain ⟨A, B, e, h2, h3, h4⟩ := hn
    have hδ' : min (δ / 2) (ε / 2) < δ := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨A, e₀ '' B, e.trans (e₀.image B), fun i => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · have e1 : ((e.trans (e₀.image B)) i).val = e₀ (e i).val := rfl
      have e2 := change_length h h' hs (he₀ (e i).val)
      rw [e1, e2, moved_loop, he₀]
      obtain ⟨h5, h6, h7⟩ := h2 i
      refine ⟨(P352.dLoop_map_le (half_pos hε).le (fun x y hxy => hmod x y hxy) (h5.trans hδ')).trans_lt (by linarith),
        h6.trans_le ((min_le_right _ _).trans (by linarith)), h7.trans_le ((min_le_right _ _).trans (by linarith))⟩
    · rw [moved_loop]
      exact (P352.diameter_map_le (half_pos hε).le hmod ((h3 i hi).trans_lt hδ')).trans (by linarith)
    · obtain ⟨j, rfl⟩ := e₀.surjective j
      rw [he₀]
      exact (P352.diameter_map_le (half_pos hε).le hmod ((h4 j fun h5 => hj ⟨j, h5, rfl⟩).trans_lt hδ')).trans
        (by linarith)

theorem move_normalizes (h : GoodLimit S) (h' : GoodLimit S') (hs : SameSurface S S') {z : ℕ → PalmSample}
    (hz : Normalizes z S) : Normalizes z S' := by
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := hz
  obtain ⟨m1, m2, m3, m4⟩ := move_spatial (x := fun j => (markOf (z j)).1) (H := H) h h' hs
  refine ⟨fun j => (H j).trans (change S S'), m1 h1, m2 h2, m3 h3, m4 h4, fun k => ?_, ?_⟩
  · rw [← change_marks h h' k]
    exact ((change S S').continuous.tendsto _).comp (h5 k)
  · have h7 := h6.comp (change S S').symm
    have e : S16.prescribedNormalization S.1.2 ∘ (change S S').symm = S16.prescribedNormalization S'.1.2 :=
      funext fun w => (ST2.normalizingMap S.1.2).symm_apply_apply _
    rw [← e]
    exact h7

theorem move_marked (h : GoodLimit S) (h' : GoodLimit S') (hs : SameSurface S S') {z : ℕ → PalmSample}
    (hz : MarkedComparison (fun j => markOf (z j)) S) : MarkedComparison (fun j => markOf (z j)) S' := by
  obtain ⟨H, η, h1, h2, h3, h4, h5, h6, -, h8, h9, h10⟩ := hz
  obtain ⟨m1, m2, m3, m4⟩ := move_spatial (x := fun j => (markOf (z j)).1) (H := H) h h' hs
  obtain ⟨i, hi⟩ := h.central
  obtain ⟨i', hi'⟩ := h'.central
  have hl : S'.2.1 = S.2.1.map (change S S') := change_loop hs
  have hη : ∀ n, _ := fun n => moved_spec (change S S') (h5 n)
  have h6' : Tendsto (fun n => dLoop (loopOf (moved (change S S') (η n))) S'.2.1) atTop (𝓝 0) := by
    simp only [moved_loop, hl]
    exact tendsto_iff_dist_tendsto_zero.1 (((P192.map_continuous _).tendsto S.2.1).comp
      (tendsto_iff_dist_tendsto_zero.2 h6))
  refine ⟨fun j => (H j).trans (change S S'), fun n => moved (change S S') (η n), m1 h1, m2 h2, m3 h3, m4 h4, hη, h6',
    fun side => ?_, fun k => ?_, fun flip => ?_, ?_⟩
  · have hp (n) : IsProbabilityMeasure (placedArea (markOf (z n)).1 ((H n).trans (change S S'))) :=
      P192.placedArea_prob _ _
    refine P191.side_areas (m3 h3) (fun n => ⟨_, rfl, (hη n).1⟩) (hi' ▸ h'.simple i') (hi' ▸ h'.planar i')
      (hi' ▸ h'.null i') (tendsto_iff_dist_tendsto_zero.2 h6') side
  · rw [← change_marks h h' k]
    exact ((change S S').continuous.tendsto _).comp (h8 k)
  · have h11 := h9 flip
    rw [h'.blue, ← hs.sides, ← h.blue]
    exact h11
  · have h11 := change_length h h' hs (i := i) (j := i') (by rw [hi, hi', hl])
    rw [← hi', h11, hi]
    exact h10

end CriticalFK.P539
