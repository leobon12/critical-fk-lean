import CriticalFK.P539Tail
import CriticalFK.P418Finite
import CriticalFK.P704Core
import CriticalFK.P192Cutoffs

/-! P539: what is read from one finite map, uniformized with its marks at 0, 1, ∞, and the limits of these readings. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

theorem unif_exists (z : PalmSample) : ∃ f : Source (markOf z).1 ≃ₜ ST3.Sphere,
    ∀ p, f p = ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 p := by
  obtain ⟨f, hf⟩ := P266.uniformization_eq (ST1.representative z.2.1.1.1).1
  exact ⟨P266.normed f z.2.1.1.2, fun p => (hf _ p).symm⟩

/-- The uniformization as a homeomorphism. -/
def unif (z : PalmSample) : Source (markOf z).1 ≃ₜ ST3.Sphere := (unif_exists z).choose

theorem unif_eq (z : PalmSample) (p) : unif z p = ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 p :=
  (unif_exists z).choose_spec p

theorem unif_back (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (p : Source (markOf z).1) :
    H.symm.trans (unif z) (H p) = ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 p :=
  (congrArg (unif z) (H.symm_apply_apply p)).trans (unif_eq z p)

def areaRead (z : PalmSample) : ST2.SphereProbability := ST4.embeddedArea (ST1.representative z.2.1.1.1).1 z.2.1.1.2

def loopsRead (z : PalmSample) : LoopCollection :=
  ST4.loopCollection (ST1.representative z.2.1.1.1).1 (ST1.representative z.2.1.1.1).2 z.2.1.1.2

def centralRead (z : PalmSample) : Loop :=
  loopOf (P266.ring (ST1.representative z.2.1.1.1).1 (ST1.representative z.2.1.1.1).2 z.2.1.1.2 (markedLoop z).loop)

/-- Functions of a finite map with discrete data and marks are measurable if they are for each value of the data. -/
theorem measurable_marks {X : Type*} [MeasurableSpace X] {f : PalmSample → X}
    (h : ∀ (k : ℕ) (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k)) (s : Seeds),
      Measurable fun p : ST1.MarkTriple (ST1.representative c).1.val => f ⟨k,((⟨c,p⟩,s),d)⟩)
    (h' : ∀ (k : ℕ) (x : ST1.Sample (ST4.size k)) (d : ST1.Flag (ST4.size k)) (s s' : Seeds),
      f ⟨k,((x,s),d)⟩ = f ⟨k,((x,s'),d)⟩) : Measurable f := by
  refine P191.measurable_sigma_out f fun k => ?_
  let g : ST1.Sample (ST4.size k) × ST1.Flag (ST4.size k) → X := fun q => f ⟨k,((q.1,fun _ => 0),q.2)⟩
  have hg : Measurable g := by
    refine measurable_from_prod_countable_left fun d => ?_
    exact P191.measurable_sigma_out (fun x : ST1.Sample (ST4.size k) => g (x,d)) fun c => h k c d _
  have e : (fun x : I01.FiniteSample k × ST1.Flag (ST4.size k) => f ⟨k,x⟩) = fun x => g (x.1.1,x.2) :=
    funext fun x => h' k x.1.1 x.2 x.1.2 _
  rw [e]
  exact hg.comp (measurable_fst.fst.prodMk measurable_snd)

theorem areaRead_measurable : Measurable areaRead :=
  measurable_marks (fun _ c _ _ => (P266.area_continuous (ST1.representative c).1).measurable) fun _ _ _ _ _ => rfl

theorem loopsRead_measurable : Measurable loopsRead :=
  measurable_marks (fun _ c _ _ => (P266.loops_continuous (ST1.representative c).1 (ST1.representative c).2).measurable)
    fun _ _ _ _ _ => rfl

theorem centralRead_measurable : Measurable centralRead := by
  refine measurable_marks (fun k c d s => ?_) fun _ _ _ _ _ => rfl
  have h : Continuous fun p : ST1.MarkTriple (ST1.representative c).1.val =>
      loopOf (P266.ring (ST1.representative c).1 (ST1.representative c).2 p
        ((ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk d)) :=
    loopOf_continuous.comp ((ContinuousMap.continuous_precomp _).comp (P266.family_continuous (ST1.representative c).1))
  exact h.measurable

variable {z : ℕ → PalmSample} {S : SphereMarked}

theorem frame_uniform {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}
    (h : TendstoUniformly (fun j w =>
      ST4.uniformization (ST1.representative (z j).2.1.1.1).1 (z j).2.1.1.2 ((H j).symm w))
      (S16.prescribedNormalization S.1.2) atTop) :
    TendstoUniformly (fun j => ((H j).symm.trans (unif (z j)) : ST3.Sphere → ST3.Sphere))
      (S16.prescribedNormalization S.1.2) atTop := by
  convert h using 2 with j
  funext w
  exact unif_eq _ _

theorem areaRead_eq (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) :
    (areaRead z : Measure ST3.Sphere) = (placedArea (markOf z).1 H).map (H.symm.trans (unif z)) := by
  rw [areaRead, ST4.embeddedArea_exact_of P266.FiniteMeasureFacts_holds, ← P192.placed_trans]
  change (ST1.area _).map _ = (ST1.area _).map _
  congr 1
  funext p
  exact (unif_back z H p).symm

theorem area_limit (h : Normalizes z S) : Tendsto (fun n => areaRead (z n)) atTop (𝓝 (P513.normalized S.1).1.2) := by
  obtain ⟨H, -, -, h3, -, -, h6⟩ := h
  have h1 := P352.area_transfer (frame_uniform h6) h3
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have h2 := h1.2.2 f f.continuous f.isBounded_range
  simp only [← areaRead_eq] at h2
  have h7 : ((P513.normalized S.1).1.2 : Measure ST2.Sphere) =
      (S.1.1.1.2 : Measure ST2.Sphere).map (S16.prescribedNormalization S.1.2) := P49.reembeddedArea_exact _ _
  rw [h7]
  exact h2

theorem tour_moved {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {η : ParametrizedLoop}
    {i : SourceLoop (markOf z).1} (h : Function.Injective η ∧ range η = H ''
      ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val (ST1.representative (markOf z).1.2.1).2 i) :
    loopOf (P266.ring (ST1.representative z.2.1.1.1).1 (ST1.representative z.2.1.1.1).2 z.2.1.1.2 i) =
      (loopOf η).map (H.symm.trans (unif z)) := by
  rw [← moved_loop]
  have h1 := moved_spec (H.symm.trans (unif z)) h
  refine P266.loop_of_trace (P266.ring_injective _ _ _ _) h1.1 ?_
  refine (P266.ring_range _ _ _ _).trans (Eq.trans ?_ h1.2.symm)
  exact image_congr fun p _ => (unif_back z H p).symm

theorem loops_limit (h : Normalizes z S) : Tendsto (fun n => loopsRead (z n)) atTop (𝓝 (P513.normalized S.1).2) := by
  obtain ⟨H, -, -, -, ⟨η, hη, h4⟩, -, h6⟩ := h
  rw [collection_tendsto_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := P352.modulus (frame_uniform h6) hε
  obtain ⟨e', he'⟩ := mapCollection_spec (S16.prescribedNormalization S.1.2) S.1.1.2
  filter_upwards [hmod, h4 (δ / 2) (half_pos hδ)] with n hn hn'
  obtain ⟨A, B, f, h5, h7, h8⟩ := hn'
  have hhalf : δ / 2 < δ := half_lt_self hδ
  let M := (ST1.representative (z n).2.1.1.1).1
  let C := (ST1.representative (z n).2.1.1.1).2
  have hL : loopsRead (z n) = finiteCollection ((Finset.univ : Finset (ST1.Interface M.val C)).val.map
      (P266.ringLoop M C (z n).2.1.1.2)) := by
    unfold loopsRead ST4.loopCollection
    rw [P266.finiteLoops_eq]
  rw [hL]
  obtain ⟨e, he⟩ := P266.occurrence_equiv (P266.ringLoop M C (z n).2.1.1.2)
  have he2 (i) : occurrenceLoop i = (loopOf (η n (e i))).map ((H n).symm.trans (unif (z n))) :=
    (he i).trans (tour_moved (hη n (e i)))
  refine ⟨⟨e ⁻¹' A, e'.symm ⁻¹' B, (e.subtypeEquiv fun _ => Iff.rfl).trans
    (f.trans (e'.symm.subtypeEquiv fun _ => Iff.rfl).symm)⟩, fun i => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · have h9 := (h5 ⟨e i.val, i.property⟩).1.trans hhalf
    change dLoop (occurrenceLoop i.val) (occurrenceLoop (e' (f ⟨e i.val, i.property⟩).val)) ≤ ε
    rw [he2, he']
    exact P352.dLoop_map_le hε.le (fun x y hxy => (hn x y hxy).1) h9
  · rw [he2]
    exact P352.diameter_map_le hε.le (fun x y hxy => (hn x y hxy).2.1) ((h7 _ hi).trans_lt hhalf)
  · obtain ⟨j, rfl⟩ := e'.surjective j
    refine (congrArg Loop.diameter (he' j)).le.trans ?_
    refine P352.diameter_map_le hε.le (fun x y hxy => (hn x y hxy).2.2) ((h8 j fun h => hj ?_).trans_lt hhalf)
    exact (congrArg (· ∈ B) (e'.symm_apply_apply j)).mpr h

/-- The central loop converges in the same placement as the uniformizations. -/
def CentralNear (z : ℕ → PalmSample) (S : SphereMarked) : Prop :=
  ∃ (H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere) (η : ℕ → ParametrizedLoop),
    (∀ j, Function.Injective (η j) ∧ range (η j) = H j '' ST1.interfaceTrace
      (ST1.representative (markOf (z j)).1.2.1).1.val (ST1.representative (markOf (z j)).1.2.1).2 (markOf (z j)).2.1) ∧
    Tendsto (fun j => dLoop (loopOf (η j)) S.2.1) atTop (𝓝 0) ∧
    TendstoUniformly (fun j w =>
      ST4.uniformization (ST1.representative (z j).2.1.1.1).1 (z j).2.1.1.2 ((H j).symm w))
      (S16.prescribedNormalization S.1.2) atTop

theorem central_limit (h : CentralNear z S) :
    Tendsto (fun n => centralRead (z n)) atTop (𝓝 (S.2.1.map (S16.prescribedNormalization S.1.2))) := by
  obtain ⟨H, η, h1, h2, h3⟩ := h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := P352.modulus (frame_uniform h3) (half_pos hε)
  filter_upwards [hmod, h2.eventually (gt_mem_nhds hδ)] with n hn hn'
  have h4 : centralRead (z n) = (loopOf (η n)).map ((H n).symm.trans (unif (z n))) := tour_moved (h1 n)
  rw [h4]
  exact (P352.dLoop_map_le (half_pos hε).le (fun x y hxy => (hn x y hxy).1) hn').trans_lt (half_lt_self hε)

end CriticalFK.P539
