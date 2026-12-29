import CriticalFK.P1587Places
import CriticalFK.P560Subtrees
import CriticalFK.I01StandardPaths

/-! P1587: `DiskAround` is a Borel event and the signature of a disk is a Borel function. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1587
open I01

/-- Reading a node, with a default for absent callers. -/
theorem nodeRead_measurable {B : Type} [MeasurableSpace B] (a : S12.Address) (f : S12.PrimaryNode → B)
    (hf : Measurable f) (d : B) :
    Measurable fun v : SurfaceInput => ((P598.nodeAt v a).map f).getD d := by
  have h : (fun v : SurfaceInput => ((P598.nodeAt v a).map f).getD d) =
      (Sum.elim (fun _ : Unit => d) f) ∘ fun v : SurfaceInput => v.1 a := by
    funext v
    simp only [P598.nodeAt, Function.comp]
    cases v.1 a <;> rfl
  rw [h]
  exact (Measurable.sumElim measurable_const hf).comp ((measurable_pi_apply a).comp measurable_fst)

theorem perim_measurable : Measurable P598.perimOf := by
  have h (k : Fin 2) : Measurable fun p : S12.PrimaryNode => P598.sideOf p k 0 := by
    have h1 : Measurable fun w : S12.SidePath => w 0 k :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp
        (GMCTilings.CadlagPath.measurable_eval 0)
    exact h1.comp measurable_snd.snd.snd.snd.snd.snd.fst
  exact (h 0).add (h 1)

theorem source_measurable : Measurable P598.sourceOf := measurable_snd.snd.snd.fst

theorem mode_measurable : Measurable P598.modeOf := by
  have h1 : Measurable P598.signOf := measurable_snd.fst.prodMk measurable_snd.snd.fst
  refine Measurable.ite (measurableSet_eq_fun source_measurable measurable_const).compl
    (measurable_const.prodMk (h1.prodMk measurable_const)) (measurable_const.prodMk (h1.prodMk ?_))
  exact measurable_snd.snd.snd.snd.snd.snd.snd

theorem tree_measurable (a : S12.Address) :
    Measurable fun v : SurfaceInput => P598.treeBelow a v.1 := by
  refine measurable_pi_iff.2 fun b => ?_
  exact (measurable_id.sumMap (measurable_const.prodMk measurable_snd)).comp
    ((measurable_pi_apply (P598.below' a b)).comp measurable_fst)

theorem entry_measurable (a : S12.Address) : Measurable fun v : SurfaceInput => diskEntry v a := by
  refine ((measurable_pi_iff.2 fun i => ?_).prodMk measurable_const).prodMk
    ((measurable_pi_iff.2 fun i => ?_).prodMk (measurable_pi_iff.2 fun i => ?_))
  · by_cases h : i = 0
    · simp only [h, ite_true]; exact nodeRead_measurable a _ perim_measurable 0
    · simp only [h, ite_false]; exact measurable_const
  · by_cases h : i = 0
    · simp only [h, ite_true]; exact nodeRead_measurable a _ mode_measurable freshMode
    · simp only [h, ite_false]; exact measurable_const
  · by_cases h : i = 0
    · simp only [h, ite_true]; exact tree_measurable a
    · simp only [h, ite_false]; exact measurable_const

theorem empty_places : P591.placesOf ∅ = fun _ => false := by
  funext i; simp [P591.placesOf]

theorem diskPlaces_measurable (a : S12.Address) : Measurable fun v : SurfaceInput => diskPlaces v a := by
  refine measurable_pi_iff.2 fun r => ?_
  unfold diskPlaces diskPart
  rcases refineCode r with ⟨i,e⟩ | ⟨k,s,t⟩
  · by_cases h : i = 0
    · simp only [h, ite_true]; exact corePlaces_measurable _ _
    · simp only [h, ite_false]; exact measurable_const
  · by_cases h : k = 0
    · simp only [h, ite_true]; exact corePlaces_measurable _ _
    · simp only [h, ite_false]; exact measurable_const

theorem signature_measurable (a : S12.Address) : Measurable fun v : SurfaceInput => diskSignature v a :=
  ((measurable_of_countable diskNumber).comp (P598.blueAt_measurable a)).prodMk ((entry_measurable a).prodMk (diskPlaces_measurable a))

/-! The event. -/

/-- A closed set A lies in the open set U: read from the places of A. -/
theorem inside_iff {A : Set ST1.Sphere} (hA : IsClosed A) {U : Set ST1.Sphere} (hU : IsOpen U) :
    A ⊆ U ↔ ∃ l, Uᶜ ⊆ ballUnion l ∧ P591.placesOf A l = false := by
  simp only [P591.placesOf, decide_eq_false_iff_not, not_nonempty_iff_eq_empty]
  constructor
  · intro h
    obtain ⟨l,hl,hl'⟩ := P591.exists_ballUnion hU.isClosed_compl.isCompact hA.isOpen_compl
      (compl_subset_compl.2 h)
    exact ⟨l,hl,eq_empty_of_forall_notMem fun z hz => hl' hz.2 hz.1⟩
  · rintro ⟨l,hl,he⟩ z hz
    by_contra hn
    exact notMem_empty z (he ▸ (⟨hz,hl hn⟩ : z ∈ A ∩ ballUnion l))

/-- A closed set contains an open one: read from its places. -/
theorem contains_iff {A : Set ST1.Sphere} (hA : IsClosed A) (l : ℕ) :
    ballUnion l ⊆ A ↔ ∀ i, ballUnion i ⊆ ballUnion l → (ballUnion i).Nonempty →
      P591.placesOf A i = true := by
  simp only [P591.placesOf, decide_eq_true_eq]
  constructor
  · rintro h i hi ⟨z,hz⟩
    exact ⟨z,h (hi hz),hz⟩
  · intro h z hz
    by_contra hn
    obtain ⟨i,hi,hi'⟩ := P591.exists_ballUnion (isCompact_singleton (x := z))
      ((P591.ballUnion_open l).inter hA.isOpen_compl) (singleton_subset_iff.2 ⟨hz,hn⟩)
    obtain ⟨y,hy,hy'⟩ := h i (hi'.trans inter_subset_left) ⟨z,hi rfl⟩
    exact (hi' hy').2 hy

/-- The neighbourhood of K in `DiskAround`, without a radius. -/
theorem room_iff {K : Set ℂ} (hK : IsCompact K) (A : Set ST1.Sphere) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, pt '' Metric.closedBall z δ ⊆ A) ↔
      ∃ l, pt '' K ⊆ ballUnion l ∧ ballUnion l ⊆ A := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    obtain ⟨l,hl,hl'⟩ := P591.exists_ballUnion (hK.image OnePoint.continuous_coe)
      (U := pt '' ⋃ z ∈ K, Metric.ball z δ)
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
      (image_mono fun z hz => mem_iUnion₂.2 ⟨z,hz,Metric.mem_ball_self hδ⟩)
    refine ⟨l,hl,hl'.trans ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.1 hy
    exact h z hz ⟨y,Metric.ball_subset_closedBall hyz,rfl⟩
  · rintro ⟨l,hl,hl'⟩
    have ho : IsOpen (pt ⁻¹' ballUnion l : Set ℂ) :=
      (P591.ballUnion_open l).preimage OnePoint.continuous_coe
    obtain ⟨δ,hδ,h⟩ := hK.exists_cthickening_subset_open ho (image_subset_iff.1 hl)
    refine ⟨δ,hδ,fun z hz => ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hl' (h (Metric.mem_cthickening_of_dist_le y z δ K hz hy))

theorem disk_measurable {K : Set ℂ} (hK : IsCompact K) (U : Window) (a : S12.Address) :
    MeasurableSet {v : SurfaceInput | P1432.DiskAround K U v a} := by
  by_cases ha : a ≠ [] ∧ a ≠ [0]
  swap
  · have : {v : SurfaceInput | P1432.DiskAround K U v a} = ∅ :=
      eq_empty_of_forall_notMem fun v hv => ha ⟨hv.1,hv.2.1⟩
    rw [this]; exact .empty
  have hU : IsOpen (pt '' (U : Set ℂ) : Set ST1.Sphere) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  have hp (i : ℕ) : Measurable fun v : SurfaceInput => P591.placesOf (P598.core .marks v a) i :=
    (measurable_pi_apply i).comp (corePlaces_measurable _ a)
  let N : Set S12.PrimaryNode := {p | p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0}
  have hN : MeasurableSet N := (measurableSet_eq_fun measurable_snd.fst measurable_const).inter
    ((measurableSet_lt measurable_const perim_measurable).inter
      (measurableSet_eq_fun source_measurable measurable_const).compl)
  have h : {v : SurfaceInput | P1432.DiskAround K U v a} =
      ((fun v : SurfaceInput => v.1 a) ⁻¹' (Sum.inr '' N) ∩
        ⋃ l, ⋃ (_ : (pt '' (U : Set ℂ) : Set ST1.Sphere)ᶜ ⊆ ballUnion l),
          {v | P591.placesOf (P598.core .marks v a) l = false}) ∩
        ⋃ l, ⋃ (_ : (pt '' K : Set ST1.Sphere) ⊆ ballUnion l), ⋂ i, ⋂ (_ : ballUnion i ⊆ ballUnion l),
          ⋂ (_ : (ballUnion i).Nonempty), {v | P591.placesOf (P598.core .marks v a) i = true} := by
    ext v
    have hn : (∃ p, P598.nodeAt v a = some p ∧ p ∈ N) ↔ v.1 a ∈ (Sum.inr '' N : Set (Unit ⊕ S12.PrimaryNode)) := by
      simp only [P598.nodeAt, mem_image]
      cases v.1 a <;> simp
    simp only [mem_inter_iff, mem_preimage, ← hn, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop,
      ← inside_iff (core_closed .marks v a) hU, ← contains_iff (core_closed .marks v a), ← room_iff hK]
    constructor
    · rintro ⟨-,-,p,h1,h2,h3,h4,h5,h6⟩
      exact ⟨⟨⟨p,h1,h2,h3,h4⟩,h5⟩,h6⟩
    · rintro ⟨⟨⟨p,h1,h2,h3,h4⟩,h5⟩,h6⟩
      exact ⟨ha.1,ha.2,p,h1,h2,h3,h4,h5,h6⟩
  rw [h]
  refine ((((measurable_pi_apply a).comp measurable_fst) (measurableSet_inr_image.2 hN)).inter ?_).inter ?_
  · exact .iUnion fun l => .iUnion fun _ => measurableSet_eq_fun (hp l) measurable_const
  · exact .iUnion fun l => .iUnion fun _ => .iInter fun i => .iInter fun _ => .iInter fun _ =>
      measurableSet_eq_fun (hp i) measurable_const

end CriticalFK.P1587
#print axioms CriticalFK.P1587.disk_measurable
#print axioms CriticalFK.P1587.signature_measurable
