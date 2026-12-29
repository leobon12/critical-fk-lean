import CriticalFK.P1587Data

/-! P1587: the places of the core of a caller are a Borel function of the embedded input. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1587
open I01

/-- A smaller union of balls around a point, with its closure. -/
theorem inner_ball {i : ℕ} {z : ST1.Sphere} (hz : z ∈ ballUnion i) :
    ∃ l, z ∈ ballUnion l ∧ closure (ballUnion l) ⊆ ballUnion i := by
  obtain ⟨t,ht,hc,hsub⟩ := exists_mem_nhds_isClosed_subset ((P591.ballUnion_open i).mem_nhds hz)
  obtain ⟨l,hl,hl'⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 ht))
  exact ⟨l,hl rfl,(closure_minimal (hl'.trans interior_subset) hc).trans hsub⟩

/-- The largest set with the reading w. -/
def fill (w : ℕ → Bool) : Set ST1.Sphere := {z | ∀ i, z ∈ ballUnion i → w i = true}

theorem fill_compact (w : ℕ → Bool) {C : Set ST1.Sphere} (hC : IsCompact C) :
    ¬ (fill w ∩ C).Nonempty ↔ ∃ s : Finset ℕ, (∀ i ∈ s, w i = false) ∧ C ⊆ ⋃ i ∈ s, ballUnion i := by
  constructor
  · intro h
    have hcov : C ⊆ ⋃ i : {i // w i = false}, ballUnion i.1 := by
      intro z hz
      by_contra hn
      refine h ⟨z,fun i hi => ?_,hz⟩
      by_contra hw
      exact hn (mem_iUnion.2 ⟨⟨i,by simpa using hw⟩,hi⟩)
    obtain ⟨t,ht⟩ := hC.elim_finite_subcover _ (fun i => P591.ballUnion_open _) hcov
    refine ⟨t.map (Function.Embedding.subtype _),fun i hi => ?_,fun z hz => ?_⟩
    · obtain ⟨u,-,rfl⟩ := Finset.mem_map.1 hi
      exact u.2
    · obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion₂.2 ⟨u.1,Finset.mem_map.2 ⟨u,hu,rfl⟩,hzu⟩
  · rintro ⟨s,hs,hC'⟩ ⟨z,hz,hzC⟩
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.1 (hC' hzC)
    exact absurd (hz i hzi) (by simp [hs i hi])

theorem fill_measurable (l : ℕ) : MeasurableSet {w : ℕ → Bool | (fill w ∩ ballUnion l).Nonempty} := by
  have h : {w : ℕ → Bool | (fill w ∩ ballUnion l).Nonempty} =
      ⋃ k, ⋃ (_ : closure (ballUnion k) ⊆ ballUnion l), (⋃ s : Finset ℕ,
        ⋃ (_ : closure (ballUnion k) ⊆ ⋃ i ∈ s, ballUnion i), ⋂ i ∈ s, {w : ℕ → Bool | w i = false})ᶜ := by
    ext w
    have h1 (k : ℕ) := fill_compact w (isClosed_closure (s := ballUnion k)).isCompact
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, mem_iInter, exists_prop]
    constructor
    · rintro ⟨z,hz,hzl⟩
      obtain ⟨k,hk,hk'⟩ := inner_ball hzl
      refine ⟨k,hk',?_⟩
      rintro ⟨s,hs,hw⟩
      exact (h1 k).2 ⟨s,hw,hs⟩ ⟨z,hz,subset_closure hk⟩
    · rintro ⟨k,hk,hn⟩
      by_contra he
      obtain ⟨s,hs,hs'⟩ := (h1 k).1 fun ⟨z,hz,hz'⟩ => he ⟨z,hz,hk hz'⟩
      exact hn ⟨s,hs',hs⟩
  rw [h]
  refine .iUnion fun k => .iUnion fun _ => (MeasurableSet.iUnion fun s => .iUnion fun _ => ?_).compl
  exact Finset.measurableSet_biInter s fun i _ =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const

/-- What the late sets of a sequence of finite or infinite families leave: reading of the intersection. -/
theorem late_iff {S : Type} (N : S → ℕ) (A : S → Set ST1.Sphere) (i : ℕ) :
    ((⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ N e}, A e)) ∩ ballUnion i).Nonempty ↔
      ∃ l, closure (ballUnion l) ⊆ ballUnion i ∧ ∀ n : ℕ, ∃ e, n ≤ N e ∧ (A e ∩ ballUnion l).Nonempty := by
  constructor
  · rintro ⟨z,hz,hzi⟩
    obtain ⟨l,hl,hl'⟩ := inner_ball hzi
    refine ⟨l,hl',fun n => ?_⟩
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.1 (mem_iInter.1 hz n) _ (P591.ballUnion_open l) hl
    obtain ⟨e,he,hye⟩ := mem_iUnion₂.1 hy'
    exact ⟨e,he,y,hye,hy⟩
  · rintro ⟨l,hl,h⟩
    have hne : (⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ N e}, A e) ∩ closure (ballUnion l)).Nonempty := by
      refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => ?_) (fun n => ?_)
        (isClosed_closure.inter isClosed_closure).isCompact fun n => isClosed_closure.inter isClosed_closure
      · refine inter_subset_inter_left _ (closure_mono ?_)
        exact biUnion_subset_biUnion_left fun e (he : n + 1 ≤ N e) => (Nat.le_succ n).trans he
      · obtain ⟨e,he,y,hy,hy'⟩ := h n
        exact ⟨y,subset_closure (mem_iUnion₂.2 ⟨e,he,hy⟩),subset_closure hy'⟩
    obtain ⟨z,hz⟩ := hne
    rw [mem_iInter] at hz
    exact ⟨z,mem_iInter.2 fun n => (hz n).1,hl (hz 0).2⟩

/-- The core before the change of chart. -/
def rawCore (v : SurfaceInput) (a : S12.Address) : Set ST1.Sphere :=
  ⋂ n : ℕ, closure (⋃ e ∈ {e : S12.Address | n ≤ Encodable.encode e ∧
    (P598.nodeAt v (P598.below' a e)).isSome = true}, P598.placed v (P598.below' a e))

theorem core_eq (g : ReadChart) (v : SurfaceInput) (a : S12.Address) :
    P598.core g v a = gaugeMap g v.2.1.1.1 '' rawCore v a := rfl

theorem node_measurable (a : S12.Address) :
    MeasurableSet {v : SurfaceInput | (P598.nodeAt v a).isSome = true} := by
  have h : {v : SurfaceInput | (P598.nodeAt v a).isSome = true} =
      (fun v : SurfaceInput => v.1 a) ⁻¹' range Sum.inr := by
    ext v
    simp only [mem_ofPred_eq, mem_preimage, P598.nodeAt]
    cases v.1 a <;> simp
  rw [h]
  exact ((measurable_pi_apply a).comp measurable_fst) measurableSet_range_inr

theorem rawPlaces_measurable (a : S12.Address) :
    Measurable fun v : SurfaceInput => P591.placesOf (rawCore v a) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h : (fun v : SurfaceInput => P591.placesOf (rawCore v a) i) ⁻¹' {true} =
      ⋃ l, ⋃ (_ : closure (ballUnion l) ⊆ ballUnion i), ⋂ n : ℕ, ⋃ e : S12.Address,
        ⋃ (_ : n ≤ Encodable.encode e), ({v : SurfaceInput | (P598.nodeAt v (P598.below' a e)).isSome = true} ∩
          (fun v : SurfaceInput => v.2.2 (P598.below' a e)) ⁻¹' {w | (fill w ∩ ballUnion l).Nonempty}) := by
    ext v
    let S := {e : S12.Address // (P598.nodeAt v (P598.below' a e)).isSome = true}
    have h1 : rawCore v a = ⋂ n : ℕ, closure (⋃ e ∈ {e : S | n ≤ Encodable.encode e.1},
        P598.placed v (P598.below' a e.1)) := by
      unfold rawCore
      refine iInter_congr fun n => congrArg closure ?_
      ext z
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      exact ⟨fun ⟨e,he,hz⟩ => ⟨⟨e,he.2⟩,he.1,hz⟩,fun ⟨e,he,hz⟩ => ⟨e.1,⟨he,e.2⟩,hz⟩⟩
    have h2 := late_iff (fun e : S => Encodable.encode e.1)
      (fun e : S => P598.placed v (P598.below' a e.1)) i
    rw [← h1] at h2
    simp only [mem_preimage, mem_singleton_iff, P591.placesOf, decide_eq_true_eq,
      mem_iUnion, mem_iInter, mem_inter_iff, mem_ofPred_eq, exists_prop]
    refine h2.trans ?_
    refine exists_congr fun l => and_congr_right fun _ => forall_congr' fun n => ?_
    exact ⟨fun ⟨e,he,hz⟩ => ⟨e.1,he,e.2,hz⟩,fun ⟨e,he,hs,hz⟩ => ⟨⟨e,hs⟩,he,hz⟩⟩
  rw [h]
  refine .iUnion fun l => .iUnion fun _ => .iInter fun n => .iUnion fun e => .iUnion fun _ =>
    (node_measurable _).inter ?_
  exact ((measurable_pi_apply (P598.below' a e)).comp measurable_snd.snd) (fill_measurable l)

theorem corePlaces_measurable (g : ReadChart) (a : S12.Address) :
    Measurable fun v : SurfaceInput => P591.placesOf (P598.core g v a) := by
  simp only [core_eq, P591.gaugeRead_eq]
  exact (P591.gaugeRead_measurable g).comp
    (measurable_snd.fst.fst.fst.prodMk (rawPlaces_measurable a))

theorem core_closed (g : ReadChart) (v : SurfaceInput) (a : S12.Address) : IsClosed (P598.core g v a) := by
  rw [core_eq]
  exact (gaugeMap g v.2.1.1.1).isClosedMap _ (isClosed_iInter fun _ => isClosed_closure)

end CriticalFK.P1587
#print axioms CriticalFK.P1587.corePlaces_measurable
