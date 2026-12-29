import CriticalFK.P1255Start
import CriticalFK.P507Measurable
import IGBlueprint.Lib.N30_2Rec

/-! The finite list of balanced trunks is a Borel function of the sample.
For a fixed map the list of codes factors through finitely many bits of the
tape, and each trunk is a continuous function of the three area marks. -/
noncomputable section
open Set MeasureTheory Topology
open scoped Classical
namespace CriticalFK.P1255
open I01

/-- Measurability out of a countable coproduct times another space. -/
theorem measurable_sigma_prod {ι : Type*} [Countable ι] {X : ι → Type*} {Z Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Z] [MeasurableSpace Y]
    {f : (Σ i, X i) × Z → Y}
    (h : ∀ i, Measurable (fun p : X i × Z => f (⟨i,p.1⟩,p.2))) : Measurable f := by
  have he : ∀ i, MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) := by
    intro i
    refine ⟨sigma_mk_injective, ?_, ?_⟩
    · intro s hs
      change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance] _ at hs
      rw [MeasurableSpace.measurableSet_iInf] at hs
      exact hs i
    · intro s hs
      change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance] _
      rw [MeasurableSpace.measurableSet_iInf]
      intro j
      change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
      by_cases hj : j = i
      · subst hj
        rwa [preimage_image_eq _ sigma_mk_injective]
      · convert MeasurableSet.empty
        ext y
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨z, _, hz⟩
        exact hj (congrArg Sigma.fst hz).symm
  intro s hs
  have hu : f ⁻¹' s = ⋃ i, (Prod.map (Sigma.mk i) id : X i × Z → _) ''
      ((fun p : X i × Z => f (⟨i,p.1⟩,p.2)) ⁻¹' s) := by
    ext ⟨⟨i,x⟩,z⟩
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro hx
      exact ⟨i, (x,z), hx, rfl⟩
    · rintro ⟨j, p, hp, hq⟩
      rw [← hq]
      exact hp
  rw [hu]
  exact MeasurableSet.iUnion fun i =>
    ((he i).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (h i hs)

/-- One trunk depends continuously on the marks, also where the continuity
guard selects the constant path. -/
theorem originalTrunk_continuous {n : ℕ} (c : ST1.F (ST4.size n))
    (z : EmbeddedCode (ST1.representative c)) :
    Continuous (fun x : ST1.MarkTriple (ST1.representative c).1.val =>
      originalTrunk ⟨c,x⟩ z) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  apply Continuous.continuousAt
  apply continuous_induced_rng.mpr
  refine Continuous.prodMk ?_ (continuous_const
    (y := ((originalTrunk ⟨c,x₀⟩ z).lifetime, (originalTrunk ⟨c,x₀⟩ z).band)))
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : ST1.MarkTriple (ST1.representative c).1.val × ℝ =>
      ST4.uniformization (ST1.representative c).1 p.1
        ((P508.placement (ST1.representative c).1 x₀).symm
          ((originalTrunk ⟨c,x₀⟩ z).curve p.2))) :=
    (P508.uniformization_continuous (ST1.representative c).1).comp
      (continuous_fst.prodMk ((P508.placement _ x₀).symm.continuous.comp
        ((originalTrunk ⟨c,x₀⟩ z).curve.continuous.comp continuous_snd)))
  convert h using 1
  funext p
  exact (P508.originalTrunk_curve_marks c x₀ p.1 z p.2).trans
    (P508.placement_apply _ _ _)

instance : Inhabited S19.Trunk := ⟨⟨ContinuousMap.const _ (Classical.arbitrary _),0,0⟩⟩

theorem map_measurable {n : ℕ} (c : ST1.F (ST4.size n))
    (l : List (EmbeddedCode (ST1.representative c))) :
    Measurable (fun x : ST1.MarkTriple (ST1.representative c).1.val =>
      l.map (originalTrunk ⟨c,x⟩)) := by
  apply IGBlueprint.Lib.N30_2Rec.measurable_list_of
  intro k
  simp only [List.getElem?_map]
  cases l[k]? with
  | none => exact measurable_const
  | some z =>
    exact IGBlueprint.Lib.N30_2Rec.measurable_some'.comp
      (originalTrunk_continuous c z).measurable

/-- The list of all codes, given the two root codes. -/
def descend {n : ℕ+} {M : ST1.Decorated n} (l : List (EmbeddedCode M)) :
    List (EmbeddedCode M) :=
  l.flatMap fun z => (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)

def coins (u : Seeds) (birth : List ℕ) (i : ℕ) : Bool :=
  decide (augmentationSeed u birth i < 1/2)

theorem coins_measurable (birth : List ℕ) (i : ℕ) :
    Measurable (fun u : Seeds => coins u birth i) := by
  apply measurable_to_bool
  have h : MeasurableSet {u : Seeds | u (5,birth,i) < 1/2} :=
    measurableSet_lt (measurable_pi_apply _) measurable_const
  convert h using 1
  ext u
  simp [coins, augmentationSeed]

/-- The trunks when the recursion starts at a given flag of a given map. -/
def trunksAt {n : ℕ} (c : ST1.F (ST4.size n)) (t : ST1.Flag (ST4.size n))
    (p : ST1.MarkTriple (ST1.representative c).1.val × Seeds) : List S19.Trunk :=
  let m : S03.MarkedLoop (ST4.size n) :=
    ⟨c, (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t, t, rfl⟩
  (descend (match embeddedCut m with
    | none => []
    | some q => [(diskCode q.1.filling.2 (coins p.2 [0,0]),q.1),
        (diskCode q.2.filling.2 (coins p.2 [0,1]),q.2)])).map (originalTrunk ⟨c,p.1⟩)

theorem sphereTrunks_eq {n : ℕ} (c : ST1.F (ST4.size n))
    (p : ST1.MarkTriple (ST1.representative c).1.val × Seeds) :
    sphereTrunks (n := n) (⟨c,p.1⟩,p.2) = trunksAt c (startAt c (startNo c p.2)) p := by
  unfold sphereTrunks sphereBalancedCodes trunksAt descend
  congr 2
  unfold rootBalancedCodes
  rw [centralStart_eq]
  generalize startAt c (startNo c p.2) = t
  cases ho : embeddedCut (⟨c, (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t, t, rfl⟩ :
        S03.MarkedLoop (ST4.size n)) with
  | none =>
    have hq : embeddedCut (markedLoop ⟨n, ((⟨c,p.1⟩,p.2), t)⟩) = none := ho
    simp only [hq]
  | some q =>
    have hq : embeddedCut (markedLoop ⟨n, ((⟨c,p.1⟩,p.2), t)⟩) = some q := ho
    simp only [hq]
    rfl

theorem trunksAt_measurable (h : DiskEncoding) {n : ℕ} (c : ST1.F (ST4.size n))
    (t : ST1.Flag (ST4.size n)) : Measurable (trunksAt c t) := by
  unfold trunksAt
  dsimp only
  generalize embeddedCut (⟨c, (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t, t, rfl⟩ :
        S03.MarkedLoop (ST4.size n)) = o
  cases o with
  | none => exact measurable_const
  | some q =>
    let N := max (S03.diskLoops q.1.filling.2) (S03.diskLoops q.2.filling.2)
    let r : Seeds → (Fin N → Bool) × (Fin N → Bool) := fun u =>
      (fun i => coins u [0,0] i, fun i => coins u [0,1] i)
    have hr : Measurable r :=
      (Measurable.of_eval fun i : Fin N => coins_measurable [0,0] i.val).prodMk
        (Measurable.of_eval fun i : Fin N => coins_measurable [0,1] i.val)
    let g : ST1.MarkTriple (ST1.representative c).1.val ×
        ((Fin N → Bool) × (Fin N → Bool)) → List S19.Trunk := fun p =>
      (descend [(diskCode q.1.filling.2 (P507.extendPrefix p.2.1),q.1),
        (diskCode q.2.filling.2 (P507.extendPrefix p.2.2),q.2)]).map
          (originalTrunk ⟨c,p.1⟩)
    have hg : Measurable g := measurable_from_prod_countable_left fun b =>
      map_measurable c (descend [(diskCode q.1.filling.2 (P507.extendPrefix b.1),q.1),
        (diskCode q.2.filling.2 (P507.extendPrefix b.2),q.2)])
    convert hg.comp (measurable_fst.prodMk (hr.comp measurable_snd)) using 1
    funext p
    have h1 := P507.diskCode_prefix h q.1.filling.2 (coins p.2 [0,0])
      (P507.extendPrefix (r p.2).1) (fun i hi => by
        simp [P507.extendPrefix, r, N, hi])
    have h2 := P507.diskCode_prefix h q.2.filling.2 (coins p.2 [0,1])
      (P507.extendPrefix (r p.2).2) (fun i hi => by
        simp [P507.extendPrefix, r, N, hi])
    simp only [g, Function.comp_apply, h1, h2]

theorem sphereTrunks_measurable (h : DiskEncoding) (n : ℕ) :
    Measurable (sphereTrunks (n := n)) := by
  apply measurable_sigma_prod
  intro c
  simp only [sphereTrunks_eq]
  have hg : Measurable (fun q : (ST1.MarkTriple (ST1.representative c).1.val × Seeds) × ℕ =>
      trunksAt c (startAt c q.2) q.1) :=
    measurable_from_prod_countable_left fun j => trunksAt_measurable h c (startAt c j)
  exact hg.comp (measurable_id.prodMk ((startNo_measurable c).comp measurable_snd))

theorem Gap3_of : CriticalFK.P508.Gap3 := fun h n => sphereTrunks_measurable h n

#print axioms Gap3_of
end CriticalFK.P1255
