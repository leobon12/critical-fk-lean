import CriticalFK.P542Repair
import CriticalFK.I01StatementsActualFamilies
import CriticalFK.P589Surface

/-! P542: an extraction stays an extraction along a subsequence. The one point which is not formal is that the
chart events of the mosaics are eventually constant (`Settled`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.I01

/-- The two events of the mosaic of request h which occur as "from some stage on". -/
def PiecesValid {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (j : ℕ) :
    Prop :=
  ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m, q.Valid (p.scale j) (mosaicRequests h) m

/-- What happens infinitely often happens from some stage on. -/
def Settled {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
    ((∃ᶠ j in atTop, PiecesValid p ω h m j) → ∀ᶠ j in atTop, PiecesValid p ω h m j) ∧
    ((∃ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m) →
      ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m)

section Sets

theorem upper_subseq {A : ℕ → Set ST1.Sphere} (h : SpatialSetLimit A (spatialUpperLimit A)) {r : ℕ → ℕ}
    (hr : StrictMono r) : spatialUpperLimit (fun j => A (r j)) = spatialUpperLimit A := by
  refine Subset.antisymm (iInter_mono fun k => closure_mono ?_) fun y hy => ?_
  · exact iUnion₂_subset fun j hj => subset_iUnion₂_of_subset (r j) (hj.trans (hr.id_le j)) Subset.rfl
  · refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨j, hj, hk⟩ := ((hr.tendsto_atTop.eventually (h ε hε)).and (eventually_ge_atTop k)).exists
    obtain ⟨x, hx, hd⟩ := hj.2 y hy
    exact ⟨x, mem_iUnion₂.2 ⟨j, hk, hx⟩, by rwa [dist_comm]⟩

theorem setLimit_subseq {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} (h : SpatialSetLimit A K) {r : ℕ → ℕ}
    (hr : StrictMono r) : SpatialSetLimit (fun j => A (r j)) K :=
  fun ε hε => hr.tendsto_atTop.eventually (h ε hε)

end Sets

section Primary
variable {Ω : Type} [MeasurableSpace Ω]

def restrictPrimary (p : PrimaryData Ω) (r : ℕ → ℕ) : PrimaryData Ω where
  law := p.law
  scale := p.scale ∘ r
  finite j := p.finite (r j)
  limit := p.limit
  placement ω j := p.placement ω (r j)

theorem frequently_subseq {P : ℕ → Prop} {r : ℕ → ℕ} (hr : StrictMono r) (h : ∀ᶠ j in atTop, P (r j)) :
    ∃ᶠ j in atTop, P j := hr.tendsto_atTop.frequently h.frequently

theorem mosaicLimits_restrict {p : PrimaryData Ω} (hs : Settled p) (h : HasMosaicLimits p) {r : ℕ → ℕ}
    (hr : StrictMono r) : HasMosaicLimits (restrictPrimary p r) := by
  intro q
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h q, hs q] with ω h1 h2
  filter_upwards [h1, h2] with m h1 h2 hadm i hi
  obtain ⟨a, b, c, d⟩ := h1 (h2.2 (frequently_subseq hr hadm)) i hi
  have hu := upper_subseq a hr
  have hc := c.comp hr.tendsto_atTop
  have hd := d.comp hr.tendsto_atTop
  refine ⟨?_, ?_, ?_, ?_⟩
  · change SpatialSetLimit (fun j => retainedCell p (r j) ω q m i)
      (spatialUpperLimit fun j => retainedCell p (r j) ω q m i)
    rw [hu]; exact setLimit_subseq a hr
  · change SpatialSetLimit (fun j => retainedStar p (r j) ω q m i)
      (spatialUpperLimit fun j => retainedCell p (r j) ω q m i)
    rw [hu]; exact setLimit_subseq b hr
  · exact hc.liminf_eq.symm ▸ hc
  · exact hd.liminf_eq.symm ▸ hd

theorem explorationMesh_restrict {p : PrimaryData Ω} (h : ExplorationMesh p) {r : ℕ → ℕ}
    (hr : StrictMono r) : ExplorationMesh (restrictPrimary p r) := by
  have ht := hr.tendsto_atTop
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω
  refine ⟨fun a ε hε => ?_, fun a ε hε v hv => ?_, fun ε hε => ⟨?_, fun a => ?_⟩, fun a ε hε =>
    ht.eventually (hω.2.2.2.1 a ε hε), fun ε hε => ⟨ht.eventually (hω.2.2.2.2 ε hε).1,
    fun a => ht.eventually ((hω.2.2.2.2 ε hε).2 a)⟩⟩
  · obtain ⟨s, hs, h1⟩ := hω.1 a ε hε
    exact ⟨s, hs, ht.eventually h1⟩
  · obtain ⟨h0, t, h1, h2, h3⟩ := hω.2.1 a ε hε v hv
    exact ⟨h0, t, h1, h2, ht.eventually h3⟩
  · obtain ⟨s, hs, h1⟩ := (hω.2.2.1 ε hε).1
    exact ⟨s, hs, ht.eventually h1⟩
  · obtain ⟨s, hs, h1⟩ := (hω.2.2.1 ε hε).2 a
    exact ⟨s, hs, ht.eventually h1⟩

theorem requests_restrict {p : PrimaryData Ω} (h : PrimaryRequests p) {r : ℕ → ℕ}
    (hr : StrictMono r) : PrimaryRequests (restrictPrimary p r) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω a i hai hv
  obtain ⟨face, ε, ε', k, k', t, η, h1, h2, h3, h4, h5⟩ := hω a i hai hv
  exact ⟨face, ε, ε', k, k', t, η, h1, h2, h3, h4, hr.tendsto_atTop.eventually h5⟩

theorem cauchy_restrict {p : PrimaryData Ω} (hs : Settled p) (h : PrimaryObservationCauchy p) {r : ℕ → ℕ}
    (hr : StrictMono r) : PrimaryObservationCauchy (restrictPrimary p r) := by
  intro q
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h q, hs q] with ω h1 h2
  filter_upwards [h1, h2] with m h1 h2 hv i hi ε hε
  obtain ⟨N, hN⟩ := h1 (h2.1 (frequently_subseq (P := PiecesValid p ω q m) hr hv)) i hi ε hε
  exact ⟨N, fun j hj k hk => hN (r j) (hj.trans (hr.id_le j)) (r k) (hk.trans (hr.id_le k))⟩

def cellOf (z : PalmSample) (H : ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val ≃ₜ ST1.Sphere)
    (a : S12.Address) : Set ST1.Sphere :=
  match finiteCaller z a with
  | none => ∅
  | some c => H '' c.disk.cell

theorem cellOf_eq (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell p ω j a = cellOf (p.finite j ω) (p.placement ω j) a := by
  unfold finitePrimaryCell cellOf
  split <;> rename_i h <;> rw [h]

theorem cell_restrict (p : PrimaryData Ω) (r : ℕ → ℕ) (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (restrictPrimary p r) ω j a = finitePrimaryCell p ω (r j) a := by
  rw [cellOf_eq, cellOf_eq]; rfl

def readOf (z : PalmSample) (P : ℝ) (q : ℕ) : ℝ :=
  match finiteCaller z ((Encodable.decode (α := S12.Address) q.unpair.1).getD []) with
  | none => 0
  | some c => callerPath z.2.1 c P
      (Real.toNNReal (((Encodable.decode (α := ℚ) q.unpair.2).getD 0 : ℚ) : ℝ)) 0

theorem readOf_eq (p : PrimaryData Ω) (j : ℕ) (ω : Ω) (q : ℕ) :
    primaryFiniteRead p j ω q = readOf (p.finite j ω) (p.scale j) q := by
  unfold primaryFiniteRead readOf
  dsimp only
  split <;> rename_i h <;> rw [h]

theorem finiteRead_restrict (p : PrimaryData Ω) (r : ℕ → ℕ) (j : ℕ) :
    primaryFiniteRead (restrictPrimary p r) j = primaryFiniteRead p (r j) := by
  funext ω q
  rw [readOf_eq, readOf_eq]; rfl

theorem cells_restrict {p : PrimaryData Ω} (h : PrimaryCellComparison p) {r : ℕ → ℕ}
    (hr : StrictMono r) : PrimaryCellComparison (restrictPrimary p r) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω
  refine ⟨fun a ε hε => ?_,
    fun ε hε => hr.tendsto_atTop.eventually (hω.2 ε hε)⟩
  simp only [cell_restrict]
  exact hr.tendsto_atTop.eventually (hω.1 a ε hε)

theorem labels_restrict {p : PrimaryData Ω} (h : PrimaryLabels p) {r : ℕ → ℕ}
    (hr : StrictMono r) : PrimaryLabels (restrictPrimary p r) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω a
  obtain ⟨h1, h2, h3, h4⟩ := hω a
  exact ⟨h1.comp hr.tendsto_atTop, fun i => (h2 i).comp hr.tendsto_atTop, h3, h4.comp hr.tendsto_atTop⟩

theorem joint_restrict {p : PrimaryData Ω} (h : S12.L7_2_joint_repaired (primaryExperiment p)) {r : ℕ → ℕ}
    (hr : StrictMono r) : S12.L7_2_joint_repaired (primaryExperiment (restrictPrimary p r)) := by
  obtain ⟨⟨a, b, c, d, e⟩, f, g, i, k⟩ := h
  have hread : ∀ n, (primaryExperiment (restrictPrimary p r)).finiteRead n =
      (primaryExperiment p).finiteRead (r n) := finiteRead_restrict p r
  refine ⟨⟨fun n => a (r n), b, fun n => c (r n), d, fun n φ hφ hb => ?_⟩, fun n => ?_, g, i, k⟩
  · simp only [hread]
    exact (e n φ hφ hb).comp hr.tendsto_atTop
  · rw [hread]; exact f (r n)

end Primary

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

/-- The clauses which both kinds of extractions share. -/
theorem core_restrict {p : PrimaryData Ω} (hs : Settled p) {r : ℕ → ℕ} (hr : StrictMono r)
    (h : S12.D7_1 (primaryExperiment p) ∧ S12.L7_2_encoding_repaired (primaryExperiment p) ∧
      S12.L7_2_mesh_exact (primaryExperiment p) ∧
      S12.L7_2_joint_repaired (primaryExperiment p) ∧ PrimaryCellComparison p ∧ PrimaryLabels p ∧
      ExplorationMesh p ∧ PrimaryCellsFill p ∧ PrimaryRequests p ∧ PrimaryObservationCauchy p) :
    let p' := restrictPrimary p r
    S12.D7_1 (primaryExperiment p') ∧ S12.L7_2_encoding_repaired (primaryExperiment p') ∧
      S12.L7_2_mesh_exact (primaryExperiment p') ∧
      S12.L7_2_joint_repaired (primaryExperiment p') ∧ PrimaryCellComparison p' ∧ PrimaryLabels p' ∧
      ExplorationMesh p' ∧ PrimaryCellsFill p' ∧ PrimaryRequests p' ∧ PrimaryObservationCauchy p' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, joint_restrict h4 hr, cells_restrict h5 hr, labels_restrict h6 hr,
    explorationMesh_restrict h7 hr, h8, requests_restrict h9 hr, cauchy_restrict hs h10 hr⟩

theorem fullLoop_subseq {x : ℕ → S09.FiniteSample} {y : S09.SphereSample}
    {H : ∀ n, S09.Source (x n) ≃ₜ ST3.Sphere} (h : S09.FullLoopComparison x y H) {r : ℕ → ℕ}
    (hr : StrictMono r) : S09.FullLoopComparison (fun n => x (r n)) y (fun n => H (r n)) := by
  obtain ⟨η, h1, h2⟩ := h
  exact ⟨fun n => η (r n), fun n => h1 (r n), fun ε hε => hr.tendsto_atTop.eventually (h2 ε hε)⟩

theorem finiteWeakly_subseq {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere}
    (h : S09.FiniteWeakly μ ν) {r : ℕ → ℕ} (hr : StrictMono r) : S09.FiniteWeakly (fun n => μ (r n)) ν :=
  ⟨fun n => h.1 (r n), h.2.1, fun f hf hb => (h.2.2 f hf hb).comp hr.tendsto_atTop⟩

theorem spatial_restrict {x : RawSurfaceData Ω} {ω : Ω} (h : x.SpatialComparison ω) {r : ℕ → ℕ}
    (hr : StrictMono r) : (x.restrict r).SpatialComparison ω := by
  have ht := hr.tendsto_atTop
  obtain ⟨h1, h2, h3, h4, h5, ⟨η, h6, h7⟩, ⟨H, θ, a, b, c, d, e, f, g, i, k, l⟩, h9⟩ := h
  exact ⟨fun j => h1 (r j), fun ε hε => ht.eventually (h2 ε hε), finiteWeakly_subseq h3 hr,
    fullLoop_subseq h4 hr, fun i => (h5 i).comp ht, ⟨fun j => η (r j), fun j => h6 (r j), h7.comp ht⟩,
    ⟨fun j => H (r j), fun j => θ (r j), fun j => a (r j), fun ε hε => ht.eventually (b ε hε),
      finiteWeakly_subseq c hr, fullLoop_subseq d hr, fun j => e (r j), f.comp ht, fun s => (g s).comp ht,
      fun s => (i s).comp ht, fun s => (k s).comp ht, l.comp ht⟩, h9.comp ht⟩

theorem neutral_restrict {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (r : ℕ → ℕ) :
    IsNeutralEmbedding (x.restrict r) := by
  obtain ⟨hp, hm, -, q, hq, he⟩ := P589.surface_core κ x hx
  have hj := P589.measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x)
    hm (P589.neutralPast_not_dirac κ x hx) (q.comap Prod.fst measurable_fst) he
  let G : S12.PrimaryInput × (ℕ → UnmarkedSample) → S12.PrimaryInput × (ℕ → UnmarkedSample) :=
    fun v => (v.1, fun j => v.2 (r j))
  have hG : Measurable G := measurable_fst.prodMk
    (Measurable.of_eval fun j => (measurable_pi_apply (r j)).comp measurable_snd)
  have hGid : Measurable (Prod.map G (id : EmbeddedPart → EmbeddedPart)) := hG.prodMap measurable_id
  refine ⟨q, hq, ?_⟩
  have e1 : (x.restrict r).primary.law.map
      (fun ω => (neutralPast (x.restrict r) ω, embeddedPart (x.restrict r) ω)) =
      (x.primary.law.map fun ω => (neutralPast x ω, embeddedPart x ω)).map (Prod.map G id) := by
    rw [AEMeasurable.map_map_of_aemeasurable hGid.aemeasurable hj]; rfl
  have e2 : (x.restrict r).primary.law.map (neutralPast (x.restrict r)) =
      (x.primary.law.map (neutralPast x)).map G := by
    rw [Measure.map_map hG hm]; rfl
  rw [e1, e2, he]
  have : IsProbabilityMeasure (x.primary.law.map (neutralPast x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  ext A hA
  rw [Measure.map_apply hGid hA, Measure.compProd_apply (hGid hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hG]
  rfl

/-- An extraction of either kind stays an extraction along a subsequence. -/
theorem surface_restrict {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (hs : Settled x.primary) {r : ℕ → ℕ} (hr : StrictMono r) :
    IsSurface (κ.restrict r) (x.restrict r) := by
  have hn := neutral_restrict hx r
  have hX := P589.surface_clause hx
  cases κ with
  | free =>
    obtain ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6, h7, h8, h9⟩, h10, -⟩ := hx
    refine ⟨⟨⟨⟨h1.comp hr.tendsto_atTop, fun j => h2 (r j), core_restrict hs hr h3⟩,
      mosaicLimits_restrict hs h4 hr⟩, h5, h6, h7, h8, ?_⟩, fun j => h10 (r j), hn, hX⟩
    filter_upwards [h9] with ω hω using spatial_restrict hω hr
  | unit n =>
    obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hx
    refine ⟨⟨h0.comp hr.tendsto_atTop, ?_, fun j => h2 (r j), core_restrict hs hr h3⟩,
      mosaicLimits_restrict hs h4 hr, h5, h6, h7, h8, h9, ?_, fun j => h11 (r j), hn, hX⟩
    · change x.primary.scale ∘ r = _; rw [h1]; rfl
    · filter_upwards [h10] with ω hω using spatial_restrict hω hr

end Surface
end CriticalFK.P542
