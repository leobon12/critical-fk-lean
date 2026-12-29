import CriticalFK.P1413Null
import CriticalFK.P1413Unique
import CriticalFK.P548Metric
import CriticalFK.P522Plan
import CriticalFK.F12S01Sphere
import CriticalFK.P35Slab
import CriticalFK.P46VInputs
import CriticalFK.P47Limit
import CriticalFK.P47Normalization
import CriticalFK.P48Pullback
import CriticalFK.P43LateralMoment
import CriticalFK.P49Scalar
import CriticalFK.P49ThreeConvergenceFactor
import CriticalFK.P51Main
import CriticalFK.P52DerivativeCylinder
import CriticalFK.P52NullSets
import CriticalFK.P05Ceiling
import CriticalFK.P54
import CriticalFK.P266Setup

/-! P1413: `P522.Gap6`: for fixed ends in a fixed open set W the minimizing path of the metric of an ordinary extraction
is almost surely unique. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1413

/-- Countably many patches inside an open set, one around each compact subset. -/
theorem exists_patches {G : Set ℂ} (hG : IsOpen G) : ∃ V : ℕ → Window,
    (∀ n, IsCompact (closure (points (V n))) ∧ closure (points (V n)) ⊆ G) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ G → ∃ n, K ⊆ points (V n) := by
  have : LocallyCompactSpace G := hG.locallyCompactSpace
  let F : CompactExhaustion G := CompactExhaustion.choice G
  refine ⟨fun n => ⟨Subtype.val '' interior (F n), hG.isOpenMap_subtype_val _ isOpen_interior⟩, fun n => ?_,
    fun K hK hKG => ?_⟩
  · have hc : IsCompact (Subtype.val '' F n : Set ℂ) := (F.isCompact n).image continuous_subtype_val
    have hs : closure (Subtype.val '' interior (F n) : Set ℂ) ⊆ Subtype.val '' F n :=
      closure_minimal (image_mono interior_subset) hc.isClosed
    exact ⟨hc.of_isClosed_subset isClosed_closure hs, hs.trans (by rintro _ ⟨z, -, rfl⟩; exact z.2)⟩
  · have hK' : IsCompact (Subtype.val ⁻¹' K : Set G) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])
    obtain ⟨n, hn⟩ := F.exists_superset_of_isCompact hK'
    exact ⟨n + 1, fun z hz => ⟨⟨z, hKG hz⟩, F.subset_interior_succ n (hn hz), rfl⟩⟩

/-- Uniqueness among the paths in one patch. -/
theorem patch_unique (h26 : S01.P2_6) (hends : S01.P2_6_ends) (h22 : S01.L2_2) (h28 : S01.L2_8) (h9 : S01.P2_9)
    {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    {x : I01.OrdinaryData Ω} (hx : I01.IsOrdinaryExtraction x) {W : Set I01.prototypeChart.1}
    (p q : I01.prototypeChart.1) {V : Window} (hK : IsCompact (closure (points V)))
    (hV : closure (points V) ⊆ points S01.sampledPlaneWindow) (hVW : {z : I01.prototypeChart.1 | z.1 ∈ (V : Set ℂ)} ⊆ W) :
    ∀ᵐ ω ∂x.law, ∀ (L : ℝ) (γ γ' : C(ℝ, I01.prototypeChart.1)),
      S18.ArcGeodesic (x.metric ξ D ω) W p q L γ → S18.ArcGeodesic (x.metric ξ D ω) W p q L γ' →
      range γ ⊆ {z | z.1 ∈ (V : Set ℂ)} → range γ' ⊆ {z | z.1 ∈ (V : Set ℂ)} → γ = γ' := by
  by_cases hpq : p.1 ∈ (V : Set ℂ) ∧ q.1 ∈ (V : Set ℂ)
  swap
  · refine ae_of_all _ fun ω L γ γ' h _ hγ _ => (hpq ⟨?_, ?_⟩).elim
    · have := hγ ⟨0, rfl⟩; rwa [h.2.1] at this
    · have := hγ ⟨L, rfl⟩; rwa [h.2.2.1] at this
  obtain ⟨hp, hq⟩ := hpq
  have hVO : V ≤ I01.prototypeChart.1 := subset_closure.trans hV
  have hne : (points V).Nonempty := ⟨_, hp⟩
  obtain ⟨ρ, hρ⟩ := P40.exists_pin V hne
  have : Nonempty V := ⟨⟨_, hp⟩⟩
  let e : ℕ → V := TopologicalSpace.denseSeq V
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq V
  obtain ⟨hQ, hac⟩ := class_locallyAC (V := V) ρ hρ
  have hlen := (P02.L2_10_of.2 ξ D hD).1.local_length _ V _ hac
  have hno : ∀ᵐ k ∂S15.ordinaryHeightLaw V ρ, ∀ (n : ℕ) (s : ℚ), 0 < (s : ℝ) →
      Metric.closedBall (TopologicalSpace.denseSeq ℂ n) (3 * (s : ℝ)) ⊆ (V : Set ℂ) →
      p.1 ∉ Metric.closedBall (TopologicalSpace.denseSeq ℂ n) (3 * (s : ℝ)) →
      S02.localMetric ξ D V k ∉ tieSet e (TopologicalSpace.denseSeq ℂ n) s ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun s => ?_
    refine eventually_imp_distrib_left.2 fun hs => eventually_imp_distrib_left.2 fun hc =>
      eventually_imp_distrib_left.2 fun hpc => ?_
    exact tie_null hD ρ hK (hV.trans P54.sampledWindow_le_deleted) hρ hs hc he hpc
  have hall := ordinary_ac h26 hends h22 h28 ρ hK hV hne hρ hx (hlen.and hno)
  filter_upwards [hall, P548.ordinary_metric h9 hD hx (O := V) hVO] with ω h1 h2 L γ γ' h h' hγ hγ'
  exact eq_of_no_tie h2.1 h h' hVO hVW hγ hγ' h1.1 h2.2 he hp hq
    fun n s hs hc hpc ht => h1.2 n s hs hc hpc ((mem_tieSet he h1.1).2 ht)

theorem gap6 (h26 : S01.P2_6) (hends : S01.P2_6_ends) (h22 : S01.L2_2) (h28 : S01.L2_8) (h9 : S01.P2_9) : P522.Gap6 := by
  intro ξ D hD Ω _ _ x v hv
  have hG : IsOpen (Subtype.val '' v.W : Set ℂ) :=
    I01.prototypeChart.1.isOpen.isOpenMap_subtype_val _ hv.2.1
  obtain ⟨V, hV, hcover⟩ := exists_patches hG
  have hGO : (Subtype.val '' v.W : Set ℂ) ⊆ points S01.sampledPlaneWindow := by
    rintro _ ⟨z, -, rfl⟩; exact z.2
  have h := ae_all_iff.2 fun n => patch_unique h26 hends h22 h28 h9 hD x.property.1 (W := v.W) v.p₀ v.p₁ (hV n).1
    ((hV n).2.trans hGO) fun z hz => by
      obtain ⟨y, hy, e⟩ := (hV n).2 (subset_closure hz)
      rwa [← Subtype.ext e]
  filter_upwards [h] with ω hω γ γ' hγ hγ'
  obtain ⟨n, hn⟩ := hcover (Subtype.val '' range γ ∪ Subtype.val '' range γ') ((compact_range hγ).union (compact_range hγ'))
    (union_subset (image_mono hγ.2.2.2.1) (image_mono hγ'.2.2.2.1))
  exact hω n _ γ γ' hγ hγ' (fun z hz => hn (Or.inl ⟨z, hz, rfl⟩)) fun z hz => hn (Or.inr ⟨z, hz, rfl⟩)

/-- **P522, Gap 6**, without hypotheses. The inputs on the sphere field are proved steps of Section 2. -/
theorem Gap6_of : CriticalFK.P522.Gap6 := by
  have hs : ST2.SubcriticalSetupAll := P266.Setup.setup_all
  have e21 : S01.E2_1 := P35.critical_measure
  have l25 : S01.L2_5 := P47.L2_5_of e21
  have e25 : S01.E2_5 := P47.E2_5_of l25
  have us : S01.U2_4_Scalar := P49.U2_4_Scalar_of e25 P43.U2_1_Lateral_of l25
  have p26 : S01.P2_6 := P49.P2_6_factored_of hs F12.L2_3_of l25 e25 us P48.U2_4_Pullback_of
  have pe : S01.P2_6_ends := P46.compact_chart_end_law p26
  have l22 : S01.L2_2 := P46.compact_chart_local_limits
  have ud : S01.U2_5_DerivativeCylinder := P52.U2_5_DerivativeCylinder_of l22 P05.U2_1_Ceiling_proved
  have l28 : S01.L2_8 := P51.L2_8_of P35.translated_slab_ac ud (P52.U2_5_NullSets_of l22) e21 e25 F12.E2_3_of
  exact gap6 p26 pe l22 l28 (P54.P2_9_of p26 pe l28 l22 ud)

end CriticalFK.P1413
#print axioms CriticalFK.P1413.Gap6_of
#print axioms CriticalFK.P1413.gap6
#print axioms CriticalFK.P1413.patch_unique
#print axioms CriticalFK.P522.Gap6
