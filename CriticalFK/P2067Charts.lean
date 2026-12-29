import CriticalFK.P1994
import CriticalFK.P2067Normal

/-! P2067: **the charts which occur are normal** (`P2067.ChartsNormal`, the stronger form of `P1622.Gap5`). The code of `P1629.one_mark` is normal (`normal_of`, lines of P1629), and the clause `P1629.Normal` goes
through the assembly of the compiler (P1629), the choice of codes of positive mass (P865) and the choice of buffers (P1994). The proofs are those of these files. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2067
open P1629 P1994 P596
open I01 P873 P865
open P872 (Cut InteriorSeeds ringBlock)

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The code of a mark of the schedule is normal. -/
theorem normal_of {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} {h : ℕ} {m : MosaicMarks} (hq : NormalQ (mosaicRequests h))
    (hfill : ∀ᶠ j in atTop, FilledAt (p.finite j ω) (p.scale j) (mosaicRequests h) m)
    (hE : ∀ i r, (mosaicRequests h)[i]? = some r → r.isChunk = true → Escapes p ω b.protection h m i r) {c : FiniteChartCode}
    (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m ∧ retainedChartCode p b j ω h m = c) : Normal c := by
  obtain rfl : c.key.requests = h := by
    obtain ⟨j, -, hj⟩ := hc.exists
    rw [← hj]; rfl
  have hreal : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m := hc.mono fun _ hj => hj.1
  refine ⟨hq, ?_, ?_⟩
  · obtain ⟨j, j1, j2⟩ := (hreal.and hfill).exists
    exact names_normal hq ⟨_, _, _, j1, j2⟩
  · have hl : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r → isRing r = true →
        ∀ q, (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[i]? = some q → ∃ (t : ℕ) (n : S12.Address) (s : ℕ) (d : _),
          (mosaicRequests c.key.requests)[t]? = some (MosaicRequest.terminal n .start) ∧ Under (child r.address s) n ∧ mosaicCaller (p.finite j ω) n = some d ∧
            0 < (mosaicTrace (p.finite j ω) n).length ∧ ∃ v ∈ P875.sliceLabels q false, v ∈ d.disk.boundary := by
      refine eventually_getElem fun i r hr => ?_
      by_cases hring : isRing r = true
      · obtain ⟨t, n, k1, k2, -, k3⟩ := hE i r hr (by cases r <;> simp_all [isRing, MosaicRequest.isChunk])
        obtain ⟨s, hs⟩ := k2 hring
        filter_upwards [k3 0] with j ⟨d, d1, d2, T, d3, d4⟩ _ q hq'
        obtain ⟨v, hv⟩ := Finset.card_pos.1 d3
        obtain ⟨v1, q', v2, v3⟩ := d4 v hv
        obtain rfl : q = q' := Option.some.inj (hq'.symm.trans v2)
        exact ⟨t, n, s, d, k1, hs, d1, d2, v, v3, v1⟩
      · exact .of_forall fun j h => absurd h hring
    obtain ⟨j, j1, j2⟩ := (hreal.and hl).exists
    exact links_of j1 hq fun i r q hr hring hq' => j2 i r hr hring q hq'
end one

/-- `I01.FiniteChartCompilation` with normal codes. -/
def NormalCompilation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law, CleanAt p b ω → P550.SupportedCharts p b ω fun c => c.Compilable ∧ c.Absorbs ∧ Normal c

/-- As `P1629.FiniteChartCompilation_plan`. -/
theorem NormalCompilation_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (h1 : P1629.Gap1) (h2 : P1629.Gap2) (h3 : P1629.Gap3) (h4 : P1629.Gap4) (h5 : P1629.Gap5) (h6 : P1629.Gap6) (h7 : P1629.Gap7) (h8 : P1629.Gap8) (h9 : P1629.Gap9) (h10 : P1629.Gap10) (h11 : P1629.Gap11)
    (h12 : P1629.Gap12) (h13 : P1629.Gap13) (h14 : P1629.Gap14) (h0 : CriticalFK.P1682.Gap2)
    (r1 : P1335.LevelFact) (r2 : P1335.OrderFact) (r3 : P1335.RingFact) (r4 : P1335.NearFact) (r5 : P1335.SwapFact) (r6 : P1335.KernelFact) (r7 : P1335.CentralFact)
    (q1 : CriticalFK.P1158.Gap1) (q2 : CriticalFK.P1158.Gap2) (q3 : CriticalFK.P1158.Gap3) (q4 : CriticalFK.P1158.Gap4) (q5 : CriticalFK.P1158.Gap5)
    (q6 : CriticalFK.P1158.Gap6) (q7 : CriticalFK.P1158.Gap7) : NormalCompilation := by
  have hG : MacroPieces := ⟨CriticalFK.P1733.Gap1_of, h0, CriticalFK.P1735.Gap3_of, CriticalFK.P1736.Gap4_of hT hF, CriticalFK.P1737.Gap5_of hT hF, CriticalFK.P1738.Gap6_of hT hF⟩
  have hf : SpreadFree := h11 r1 r2 r3 r4 r5 r6 r7
  have hR : RingSpread := ringSpread_of hf (h13 q1 q2 q3 q4 q5 q6 q7 h12 hf)
  intro Ω _ p hp hm B b hb
  have he := extr_of hp hm
  obtain ⟨δ, hδ, hmar⟩ := P537.exists_margin hb
  filter_upwards [supplies hp hm, h1 Ω p he, h2 hT hF Ω p he, coreSupply_of hT hF he, typical_ae hT hF hG h4 h5 h6 hR h14 hp hm b hb]
    with ω ⟨hS, r1, r2⟩ r3 r4 r5 hY hcl
  obtain ⟨N, L, L', hN, hL, hL', hu⟩ := h3 Ω p ω hS r1 r2 r3 (pathSupply_of hS r4) r5 (δ / 4) (by positivity) B b.protection fun a => (hb.1 a).2.1.isClosed
  obtain ⟨hQ, hfill⟩ := syntax_of N L L' hN (hL.mono fun _ _ _ _ => trivial) (hL'.mono fun _ _ _ _ => trivial)
  have hreq := requests_code (blocks N L L')
  have hae : ∀ᵐ u ∂seedsLaw, ∃ c : FiniteChartCode, (c.Compilable ∧ c.Absorbs ∧ Normal c) ∧
      (limitRetention p b ω (code (blocks N L L')) (u, joinedRanks (blocks N L L'))).Complete b ∧
      (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω (code (blocks N L L')) (u, joinedRanks (blocks N L L'))) a) ∧
      ∀ᶠ j in atTop, (finiteRetention p b j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L'))).Complete b ∧
        finiteProtectionCovered p b j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) ∧
        c.Realized (p.finite j ω) (p.scale j) (u, joinedRanks (blocks N L L')) ∧
        retainedChartCode p b j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) = c := by
    filter_upwards [P872.interior_ae, P872.slice_ae hY (joinedRanks (blocks N L L'))] with u hu0 T
    obtain ⟨u1, u2⟩ := hu u hu0
    have ha : eventuallyAdmissible p ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) := u1.mono fun _ hj => hj.1
    have hs := P872.smallNear_of_cells hS.flags (T.limits _) hδ ha (u1.mono fun _ hj => hj.2)
    obtain ⟨c1, c2⟩ := (hs.mono (subset_univ _)).complete hb hmar
    have hfl : ∀ᶠ j in atTop, FilledAt (p.finite j ω) (p.scale j) (mosaicRequests (code (blocks N L L'))) (u, joinedRanks (blocks N L L')) := by
      rw [hreq]
      filter_upwards [u1, hL.eventually, hL'.eventually] with j j1 j2 j3
      exact hfill _ _ u j2 j3 j1.1
    obtain ⟨c, c3, c4, c5, c6, c7⟩ := one_mark h7 h8 h9 h10 hb hcl T (hreq ▸ hQ) ha hfl (hreq ▸ u2) c1 c2
    exact ⟨c, ⟨c3, c4, normal_of (hreq ▸ hQ) hfl (hreq ▸ u2) (c7.mono fun _ hj => hj.2.2)⟩, c5, c6, c7⟩
  obtain ⟨E, hE, hpos, H⟩ := P872.support_of_ae (Q := fun m => ∃ c : FiniteChartCode, (c.Compilable ∧ c.Absorbs ∧ Normal c) ∧
    (limitRetention p b ω (code (blocks N L L')) m).Complete b ∧
    (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω (code (blocks N L L')) m) a) ∧
    ∀ᶠ j in atTop, (finiteRetention p b j ω (code (blocks N L L')) m).Complete b ∧ finiteProtectionCovered p b j ω (code (blocks N L L')) m ∧
      c.Realized (p.finite j ω) (p.scale j) m ∧ retainedChartCode p b j ω (code (blocks N L L')) m = c) (joinedRanks (blocks N L L')) hae
  exact ⟨_, E, hE, hpos, H⟩

theorem NormalCompilation_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.I01.PrimaryExtractionExists) (h4 : CriticalFK.I01.MosaicLimitsExist) :
    NormalCompilation :=
  NormalCompilation_plan h1 h2 CriticalFK.P1792.Gap1_of CriticalFK.P1798.Gap2_of CriticalFK.P1799.Gap3_of (@CriticalFK.P1800.Gap4_of h1 h2) (@CriticalFK.P1801.Gap5_of h1 h2) (@CriticalFK.P1802.Gap6_of h1 h2) CriticalFK.P1803.Gap7_of CriticalFK.P1804.Gap8_of CriticalFK.P1805.Gap9_of CriticalFK.P1793.Gap10_of (@CriticalFK.P1794.Gap11_of h3 h4) CriticalFK.P1795.Gap12_of (@CriticalFK.P1796.Gap13_of h1 h2) (@CriticalFK.P1797.Gap14_of h1 h2)
    CriticalFK.P1734.twoSides_closed CriticalFK.P1777.Gap1_of CriticalFK.P1778.Gap2_of CriticalFK.P1779.Gap3_of CriticalFK.P1780.Gap4_of CriticalFK.P1781.Gap5_of CriticalFK.P1782.Gap6_of
    CriticalFK.P1335.Central_of CriticalFK.P1612.Gap1_of CriticalFK.P1613.Gap2_of CriticalFK.P1614.Gap3_of CriticalFK.P1615.Gap4_of CriticalFK.P1616.Gap5_of CriticalFK.P1617.Gap6_of CriticalFK.P1618.Gap7_of

/-- As `P1994.supply`, for normal codes. -/
theorem normal_supply {Ω : Type} [MeasurableSpace Ω] (h1 : NormalCompilation) (h2 : U7_11a) (h3 : P596.Gap3) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated) (hr : (interior (reserveRegion b)).Nonempty) :
    ∀ᵐ ω ∂x.primary.law, CleanAt x.primary b ω → P550.SupportedCharts x.primary b ω fun c => (c.Separable ∧ c.HasReservoir) ∧ Normal c := by
  have := (P589.SurfaceInputMeasurable_of κ Ω x hx).1
  obtain ⟨U, hU, hne, hsub⟩ := exists_free b hr
  have hs := shrink_separated hb isClosed_closure hsub
  cases κ with
  | unit n =>
    have g2 : ∀ᵐ ω ∂x.primary.law, CleanAt x.primary b ω → P550.SupportedCharts x.primary b ω fun c => (c.Compilable ∧ c.Absorbs ∧ Normal c) ∧ c.HasReservoir := by
      filter_upwards [h1 Ω x.primary (Or.inr ⟨n, hx.1⟩) hx.2.1 B _ hs, room_unit hx.1] with ω k1 k2 hc
      exact add_reservoir k2 hU hne (k1 (shrink_clean hc))
    filter_upwards [P865.Products.supported_positive x.primary b (fun c hc => ⟨hc.1.1, hc.1.2.1⟩) g2] with ω hω hc
    refine (hω hc).mono _ _ _ fun c hc => ?_
    obtain ⟨⟨⟨hcomp, habs, hn⟩, hres⟩, i, rfl, hi⟩ := hc
    obtain ⟨k1, k2⟩ := h3 n Ω x.primary hx.1 hx.2.1 B b hb i hi
    exact ⟨⟨⟨hcomp, k1, ⟨⟨k2, P865.Products.groups_of_law _ b i hcomp hi⟩, P865.Products.terminals_of_law _ b i hcomp hi⟩, habs⟩, hres⟩, hn⟩
  | free =>
    have hp : IsMarkedPrimaryExtraction x.primary := hx.1.1
    filter_upwards [P865.Products.supported_positive x.primary _ (fun c hc => ⟨hc.1, hc.2.1⟩) (h1 Ω x.primary (Or.inl hp.1) hp.2 B _ hs), room_marked hp] with ω hω hR hc
    refine (add_reservoir hR hU hne (hω (shrink_clean hc))).mono _ _ _ fun c hc => ?_
    obtain ⟨⟨⟨hcomp, habs, hn⟩, i, rfl, hi⟩, hres⟩ := hc
    have k1 := I01.L7_11_split_of h2 Ω x.primary B _ (noAtoms Ω) hs hp i
    have k2 := P553.U7_11a_first_of Ω x.primary B _ (noAtoms Ω) hs hp i
    have : (ae ((chartProjections x.primary _ (noAtoms Ω)).law i)).NeBot := ae_neBot.2 hi
    obtain ⟨z, hz₁, hz₂⟩ := (k1.and k2).exists
    exact ⟨⟨⟨hcomp, hz₁, ⟨⟨hz₂, P865.Products.groups_of_law _ _ i hcomp hi⟩, P865.Products.terminals_of_law _ _ i hcomp hi⟩, habs⟩, hres⟩, hn⟩

/-- As `P1994.good_charts`. -/
theorem normal_charts {Ω : Type} [MeasurableSpace Ω] (h1 : NormalCompilation) (h2 : U7_11a) (h3 : P596.Gap3) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (g : ReadChart) {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∀ᵐ ω ∂x.primary.law, ∃ e : LocalChartType, Normal e.1 ∧ mosaicMarkLaw {u | P598.Good g x K W e (ω, u)} ≠ 0 := by
  have := (P589.SurfaceInputMeasurable_of κ Ω x hx).1
  obtain ⟨hf, hc⟩ := P865.Products.surface_measurable hx
  choose β hβ _ hbuf hin _ hfree hclean using fun A : Shell => P865.exists_clean x.primary hf hc A.buffers A.separated one_pos
  have h1 := ae_all_iff.2 fun A : Shell => normal_supply h1 h2 h3 hx 1 (β A) (hβ A) (hfree A A.room)
  filter_upwards [h1, ae_all_iff.2 hclean] with ω h1 h2
  let G := gaugeMap g (x.sphere ω).1
  obtain ⟨A, a1, a2⟩ := exists_shell (H := G.symm '' (IGBlueprint.pt '' K)) (T := G.symm '' (IGBlueprint.pt '' W))
    ((hK.image OnePoint.continuous_coe).image G.symm.continuous)
    (G.symm.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap W hW)) (image_mono (image_mono hKW))
    ⟨G.symm (OnePoint.infty : ST1.Sphere), by
      rintro ⟨_, ⟨w, _, rfl⟩, he⟩
      exact OnePoint.coe_ne_infty w (G.symm.injective he)⟩
  obtain ⟨h, E, _, hpos, H⟩ := h1 A (h2 A)
  let D : FiniteChartCode → Set MosaicMarks := fun c => {m | ((c.Separable ∧ c.HasReservoir) ∧ Normal c) ∧ c.key.requests = h ∧
    ∀ᶠ j in atTop, (finiteRetention x.primary (β A) j ω h m).Complete (β A) ∧
      finiteProtectionCovered x.primary (β A) j ω h m ∧ c.Realized (x.primary.finite j ω) (x.primary.scale j) m ∧
      retainedChartCode x.primary (β A) j ω h m = c}
  have hE : E ⊆ ⋃ c, D c := by
    intro m hm
    obtain ⟨c, hc, _, _, hj⟩ := H m hm
    exact mem_iUnion.2 ⟨c, hc, P550.stable_code_requests _ _ ω h m c (hj.mono fun _ h => h.2.2.2), hj⟩
  obtain ⟨c, hc⟩ : ∃ c, mosaicMarkLaw (D c) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hpos.1.ne' (measure_mono_null hE (measure_iUnion_null hn))
  obtain ⟨m₀, hm₀⟩ := nonempty_of_measure_ne_zero hc
  obtain ⟨j₀, hj₀⟩ := hm₀.2.2.exists
  have hB : c.blocks = 1 := blocks_eq hj₀.2.2.2
  refine ⟨⟨c, Fin.cast hB.symm 0⟩, hm₀.1.2, fun h0 => hc (measure_mono_null ?_ h0)⟩
  rintro m ⟨⟨hs, -⟩, hr, hj⟩
  subst hr
  refine ⟨⟨hs.1, stable_of (hj.mono fun _ h => h.2.2.1), protects_of g x (hj.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) 0 _ rfl
    (a1.trans (hin A 0))⟩, hs.2, places_inside g (hj.mono fun _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) 0 _ rfl hW ?_⟩
  rw [hbuf A]
  exact a2

/-- **`P2067.ChartsNormal`**: good charts with normal codes exist on surfaces of every kind. -/
theorem ChartsNormal_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.I01.PrimaryExtractionExists)
    (h4 : CriticalFK.I01.MosaicLimitsExist) : CriticalFK.P2067.ChartsNormal := by
  intro κ Ω _ _ x T F L hx K W hK hKW _
  refine ⟨fun e => {p | Normal e.1 ∧ P598.Good .marks x K _ e p}, fun e => ⟨fun ⟨_, hp⟩ => hp.1, ?_, fun _ h => h.2⟩, ?_⟩
  · by_cases hn : Normal e.1
    · simpa only [hn, true_and] using good_measurable hx.1 .marks hK _ e
    · simp only [hn, false_and, ofPred_false, MeasurableSet.empty]
  · filter_upwards [normal_charts (NormalCompilation_of h1 h2 h3 h4) (P1630.U7_11a_of h1 h2) (P1630.Gap3_of h1 h2) hx.1 .marks hK W.isOpen hKW] with ω ⟨e, he, h⟩
    refine ⟨e, ?_⟩
    simp only [he, true_and]
    exact h

end CriticalFK.P2067
#print axioms CriticalFK.P2067.ChartsNormal_of
