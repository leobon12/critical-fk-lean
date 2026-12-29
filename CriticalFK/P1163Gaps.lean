import CriticalFK.P1163Parts

/-! P1163: the pieces from which `P594.Gap7` follows. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1163
open I01

/-- A piece of a caller below e (or of e itself) contains a whole flag. -/
def Holds (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (e : S12.Address) : Prop :=
  ∃ p ∈ finiteMosaicPieces x P c.key.requests m, (∀ t u, p.request ≠ .central t u) ∧
    (p.request.address = e ∨ P594.Above e p.request.address) ∧
    ∃ t : ST1.Flag (ST4.size x.1),
      Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ p.cell

/-! `palmWeight P x ≠ 0` holds almost surely for both finite laws: the start flag has the right
type and the central ring has two sides of comparable positive length. -/

/-- The steps of a named caller (finite, no limit). Each step lies in a sweep of the caller, or
comes after a terminal of the caller, or is designated or a bridge; in the last case the
detached disk is a named caller, up to disks with a bounded number of triangles. -/
def Tiling : Prop :=
  ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks), 1 < P → palmWeight P x ≠ 0 →
    c.Realized x P m → ∀ e ∈ names c, (e = [] ∨ e = [0] ∨ Holds c x P m e) →
      ∃ d, mosaicCaller x e = some d ∧ ∀ (k : ℕ) (ev), (mosaicTrace x e)[k]? = some ev →
        (∃ p ∈ finiteMosaicPieces x P c.key.requests m, ∃ t u, p.request = .sweep e t u ∧
          p.first ≤ k ∧ k < p.last) ∨
        (∃ p ∈ finiteMosaicPieces x P c.key.requests m, ∃ t, p.request = .terminal e t ∧
          p.first ≤ k) ∨
        (((∃ p ∈ finiteMosaicPieces x P c.key.requests m, p.request.isJump = true ∧
            p.request.address = e ∧ p.first = k) ∨ ∃ s j, ev.step = .bridge s j) ∧
          (S03.diskVolume ev.child.filling.2 ≤ 8 * (mosaicRequests c.key.requests).length ∨
            ∃ f ∈ names c, P594.Above e f ∧ f.length = e.length + 1 ∧
              mosaicCaller x f = some (detachedCaller x.2.1 d ev)))

/-- A terminal goes on with the route of its caller (finite, no limit): same remaining steps,
same side lengths, same labels, same detached callers. -/
def Continuation : Prop :=
  ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks), 1 < P → palmWeight P x ≠ 0 →
    c.Realized x P m →
    ∀ p ∈ finiteMosaicPieces x P c.key.requests m, ∀ e t, p.request = .terminal e t → ∀ d, mosaicCaller x e = some d →
      ∃ d' z, terminalEntry x p = some d' ∧ mosaicState x e p.first = some z ∧
        d'.disk.filling.1 = z.disk.filling.1 ∧
        S03.diskVolume d'.disk.filling.2 = S03.diskVolume z.disk.filling.2 ∧
        d'.disk.boundary ~r z.disk.boundary ∧ d'.poolKey = d.poolKey ∧
        d'.originalRim = d.originalRim ∧
        (d.target x.2.1 ≠ none → d'.target x.2.1 = d.target x.2.1) ∧
        (callerTrace x.2.1 d').length = (callerTrace x.2.1 d).length - p.first ∧
        ∀ (k : ℕ) (ev), (callerTrace x.2.1 d)[p.first + k]? = some ev →
          ∃ ev', (callerTrace x.2.1 d')[k]? = some ev' ∧ ev'.step = ev.step ∧
            ev'.after.frame = ev.after.frame ∧
            ∀ Q u, callerTree x.2.1 (detachedCaller x.2.1 d' ev') Q u =
              callerTree x.2.1 (detachedCaller x.2.1 d ev) Q u

/-- Sizes in the limit tree of either source: two callers have different perimeters, except the
two sides of the central ring; the children of a caller become small; no perimeter is a cutoff
of a request; the area of a caller is the sum over its children. -/
def Sizes : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ᵐ ω ∂x.primary.law,
      (∀ a b, a ≠ b → 0 < (x.primary.limit ω).perimeter a →
        (x.primary.limit ω).perimeter a = (x.primary.limit ω).perimeter b →
          (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = [])) ∧
      (∀ a, Tendsto (fun k => (x.primary.limit ω).perimeter (childAddress a k)) atTop (𝓝 0)) ∧
      (∀ a, ∀ q : ℚ, 0 < (x.primary.limit ω).perimeter a →
        (x.primary.limit ω).perimeter a ≠ q ∧ (a ≠ [] → a ≠ [0] →
          (x.primary.limit ω).perimeter a ≠ q * (x.primary.limit ω).perimeter [])) ∧
      ∀ a, (∑' k, (x.primary.limit ω).area (childAddress a k)) = (x.primary.limit ω).area a

/-- Every named caller has a fixed address in the primary tree from some size on. -/
def Placed : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
    ∀ c : FiniteChartCode, c.Separable → ∀ᵐ z ∂allChartMeasure x.primary c,
      ∃ place : S12.Address → S12.Address, place [] = [] ∧ place [0] = [0] ∧
        (∀ e ∈ names c, PlacedAt x.primary z.1 e (place e) ∧
          0 < (x.primary.limit z.1).perimeter (place e)) ∧
        ∀ e ∈ names c, ∀ f ∈ names c, P594.Above e f → f.length = e.length + 1 →
          ∃ k, place f = childAddress (place e) k

/-! The three finite and three limiting facts give the area; the other coordinates are pieces. -/

theorem childAddress_eq (a : S12.Address) (k : ℕ) : childAddress a k = below a [k] := by
  unfold childAddress below
  split_ifs <;> rfl

theorem nodeArea_rekey (n : ℕ) (v : Unit ⊕ S12.PrimaryNode) :
    P594.nodeArea (rekey n v) = P594.nodeArea v := by cases v <;> rfl

theorem branch_area {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (h1 : Sizes) (h2 : Placed)
    (hx : IsSurfaceBlocks κ x T F L) {c : FiniteChartCode} (hc : c.Separable) :
    ∀ᵐ z ∂allChartMeasure x.primary c, ∀ e ∈ names c,
      areaOf (branch x.primary z.1 e) = childArea (branch x.primary z.1 e) := by
  filter_upwards [h2 κ Ω x T F L hx c hc, ae_chart (h1 κ Ω x hx.1),
    ae_chart (labels_of hx.1)] with z ⟨place, _, _, hp, _⟩ hs hl e he
  have hb := branch_eq (hp e he).1 fun a => (hl a).2.2.2
  have h := hs.2.2.2 (place e)
  simp only [P594.limit_area, childAddress_eq] at h
  have h0 : below (place e) [] = place e := by unfold below; split_ifs with h <;> simp [h]
  rw [hb, areaOf, childArea]
  simp only [subtree, nodeArea_rekey, h0, h]

/-- The branch from its coordinates. -/
theorem branch_common (h1 : Sizes) (h2 : Placed) (h3 : ReadsBranch headOf)
    (h4 : ReadsBranch pathOf) (h5 : ReadsBranch labelsOf) (h6 : ReadsBranch childrenOf) :
    ReadsBranch id := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy hs c hc e he
  have h := ((((h3 n Ω Ω' x y T T' F L N hx hy hs c hc e he).prod
    (h4 n Ω Ω' x y T T' F L N hx hy hs c hc e he)).prod
    (h5 n Ω Ω' x y T T' F L N hx hy hs c hc e he)).prod
    (h6 n Ω Ω' x y T T' F L N hx hy hs c hc e he)).map measurable_rebuild
  exact h.congr ((branch_area h1 h2 hx hc).mono fun z hz => rebuild_eq _ (hz e he))
    ((branch_area h1 h2 hy hc).mono fun z hz => rebuild_eq _ (hz e he))

/-- The tree and the axes from the packed cut. -/
theorem reconstruct_of (h : ReadsBranch id) : P594.PairReconstruct := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy hs c hc
  have hb := branches_from_cut (h n Ω Ω' x y T T' F L N hx hy hs c hc)
  obtain ⟨g, hg, g1, g2⟩ := ((hb [] (nil_mem c)).prod (hb [0] (red_mem c))).map
    measurable_joinCentral
  refine ⟨fun v => (g (unpackCut c v), v.1.1),
    (hg.comp (measurable_unpackCut c)).prodMk measurable_fst.fst, ?_, ?_⟩
  · filter_upwards [g1, ae_chart (tree_of_roots hx.1)] with z h1 h2
    refine Prod.ext ?_ rfl
    exact (congrArg g (unpackCut_packCut c (L.cut c z))).trans (h1.trans h2)
  · filter_upwards [g2, ae_chart (tree_of_roots hy.1)] with z h1 h2
    refine Prod.ext ?_ rfl
    exact (congrArg g (unpackCut_packCut c (N.cut c z))).trans (h1.trans h2)

end CriticalFK.P1163
