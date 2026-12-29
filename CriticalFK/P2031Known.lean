import CriticalFK.P2031Ring
import CriticalFK.P2031Part
import CriticalFK.P2078Limits
import CriticalFK.P2079
import CriticalFK.P2082
import CriticalFK.P2081One

/-! P2031, part 4: what is known of one surface at almost every point (`known_ae`), and the addresses of the link (`first_at`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2031
open S15 I01 P701 P557 P598 P1996 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells
open P2137 (spotOf Own)
open P1867 (cutAt)
open P2067 (ringPath Toured)

/-- The parts of a ring piece: positions, address, parent. -/
structure RingAt {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (k : ℕ) (r : MosaicRequest) (d : S12.Address) : Prop where
  low : 0 ≤ (spotOf z.2 r).1
  lt : (spotOf z.2 r).1 < (spotOf z.2 r).2
  top : (spotOf z.2 r).2 ≤ 1
  root : d = [] ↔ r.isJump = false
  own : Own (x.primary.limit z.1).tree d
  parent : ∃ e, P873.Follows x.primary z.1 r.address e ∧ Parent e d
  part : ∀ D V, Toured (surfaceInput x z.1) D V → ∀ s t : ℚ, limitOf P1856.part x c b z (.inr (k,s,t)) =
    if cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 s < cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 (min t 1) ∧ cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 s < 1 then
      ringPath (surfaceInput x z.1) D V d '' Icc (cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 s) (min (cutAt (spotOf z.2 r).1 (spotOf z.2 r).2 (min t 1)) 1) else ∅

/-- One surface, one chart, one block. -/
structure Shown {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (l : ℕ → Spot) : Prop where
  group : Grouped c b
  read : Read x c b z l
  caller : ∀ k, kindAt c b k = some 1 → ∃ r ∈ mosaicRequests c.key.requests, P873.Follows x.primary z.1 r.address (l k).1
  ring : ∀ k r, P1823.pieceRequest c b k = some r → P1823.isRing r = true → ∃ d, RingAt x c b z k r d
  proper : ∀ k r, P1823.pieceRequest c b k = some r → P1823.isRing r = true → ¬ WholeRing c b k → ¬((spotOf z.2 r).1 = 0 ∧ (spotOf z.2 r).2 = 1)

theorem known_ae (hi : FieldInputMeasurable) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h02 : CriticalFK.S02.T1_1) (h08 : CriticalFK.S08.P5_9)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L) :
    ∀ᵐ p ∂ptLaw x, P2111.Ok x (ptChart p).1 ∧ Function.Injective (surfaceInput x (ptChart p).1).2.1.1.1.2 ∧
      ∀ c, c.Separable → Charted x c (ptChart p) → (∀ n a b, P873.Follows x.primary (ptChart p).1 n a → P873.Follows x.primary (ptChart p).1 n b → a = b) ∧
        ∀ b, ∃ l, Shown x c b (ptChart p) l := by
  have imp {S : FiniteChartCode → Ω × MosaicMarks → Prop} (h : ∀ c, c.Separable → ∀ᵐ z ∂allChartMeasure x.primary c, S c z) : ∀ c, ∀ᵐ z ∂allChartMeasure x.primary c, c.Separable → S c z :=
    fun c => by
      by_cases hc : c.Separable
      · exact (h c hc).mono fun z hz _ => hz
      · exact .of_forall fun z h => absurd h hc
  filter_upwards [sample_pt hi hx.1 (P2111.ok_ae h1 h3 h02 h08 hx.1), sample_pt hi hx.1 (P703.surface_marks hx.1), sample_pt hi hx.1 (P2078.Gap1_of h1 h3 κ Ω x hx.1),
    charts_pt hi hx (Locates_of h1 h3 κ Ω x hx.1), charts_pt hi hx (P2079.Gap2_of h1 h3 h02 h08 κ Ω x hx.1), charts_pt hi hx (imp fun c hc => apart_ae h1 h3 hx hc),
    charts_pt hi hx (part_parent h1 h3 hx.1), P2081.marks_pt hi hx.1] with p a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨a1, a2, fun c hs hc => ⟨a6 c hc hs, fun b => ?_⟩⟩
  obtain ⟨l, hl⟩ := a4 c hc b
  refine ⟨l, ?_, read_of a3 hl (a5 c hc b l hl), fun k hk => ?_, fun k r r1 r2 => ?_, fun k r r1 r2 r3 => P2081.proper_ring hc a8 r1 r2 r3⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    obtain ⟨j, hj⟩ := Eventually.exists hn
    exact grouped_of hj.2 b
  · obtain ⟨i, r, e1, e2, -⟩ := request_of hk
    have e3 : P1823.pieceRequest c b k = some r := by unfold P1823.pieceRequest; rw [e1]; exact e2
    refine ⟨r, List.mem_of_getElem? e2, ?_⟩
    filter_upwards [hl.caller k (.inl hk)] with j ⟨q, h4, h5⟩
    have h6 := block_get (c := c) (b := b) (x.primary.finite j (ptChart p).1) (x.primary.scale j) (ptChart p).2 k
    rw [h4, e3] at h6
    rw [← Option.some.inj h6]; exact h5
  · obtain ⟨g1, g2, g3, d, g4, g5, g6, g7⟩ := a7 c hc b k r r1 r2
    exact ⟨d, g1, g2, g3, g4, g5, g6, g7⟩

/-- The first m addresses of the link. -/
theorem first_at {c : GridCode} {i m : ℕ} {v v' : SurfaceInput} (h : FirstAlike c i m v v') (hv : ∀ d, ∃ p, nodeAt v d = some p) (hv' : ∀ d, ∃ p, nodeAt v' d = some p)
    {b : S12.Address} (hb : Encodable.encode b < m) : FirstAt (ratio i) (shellShift c) (size c) v v' b := by
  have ha : size c ≠ 0 := Complex.ofReal_ne_zero.2 (P557.radius_pos c).ne'
  have cell : ∀ {d}, SameCell c v v' d → core .marks v' d = affineSphere (shellShift c) (size c) ⁻¹' core .marks v d := fun {d} h => by
    rw [show core .marks v d = affineSphere (shellShift c) (size c) '' core .marks v' d from h, preimage_image_eq _ (by rw [← P1991.move_coe ha]; exact (P1991.move _ _ ha).injective)]
  obtain ⟨h1, h2, h3⟩ := h b hb
  refine ⟨?_, cell h1, fun j => ⟨cell (h3 j).1, ?_⟩⟩
  · obtain ⟨p, hp⟩ := hv b
    obtain ⟨p', hp'⟩ := hv' b
    rw [hp, hp'] at h2
    exact ⟨p, p', hp, hp', Option.some.inj h2⟩
  · obtain ⟨p, hp⟩ := hv (P598.kid b j)
    obtain ⟨p', hp'⟩ := hv' (P598.kid b j)
    exact ⟨p, p', hp, hp', (h3 j).2 p p' hp hp'⟩

end CriticalFK.P2031
