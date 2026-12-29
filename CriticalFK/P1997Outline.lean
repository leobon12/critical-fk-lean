import CriticalFK.P1997Match
import CriticalFK.P1997Placed
import CriticalFK.P2078Limits
import CriticalFK.P2080
import CriticalFK.P1998Plan

/-! P1997: `P1998.Gap10` from three statements about one surface: the tree is `Tidy`, the entries of the terminals are stopped callers, the other entries are the children of the sweeps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P1621 P1622 P598 P1996 P1998

/-- Almost every tree is tidy. -/
def TidyAe : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ᵐ ω ∂x.primary.law, Tidy (surfaceInput x ω)

/-- A statement about the limit cut of every separable chart, given the spots of its pieces. -/
def AtSpots (S : ∀ {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks), Ω × MosaicMarks → ChartCut c → (ℕ → Spot) → Prop) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
    ∀ c : FiniteChartCode, c.Separable → ∀ᵐ z ∂allChartMeasure x.primary c, ∀ b l, Placed x c b z l → S x c b z (L.cut c z) l

/-- Entries of terminals. -/
def StoppedAt : Prop := AtSpots fun x c b z C l => ∀ i k, terminalAt c b i = some k →
  kindAt c b k = some 6 ∧ Stopped (surfaceInput x z.1) (l k) (C.2.1 (some b) i) (C.2.2 (some b) i)

/-- Entries of sweeps. -/
def SweptAt : Prop := AtSpots fun x c b z C l => ∀ i, (compiledLayout c b).terminals.length ≤ i →
  Swept (surfaceInput x z.1) (⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k)) (i - (compiledLayout c b).terminals.length) (C.2.1 (some b) i) (C.2.2 (some b) i)

theorem cut_zero (s r : ℝ≥0) : cutTime s r 0 = s := by simp [cutTime]
theorem cut_one {s r : ℝ≥0} (h : s < r) : cutTime s r (min 1 1) = r := by simp [cutTime, add_tsub_cancel_of_le h.le]

theorem known (hi : FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h02 : CriticalFK.S02.T1_1) (h08 : CriticalFK.S08.P5_9)
    (h1 : TidyAe) (h2 : StoppedAt) (h3 : SweptAt) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hx : IsSurfaceBlocks κ x T F L) : ∀ᵐ p ∂ptLaw x, Unique (surfaceInput x (ptChart p).1) ∧ Function.Injective (surfaceInput x (ptChart p).1).2.1.1.1.2 ∧ Tidy (surfaceInput x (ptChart p).1) ∧
      ∀ c, c.Separable → Charted x c (ptChart p) → ∀ b, Grouped c b ∧ ∃ l, ReadNames x c b (ptChart p) (L.cut c (ptChart p)) l := by
  have imp {S : FiniteChartCode → Ω × MosaicMarks → Prop} (h : ∀ c, c.Separable → ∀ᵐ z ∂allChartMeasure x.primary c, S c z) : ∀ c, ∀ᵐ z ∂allChartMeasure x.primary c, c.Separable → S c z :=
    fun c => by
      by_cases hc : c.Separable
      · exact (h c hc).mono fun z hz _ => hz
      · exact .of_forall fun z h => absurd h hc
  filter_upwards [sample_pt hi hx.1 (P2080.Gap3_of hT hF h02 h08 κ Ω x hx.1), sample_pt hi hx.1 (P703.surface_marks hx.1), sample_pt hi hx.1 (P2078.Gap1_of hT hF κ Ω x hx.1),
    charts_pt hi hx (placed_ae hT hF hx.1), charts_pt hi hx (imp (h2 κ Ω x T F L hx)), charts_pt hi hx (imp (h3 κ Ω x T F L hx)), sample_pt hi hx.1 (h1 κ Ω x hx.1)] with p a1 a2 a3 a4 a5 a6 a7
  refine ⟨a1, a2, a7, fun c hs hc b => ⟨?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    obtain ⟨j, hj⟩ := Eventually.exists hn
    exact grouped_of hj.2 b
  · obtain ⟨l, hl⟩ := a4 c hc b
    refine ⟨l, fun k hk => ⟨(hl.at_sweep hk).1, ?_⟩, fun k hk => ⟨(hl.at_terminal hk).1.1, (hl.at_terminal hk).1.2, ?_⟩, a5 c hc hs b l hl, a6 c hc hs b l hl⟩
    · obtain ⟨⟨_, _, g1, _⟩, g2⟩ := hl.at_sweep hk
      have g3 := (a3 _ _ _ _).1 (g2 0 1 (by norm_num))
      rw [cut_zero, cut_one g1] at g3
      rw [← limit_whole]; exact g3
    · rw [← limit_whole]; exact (a3 _ _ _ 0).2 (hl.at_terminal hk).2

/-- **`P1998.Gap10` from the three statements.** -/
theorem names_from (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h02 : CriticalFK.S02.T1_1) (h08 : CriticalFK.S08.P5_9)
    (h1 : CriticalFK.P1997.TidyAe) (h2 : CriticalFK.P1997.StoppedAt) (h3 : CriticalFK.P1997.SweptAt) : CriticalFK.P1998.Gap10 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ρ ha hρ U W hZ hW K hK hKW m Λ hΛ hl
  filter_upwards [hl, hΛ.fst_ae (known hi hT hF h02 h08 h1 h2 h3 hx), hΛ.snd_ae (known hi hT hF h02 h08 h1 h2 h3 hy)] with q a1 a2 a3 e e' hc
  obtain ⟨b1, l, b2⟩ := a2.2.2.2 e.1 hc.1.1.1 (mem_iUnion.2 hc.1.1.2.1) e.2
  obtain ⟨b3, l', b4⟩ := a3.2.2.2 e'.1 hc.2.1.1.1 (mem_iUnion.2 hc.2.1.1.2.1) e'.2
  exact names_match (q := (ptChart q.1,ptChart q.2)) ht ha a2.2.1 a1.routes.2.1 a1.ends a3.1 a2.2.2.1 a3.2.2.1 hc b1 b3 b2 b4

end CriticalFK.P1997
