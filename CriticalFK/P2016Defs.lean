import CriticalFK.P1987Plan

/-! P2016. **Twins for all charts**, also for those with a mark at the very end of a ring: the words of `P1987` (`Duel`, `Scene` and the statements between its
pieces) without the clause `IsProper`. The texts are those of `P1987Defs`, `P1987Main`, `P1987Join`; only that clause is left out. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2016
open I01 P1402 P1893 P1987
open P1302 (callers readsTarget stopStep)
open P1751 (requests)

/-- Charts x_i of the code c and of one kind, keys k'_i, with the same typical limit s of the scales. -/
structure Duel (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (s : ChartScales) (J : ℕ → ℕ) (M : ℕ → MosaicMarks)
    (X : ℕ → PalmSample) (J' : ℕ → ℕ) (K : ℕ → RawChartKey c) : Prop where
  chart : Approach c bound P ok s J M X
  kind : ∀ i j, SameKind c (P (J i)) (M i) (X i) (P (J j)) (M j) (X j)
  firm : Firm c (fun i => P (J i)) M X
  code : ∀ i, codeAt c (P (J i)) (M i) (X i) = c
  late : Tendsto J' atTop atTop
  good : ∀ i, KeyFine c (P (J' i)) (K i) ∧ ok (J' i) (K i)
  near : Tendsto (fun i => keyScales c (P (J' i)) (K i)) atTop (𝓝 s)

/-- A good chart is drawn with the data of its own key. This is false for a single chart (a caller which is kept whole may have no old slot
but its source, then no target is allowed); near a typical scale it holds for all large i. -/
def OwnBlueprint : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ᶠ i in atTop, ∃ B W, Legal c B W ∧ Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) B ∧ Aims c (X i) B W ∧
    ∀ a ∈ callers c, W.birth a = poolBirth (X i) a

/-- The marks can be put at the places of the keys k'_i. -/
def MarksFit : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ᶠ i in atTop, ∃ u', boundedChartMarks c bound (u', (M i).2) ∧ Marked c (P (J i)) (M i) (X i) (P (J' i)) (K i) (u', (M i).2)

/-- The ranks select the same jumps. -/
def NamesFit : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ᶠ i in atTop, ∀ B, Drawn c (P (J i)) (M i) (X i) (P (J' i)) (K i) B → Selects c B ∧ Ranked c (P (J i)) (M i) (X i) (P (J' i)) (K i) B ∧
    S03.centralWindow B.runs.length B.runs.sum

/-- The blueprints of the keys k'_i are legal, if those of the charts x_i are. -/
def LegalFit : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ ι L, Fixes c (fun i => P (J i)) M X ι L →
  ∀ (B : ℕ → Blueprint) (W : ℕ → Views), (∀ i, Legal c (B i) (W i) ∧ Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) (B i) ∧
    Aims c (X i) (B i) (W i) ∧ ∀ a ∈ callers c, (W i).birth a = poolBirth (X i) a) →
  ∀ᶠ i in atTop, ∃ B' W', Legal c B' W' ∧ Drawn c (P (J i)) (M i) (X i) (P (J' i)) (K i) B' ∧ Aims c (X i) B' W' ∧
    ∀ a ∈ callers c, W'.birth a = poolBirth (X i) a

theorem Duel.sub {c : FiniteChartCode} {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J : ℕ → ℕ} {M : ℕ → MosaicMarks}
    {X : ℕ → PalmSample} {J' : ℕ → ℕ} {K : ℕ → RawChartKey c} (H : Duel c bound P ok s J M X J' K) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hf : Firm c (fun i => P (J (φ i))) (M ∘ φ) (X ∘ φ)) : Duel c bound P ok s (J ∘ φ) (M ∘ φ) (X ∘ φ) (J' ∘ φ) (K ∘ φ) :=
  ⟨H.chart.sub hφ, fun _ _ => H.kind _ _, hf, fun _ => H.code _, H.late.comp hφ.tendsto_atTop, fun _ => H.good _,
    H.near.comp hφ.tendsto_atTop⟩

/-- A map which plays the blueprint of k' along the chart x, at the marks m'. -/
structure Scene (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (m' : MosaicMarks) (B : Blueprint)
    (W : Views) (y : PalmSample) : Prop where
  scale : 1 < P ∧ 1 < P'
  chart : Draft c P m x
  code : codeAt c P m x = c
  sound : Sound c k'
  legal : Legal c B W
  drawn : Drawn c P m x P' k' B
  aims : Aims c x B W
  birth : ∀ a ∈ callers c, W.birth a = poolBirth x a
  select : Selects c B
  ranked : Ranked c P m x P' k' B
  window : S03.centralWindow B.runs.length B.runs.sum
  marked : Marked c P m x P' k' m'
  up : y.2.2.2 = false
  aimed : P1920.Aimed c y
  seeds : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1
  plays : Plays c B W y

/-- The map shows the requests at the places of k'. -/
def ReadOrder : Prop := ∀ (c : FiniteChartCode), c.Separable → ∀ P m x P' k' m' B W y, Scene c P m x P' k' m' B W y →
  Echo c P m x P' k' m' y

/-- Then it is parallel to x. -/
def ReadParallel : Prop := ∀ (c : FiniteChartCode), c.Separable → ∀ P m x P' k' m' B W y, Scene c P m x P' k' m' B W y → Echo c P m x P' k' m' y →
  Parallel c P m x P' m' y ∧ P1300.SidesBalanced c P' y m' ∧ 0 < palmBlue y ∧ S03.centralWindow (palmBlue y) (palmRed y)

/-- Then it has the key k'. -/
def ReadKey : Prop := ∀ (c : FiniteChartCode), c.Separable → ∀ P m x P' k' m' B W y, Scene c P m x P' k' m' B W y → Echo c P m x P' k' m' y →
  Draft c P' m' y → keyOf c P' m' y = k'

/-- The words of the keys k'_i along the charts x_i: blueprints B'_i whose numbers behave like those of the B_i, and every continuation of them is
drawn with the data of k'_i. -/
def Sheets : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ ι L, Fixes c (fun i => P (J i)) M X ι L →
  ∀ (B : ℕ → Blueprint) (W : ℕ → Views), (∀ i, Legal c (B i) (W i) ∧ Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) (B i) ∧
    Aims c (X i) (B i) (W i) ∧ ∀ a ∈ callers c, (W i).birth a = poolBirth (X i) a) →
  ∃ (E : S12.Address → Prop) (β : S12.Address → S12.Address) (T : S12.Address → Set Pair) (B' : ℕ → Blueprint), Tracks c E β ι T B B' ∧
    (∀ i, ∀ a ∈ callers c, poolBirth (X i) a = β a) ∧
    ∀ᶠ i in atTop, ∀ B'', Agree c E (B' i) B'' → Drawn c (P (J i)) (M i) (X i) (P (J' i)) (K i) B''

theorem legalFit_of (h : Sheets) : LegalFit := by
  intro c hc bound P hP hlim ok hQ s hs J M X J' K D ι L hL B W hBW
  obtain ⟨E, β, T, B', hT, hβ, hB⟩ := h c hc bound P hP hlim ok hQ s hs J M X J' K D ι L hL B W hBW
  have hW : ∀ i, Known c β ι (B i) (W i) := fun i => by
    obtain ⟨h1, -, h3, h4⟩ := hBW i
    refine ⟨h1, fun a ha => (h4 a ha).trans (hβ i a ha), fun a ha hr => ?_⟩
    obtain ⟨n, v, g1, g2⟩ := h3 a hr
    rw [hL.1 i a hr, Option.some.injEq] at g1
    subst g1
    rw [h4 a ha, hβ i a ha] at g2
    exact ⟨v, g2⟩
  filter_upwards [tree hT hW, hB] with i h1 h2
  obtain ⟨B'', W'', g1, g2, g3, g4⟩ := h1
  refine ⟨B'', W'', g2, h2 B'' g1, fun a hr => ?_, fun a ha => (g3 a ha).trans (hβ i a ha).symm⟩
  obtain ⟨v, g5⟩ := g4 a (reads_mem hr) hr
  exact ⟨ι a, v, hL.1 i a hr, by rw [g3 a (reads_mem hr)]; exact g5⟩

end CriticalFK.P2016
