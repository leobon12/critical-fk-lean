import CriticalFK.P1867One
import CriticalFK.P1472Plan

/-! P1867: `P1472.Gap2` and `P1823.Gap5`. The shape of the part of a ring is one Borel function of tree and marks: `shapeOf` of the limit of
the code of the selected child. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1867
open I01 P1823 P1819 P1159 P1621

/-- Borel shape function from a Borel limit of the codes. -/
theorem shape_measurable (r : MosaicRequest) (s t : ℚ) {Φ : S12.PrimaryInput × MosaicMarks → ℕ} (hΦ : Measurable Φ) :
    Measurable fun q => shapeOf r s t (Φ q) q :=
  P564.measurable_varying (f := fun q N => shapeOf r s t N q) (fun N => shapeOf_measurable r s t N) hΦ

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {κ : SurfaceKind}

/-- Almost every sample is good, with its marks. -/
theorem good_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P599.IsMarked κ p) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Seen p z.1 ∧ Fit p z.1 z.2 ∧ Fair z.2 := by
  obtain ⟨X, k1, k2⟩ := P1468.kind_ae h1 h3 hp
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂p.law, q ω) → ∀ᵐ z ∂p.law.prod mosaicMarkLaw, q z.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [up k1, up k2, up (P964.base_ae X), up X.conv, up (P964.keyed_ae h1 h3 X), up (full_ae h1 h3 X), up X.mesh,
    P1159.quiet_ae X.tree.aemeasurable, Measure.quasiMeasurePreserving_snd.ae fair_ae] with z a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact ⟨⟨⟨a3, a4, a5⟩, a7.2.2.2.2, a7.2.2.1, a6⟩, ⟨a3, a7.2.2.2.2, a8, a4.caller, a2, a1.2⟩, a9⟩

/-- On a stable chart the charts are realized from some size on. -/
theorem real_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P599.IsMarked κ p) (c : FiniteChartCode) :
    ∀ᵐ z ∂allChartMeasure p c, ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := by
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent p c bound) := measurableSet_setOfPred.2
    (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable p c bound j (X.finite j)))
  exact (ae_restrict_iff' hS).2 (.of_forall fun z hz => hz.mono fun j hj => hj.2)

/-- **The shape at almost every sample**, from the limit of the codes. -/
theorem shape_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P599.IsMarked κ p) {c : FiniteChartCode}
    {b : Fin c.blocks} {k i : ℕ} {r} (hk : (c.groups.getD b.val [])[k]? = some i) (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (hr : isRing r = true) {Φ : S12.PrimaryInput × MosaicMarks → ℕ} (hΦ : ∀ᵐ z ∂allChartMeasure p c,
      Tendsto (fun j => codeOf i r (p.scale j) (p.finite j z.1, z.2)) atTop (𝓝 (Φ ((p.limit z.1).tree, z.2)))) (s t : ℚ) :
    ∀ᵐ z ∂allChartMeasure p c, Follows p z.1 (fun j => refinedCell c b (p.finite j z.1) (p.scale j) z.2 (.inr (k,s,t)))
      (shapeOf r s (min t 1) (Φ ((p.limit z.1).tree, z.2)) ((p.limit z.1).tree, z.2)) := by
  filter_upwards [hΦ, real_ae h1 h3 hp c, ae_restrict_of_ae (good_ae h1 h3 hp)] with z a1 a2 ⟨a3, a4, a5⟩
  exact one_sample a3 a4 a5 a2 hk hi hr a1 s t
end one

/-- The codes converge along every track. -/
theorem code_track {c : FiniteChartCode} {i : ℕ} {r} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true)
    (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (m : MosaicMarks) (T : Track c P x t m) :
    ∃ N, Tendsto (fun j => codeOf i r (P j) (x j, m)) atTop (𝓝 N) :=
  code_ev (T.fit fun j => (T.place j).some) (T.real.mono fun _ hj => hj.1.2.1) hi hr

theorem request_of {c : FiniteChartCode} {b : Fin c.blocks} {k : ℕ} {r} (h : pieceRequest c b k = some r) :
    ∃ i, (c.groups.getD b.val [])[k]? = some i ∧ (mosaicRequests c.key.requests)[i]? = some r := Option.bind_eq_some_iff.mp h

/-- **`P1472.Gap2`: one Borel shape function for all surfaces of one kind.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1472.Gap2 := by
  rintro κ c - b k s t ⟨r, hb, hr⟩
  obtain ⟨i, hk, hi⟩ := request_of hb
  obtain ⟨Φ, hΦ, h⟩ := P1472.shared_limit h1 h3 κ c (codeOf i r) (codeOf_measurable i r) MeasurableSet.univ
    (fun _ _ _ _ => .of_forall fun _ => mem_univ _) (fun P x t m T _ => code_track hi hr P x t m T)
  exact ⟨_, shape_measurable r s (min t 1) hΦ, fun Ω _ x hx =>
    shape_ae h1 h3 (P599.marked_of_surface κ x hx) hk hi hr (h Ω x.primary (P599.marked_of_surface κ x hx)) s t⟩

/-- One Borel limit of a reading for two surfaces of any kinds. -/
theorem pair_limit (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (c : FiniteChartCode) {F : ℝ → PalmSample × MosaicMarks → ℕ}
    (hF : ∀ P, Measurable (F P)) (hl : ∀ P x t m, Track c P x t m → ∃ w, Tendsto (fun j => F (P j) (x j, m)) atTop (𝓝 w))
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {p' : PrimaryData Ω'} {κ κ' : SurfaceKind}
    (hp : P599.IsMarked κ p) (hp' : P599.IsMarked κ' p') : ∃ Φ : S12.PrimaryInput × MosaicMarks → ℕ, Measurable Φ ∧
      (∀ᵐ z ∂allChartMeasure p c, Tendsto (fun j => F (p.scale j) (p.finite j z.1, z.2)) atTop (𝓝 (Φ ((p.limit z.1).tree, z.2)))) ∧
      ∀ᵐ z ∂allChartMeasure p' c, Tendsto (fun j => F (p'.scale j) (p'.finite j z.1, z.2)) atTop (𝓝 (Φ ((p'.limit z.1).tree, z.2))) := by
  obtain ⟨X, k1, -⟩ := P1468.kind_ae h1 h3 hp
  obtain ⟨X', k1', -⟩ := P1468.kind_ae h1 h3 hp'
  have := X.prob
  have := X'.prob
  obtain ⟨B, hB, hg, bx, bY⟩ := tree_set X.tree X'.tree k1 k1'
  let Q : Bool → ℕ → ℝ := fun e => if e then p.scale else p'.scale
  have hQ : ∀ e, Tendsto (Q e) atTop atTop := fun e => by cases e; exacts [X'.scale, X.scale]
  have hD : MeasurableSet {e : Bool × Data | Sound c B (Q e.1) e.2} :=
    measurableSet_setOfPred.2 (bool_measurable fun b => sound_measurable c hB (Q b))
  obtain ⟨Φ, hΦ, h⟩ := limit_factor hD (F := fun j e => F (Q e.1 j) (e.2.1 j, e.2.2.2))
    (fun j => bool_measurable (f := fun b (q : Data) => F (Q b j) (q.1 j, q.2.2)) fun b =>
      (hF _).comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd.snd))
    (X := fun e => e.2.2) measurable_snd.snd (fun e he => hl _ _ _ _ (Sound.track hg (hQ _) he))
    (fun e he e' he' hX v w hv hw => by
      have t1 := Sound.track hg (hQ _) he
      have t2 := Sound.track hg (hQ _) he'
      have hX' : e.2.2 = e'.2.2 := hX
      rw [← hX'] at t2 hw
      exact P1472.same_limit F t1 t2 (fun Q y T => hl _ _ _ _ T) hv hw)
  have done : ∀ {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {κ : SurfaceKind} (_ : P599.IsMarked κ p) (e : Bool) (_ : Q e = p.scale)
      (_ : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B),
      ∀ᵐ z ∂allChartMeasure p c, Tendsto (fun j => F (p.scale j) (p.finite j z.1, z.2)) atTop (𝓝 (Φ ((p.limit z.1).tree, z.2))) := by
    intro Ω _ p κ hp e he hb
    obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
    refine (ae_allCharts p c _).2 fun bound => ?_
    have hS : MeasurableSet (stableChartEvent p c bound) := measurableSet_setOfPred.2
      (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable p c bound j (X.finite j)))
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [P1468.sound_ae h1 h3 hp c hb bound] with z a1 hz
    have := h (e, P1468.dataAt p z) (show Sound c B (Q e) _ from he ▸ a1 hz)
    dsimp only at this
    rw [he] at this
    exact this
  exact ⟨Φ, hΦ, done hp true rfl bx, done hp' false rfl bY⟩

/-- **`P1823.Gap5`: one Borel shape function for a pair of surfaces.** -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1823.Gap5 := by
  rintro c - b k s t ⟨r, hb, hr⟩ κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy -
  obtain ⟨i, hk, hi⟩ := request_of hb
  have mx := P599.marked_of_surface κ x hx.1
  have my := P599.marked_of_surface κ' y hy.1
  obtain ⟨Φ, hΦ, ax, ay⟩ := pair_limit h1 h3 c (codeOf_measurable i r) (code_track hi hr) mx my
  exact ⟨fun v => shapeOf r s (min t 1) (Φ (P1621.treeOf v)) (P1621.treeOf v), (shape_measurable r s (min t 1) hΦ).comp P1621.treeOf_measurable,
    shape_ae h1 h3 mx hk hi hr ax s t, shape_ae h1 h3 my hk hi hr ay s t⟩

end CriticalFK.P1867
#print axioms CriticalFK.P1867.Gap2_of
#print axioms CriticalFK.P1867.Gap5_of
