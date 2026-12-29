import CriticalFK.P593Main
import CriticalFK.P593Factor
import CriticalFK.P1695Reach
import CriticalFK.P1694Typical

/-! P593: `MarksRead` from two statements: a deterministic one on two runs, and a soft one on extractions. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 P560

/-- A run whose marks tend to u. -/
structure MarkedRun (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput) (C : ChartCut c)
    (u : MosaicMarks) : Prop where
  run : P1695.Run' c P x m t C
  proper : P1694.Proper t
  ranks : ∀ᶠ n in atTop, (m n).2 = u.2
  marks : Tendsto (fun n => (m n).1) atTop (𝓝 u.1)
  tame : P1695.Tame t u

/-- Two runs with one limit tree and equal axes have the same used marks and the same ranks. -/
def SameMarks : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P x m P' x' m' t C C' u u', MarkedRun c P x m t C u → MarkedRun c P' x' m' t C' u' →
    C.1 = C'.1 → usedMarks c u = usedMarks c u'

/-- Almost every limit whose marks lie in a given closed set is the limit of a run whose marks tend to a point of this set. -/
def MarkReach : Prop :=
  S48.TreeExists → S48.FanTheorem → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L → ∀ c : FiniteChartCode, c.Separable →
      ∀ (B : Set Seeds) (E : Set (List ℕ)), IsClosed B →
        ∃ R : Set (S12.PrimaryInput × ChartCut c), MeasurableSet R ∧
          (∀ v ∈ R, ∃ P y m u, MarkedRun c P y m v.1 v.2 u ∧ u.1 ∈ B ∧ u.2 ∈ E) ∧
          ∀ᵐ z ∂allChartMeasure x.primary c, z.2.1 ∈ B → z.2.2 ∈ E → limitTreeCut x.primary L c z ∈ R

/-- Closed sets which separate the used marks. -/
abbrev CellIndex := (List ℕ) ⊕ (SeedKey × ℚ × Bool)
def cellB : CellIndex → Set Seeds
  | .inl _ => univ
  | .inr (k, q, true) => {s | s k ≤ q}
  | .inr (k, q, false) => {s | (q : ℝ) ≤ s k}
def cellE : CellIndex → Set (List ℕ)
  | .inl l => {l}
  | .inr _ => univ

theorem cellB_closed (i : CellIndex) : IsClosed (cellB i) := by
  rcases i with l | ⟨k, q, _ | _⟩
  · exact isClosed_univ
  · exact isClosed_le continuous_const (continuous_apply k)
  · exact isClosed_le (continuous_apply k) continuous_const

/-- **The used marks are read from tree and axes.** -/
theorem marksRead_of (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hS : SameMarks) (hR : MarkReach) : MarksRead := by
  intro κ Ω _ x T F L hx c hc
  choose R mR rR aR using fun i : CellIndex => hR h1 h3 κ Ω x T F L hx c hc (cellB i) (cellE i) (cellB_closed i)
  let G : Set ((S12.PrimaryInput × ChartCut c) × MosaicMarks) := {v | ∀ i, v.2.1 ∈ cellB i → v.2.2 ∈ cellE i → v.1 ∈ R i}
  have mG : MeasurableSet G := by
    change MeasurableSet {v : (S12.PrimaryInput × ChartCut c) × MosaicMarks | ∀ i, _}
    simp only [ofPred_forall]
    exact .iInter fun i => MeasurableSet.imp ((cellB_closed i).measurableSet.preimage measurable_snd.fst)
      (MeasurableSet.imp ((MeasurableSet.of_discrete (s := cellE i)).preimage measurable_snd.snd) ((mR i).preimage measurable_fst))
  have det : ∀ v ∈ G, ∀ w ∈ G, (v.1.1, v.1.2.1) = (w.1.1, w.1.2.1) → usedMarks c v.2 = usedMarks c w.2 := by
    rintro ⟨⟨t, C⟩, u⟩ hv ⟨⟨t', C'⟩, u'⟩ hw e
    obtain ⟨rfl, hC⟩ := Prod.mk.inj e
    have both : ∀ i j, u.1 ∈ cellB i → u.2 ∈ cellE i → u'.1 ∈ cellB j → u'.2 ∈ cellE j →
        ∃ w w' : MosaicMarks, usedMarks c w = usedMarks c w' ∧ w.1 ∈ cellB i ∧ w.2 ∈ cellE i ∧ w'.1 ∈ cellB j ∧ w'.2 ∈ cellE j := by
      intro i j a1 a2 b1 b2
      obtain ⟨P, y, m, w, r, r1, r2⟩ := rR i _ (hv i a1 a2)
      obtain ⟨P', y', m', w', r', r1', r2'⟩ := rR j _ (hw j b1 b2)
      exact ⟨w, w', hS c hc _ _ _ _ _ _ _ _ _ _ _ r r' hC, r1, r2, r1', r2'⟩
    refine Prod.ext (funext fun k => ?_) ?_
    · change (if k ∈ usedKeys c then u.1 k else 0) = if k ∈ usedKeys c then u'.1 k else 0
      by_cases hk : k ∈ usedKeys c
      swap
      · rw [ite_eq_right hk, ite_eq_right hk]
      rw [ite_eq_left hk, ite_eq_left hk]
      have get : ∀ {w w' : MosaicMarks}, usedMarks c w = usedMarks c w' → w.1 k = w'.1 k := fun h => by
        have h := congrFun (congrArg Prod.fst h) k
        simp only [usedMarks, hk, ite_true] at h
        exact h
      rcases lt_trichotomy (u.1 k) (u'.1 k) with h | h | h
      · obtain ⟨q, q1, q2⟩ := exists_rat_btwn h
        obtain ⟨r, r1, r2⟩ := exists_rat_btwn q2
        obtain ⟨w, w', e1, e2, -, e3, -⟩ := both (.inr (k, q, true)) (.inr (k, r, false)) q1.le trivial r2.le trivial
        have e2 : w.1 k ≤ q := e2
        have e3 : (r : ℝ) ≤ w'.1 k := e3
        have := get e1
        linarith
      · exact h
      · obtain ⟨q, q1, q2⟩ := exists_rat_btwn h
        obtain ⟨r, r1, r2⟩ := exists_rat_btwn q2
        obtain ⟨w, w', e1, e2, -, e3, -⟩ := both (.inr (k, r, false)) (.inr (k, q, true)) r2.le trivial q1.le trivial
        have e2 : (r : ℝ) ≤ w.1 k := e2
        have e3 : w'.1 k ≤ q := e3
        have := get e1
        linarith
    · obtain ⟨w, w', e1, -, e2, -, e3⟩ := both (.inl u.2) (.inl u'.2) trivial rfl trivial rfl
      have e2 : w.2 = u.2 := e2
      have e3 : w'.2 = u'.2 := e3
      exact e2.symm.trans ((congrArg Prod.snd e1).trans e3)
  obtain ⟨ψ, mψ, hψ⟩ := factor_of_set mG (a := fun v : (S12.PrimaryInput × ChartCut c) × MosaicMarks => ((v.1.1, v.1.2.1) : ChartInput))
    (b := fun v => usedMarks c v.2) (measurable_fst.fst.prodMk measurable_fst.snd.fst) ((usedMarks_measurable c).comp measurable_snd) det
  refine ⟨ψ, mψ, ?_⟩
  filter_upwards [ae_all_iff.2 aR] with z hz
  exact (hψ (limitTreeCut x.primary L c z, z.2) hz).symm

end CriticalFK.P593
