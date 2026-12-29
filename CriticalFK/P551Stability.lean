import CriticalFK.P551Basic

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

abbrev BoundaryType := List (List (Option ℕ)) × List (List (ℕ × ℤ)) × List (List SlotRowQuery)

def boundaryType (c : FiniteChartCode) : BoundaryType := (c.ports,c.transports,c.rows)

theorem chart_ext {c d : FiniteChartCode} (hk : c.key = d.key) (hg : c.groups = d.groups)
    (hb : boundaryType c = boundaryType d) : c = d := by
  cases c
  cases d
  simp_all [boundaryType]

def MarkKeysStable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∃ k, ∀ᶠ j in atTop, chartMarkKeys (p.finite j z.1) h = k

def BoundaryTypesStable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ h groups, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
      (eventuallyAdmissible p z.1 h z.2 ∧ ∃ t, ∀ᶠ j in atTop,
        boundaryType (finiteChartCode (p.finite j z.1) (p.scale j) h z.2 groups) = t) ∨
      (∀ᶠ j in atTop, ¬ finiteMosaicAdmissible (p.finite j z.1) (p.scale j) h z.2)

theorem code_eq_of_parts {x y : PalmSample} {P Q : ℝ} {h : ℕ}
    {m n : MosaicMarks} {groups : List (List ℕ)}
    (hk : chartMarkKeys x h = chartMarkKeys y h)
    (ht : boundaryType (finiteChartCode x P h m groups) =
      boundaryType (finiteChartCode y Q h n groups)) :
    finiteChartCode x P h m groups = finiteChartCode y Q h n groups := by
  apply chart_ext
  · exact congrArg (SlotChartKey.mk h) hk
  · rfl
  · exact ht

theorem chartCode_of_stable_parts (hk : MarkKeysStable) (ht : BoundaryTypesStable) :
    I01.ChartCodeStabilizes := by
  intro Ω _ p hp hm c bound
  filter_upwards [hk Ω p hp hm c.key.requests, ht Ω p hp hm c.key.requests c.groups] with z hz ht
  rcases ht with ⟨ha,t,ht⟩ | hn
  · obtain ⟨k,hk⟩ := hz ha
    obtain ⟨j₀,hj₀⟩ := (hk.and ht).exists
    have hc : ∀ᶠ j in atTop,
        finiteChartCode (p.finite j z.1) (p.scale j) c.key.requests z.2 c.groups =
        finiteChartCode (p.finite j₀ z.1) (p.scale j₀) c.key.requests z.2 c.groups := by
      filter_upwards [hk,ht] with j hj htj
      exact code_eq_of_parts (hj.trans hj₀.1.symm) (htj.trans hj₀.2.symm)
    by_cases hb : boundedChartMarks c bound z.2 ∧
        finiteChartCode (p.finite j₀ z.1) (p.scale j₀) c.key.requests z.2 c.groups = c
    · left
      filter_upwards [ha,hc] with j haj hcj
      exact ⟨hb.1,haj,hcj.trans hb.2⟩
    · right
      filter_upwards [hc] with j hcj
      exact fun h => hb ⟨h.1,hcj.symm.trans h.2.2⟩
  · right
    filter_upwards [hn] with j hj
    exact fun h => hj h.2.1

end CriticalFK.P551
