import CriticalFK.P1065Plan

/-! Split of `P1018.Gap5` by the height difference of the two cells. For a difference of at least `2λ`
an annulus estimate is enough. The other case (equal heights) is the reversal of the wall chain between
the two roots before assigning `Gap3`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1225
open S10 P801 P1018 P1065

instance movedLaw_isProb (Q : ProbabilityMeasure WallSample) (g : Generator) :
    IsProbabilityMeasure (movedLaw (Q : Measure WallSample) g) :=
  inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))

/-- The complement of the other side lies in one child of the base side, if the heights differ by `2λ`. -/
def Annulus (x : Config) : Prop :=
  closure (x.other.side x.oside.opp) ⊆ x.base.side x.side → 2 * heightGap ≤ |x.gap| →
    ∃ X u, DirectChild x.system x.base x.side X ∧ X.side u ⊆ x.base.side x.side ∧
      closure (x.other.side x.oside.opp) ⊆ X.side u

/-- A predicate of all pairs of root-avoiding sides, with heights in any one lift of the common field. -/
def Everywhere (a b : ST3.Sphere) (A : Config → Prop)
    (y : AuxiliaryField × (WallSystem × WallSystem)) : Prop :=
  ∀ (W V : S10.Wall) (s t : Side) (h : PlaneField) (c e : ℝ),
    Occurs y.2.1 W → Occurs y.2.2 V → a ∉ W.side s → b ∉ V.side t →
    IsRealLift y.1 h → AngularTrace h (sideChart W s) c →
    AngularTrace h (sideChart V t) e → A ⟨y.2.1, W, s, V, t, e - c⟩

/-- `SeparatorComparison` restricted to heights which differ by less than `2λ` (then they are equal). -/
def NearSeparator (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) : Prop :=
  ∀ P R t r, Occurs S P → Occurs T R → a ∉ P.side t → b ∈ P.side t → b ∉ R.side r → a ∈ R.side r →
    closure (R.side r.opp) ⊆ P.side t →
    |realSideMean k R r - d - realSideMean h P t| < 2 * heightGap →
    ∃ X u, DirectChild S P t X ∧ X.side u ⊆ P.side t ∧
      (closure (R.side r.opp) ⊆ X.side u ∨
        R.side r.opp = X.side u ∧ realSideMean h P t = realSideMean k R r - d)

/-- Meetings control the actual product, in both orders. -/
def Gap1 : Prop := S43.U6_1a → JointLocality → ∀ Q : ProbabilityMeasure WallSample,
  P203.SphereGeometry false (Q : Measure WallSample) →
  P203.LocalDiskLimit false (Q : Measure WallSample) → ∀ A : Config → Prop,
  (∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω) (g : d.Ω → PlaneField)
    (v : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v → MeetingBounds d P g v →
    ∀ᵐ ω ∂P, ω ∈ d.G → A (d.config ω)) →
  (∀ᵐ y ∂fullPair (Q : Measure WallSample) (movedLaw Q .inversion),
    Everywhere pole (Generator.inversion.homeo pole) A y) ∧
  ∀ᵐ y ∂fullPair (movedLaw (Q : Measure WallSample) .inversion) Q,
    Everywhere (Generator.inversion.homeo pole) pole A y

/-- Annulus estimate. Let `K` be the closed complement of the other side, `K ⊆ U` the base side, `G` the
first gasket, `c`, `e` the two heights, say `e ≥ c + 2λ`. Freeze base and joint record (P1065.Freezing).
The union record of `G` and `K` (kernels multiplied on disks as in P1065.Gap4; JointLocality.1 asks for
simply connected components, which fail here) has mean `v' ≤ e`. Take averages `μ` over curves near
`∂K`, scaled so that `y = e·m - v(μ)` is bounded. Conditional Laplace transforms give
`E exp(-s y' - s²/2 (Var - Var')) = exp(-s y)`, `y' ≥ 0`. If `G` meets `K`, `Var - Var'` tends to
infinity, so `exp(-s C) ≤ P(G misses K)`; let `s` tend to 0. `K` is connected, hence lies in one child.
P206.measurable_green_side, P1020Interfaces, P25Mean. -/
def Gap2 : Prop := S43.U6_1a → JointLocality → Freezing →
  ∀ (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω) (g : d.Ω → PlaneField)
    (v : d.Ω → ℂ → ℝ), IsMeeting d P ℛ g v → MeetingBounds d P g v →
    ∀ᵐ ω ∂P, ω ∈ d.G → Annulus (d.config ω)

/-- HARD CORE, not cut further: equal heights. The first layer may reach the other loop with positive
probability, and then that loop has to BE a child loop. A joint record of the two sides does not suffice. By a hand argument it is as strong as the inversion invariance of the whole-plane nested CLE4
(Kemppainen and Werner), which the paper cites. It must NOT be proved from S43.WholePlaneMobius: that
statement is derived from this one. No line estimate. -/
def Gap3 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  CrosscutExclusion → DiskStabilization → ∀ Q : ProbabilityMeasure WallSample,
    P203.SphereGeometry false (Q : Measure WallSample) →
    P203.LocalDiskLimit false (Q : Measure WallSample) →
    ∀ᵐ x ∂pairLaw Q .inversion, ∀ (h k : PlaneField) (j : ℤ),
      ChartLift x.1 h → ChartLift x.1 k → ChartAligned h k j →
      RootedSphereHierarchy pole h x.2.1 →
      RootedSphereHierarchy (Generator.inversion.homeo pole) k x.2.2 →
      NearSeparator pole (Generator.inversion.homeo pole) h k x.2.1 x.2.2
        ((j : ℝ) * commonPeriod) ∧
      NearSeparator (Generator.inversion.homeo pole) pole k h x.2.2 x.2.1
        (-((j : ℝ) * commonPeriod))

/-- Conditioning on the base record, needed by `Gap2`. -/
def Gap4 : Prop := Freezing

theorem Gap1_of_P1065 (h1 : P1065.Gap1) (h2 : P1065.Gap2) (h3 : P1065.Gap3)
    (h4 : P1065.Gap4) (h5 : P1065.Gap5) : Gap1 := by
  intro hF hj Q hg hl A hA
  have hQ : RootLaw pole (Q : Measure WallSample) := h1 hF Q hg hl
  have hM : RootLaw (Generator.inversion.homeo pole)
    (movedLaw (Q : Measure WallSample) .inversion) := h2 _ hQ _
  have key : ∀ (a b : ST3.Sphere) (ρ σ : Measure WallSample) [IsProbabilityMeasure ρ]
      [IsProbabilityMeasure σ], RootLaw a ρ → RootLaw b σ →
      ∀ᵐ y ∂fullPair ρ σ, Everywhere a b A y := by
    intro a b ρ σ _ _ hρ hσ
    obtain ⟨ι, _, d, P, hd, hc⟩ := h3 a b ρ σ hρ hσ
    refine hc A fun n => ?_
    obtain ⟨ℛ, g, v, hm⟩ := h4 hF hj (d n) (P n) (hd n)
    exact hA _ _ ℛ g v hm (h5 hF hj _ _ ℛ g v (hd n) hm)
  exact ⟨key _ _ _ _ hQ hM, key _ _ _ _ hM hQ⟩

/-- One sample, one order of the systems. -/
theorem separator_of {a b : ST3.Sphere} {h k m : PlaneField} {S T : WallSystem} {p : Bool}
    {J : AuxiliaryField} {d i : ℝ} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hm : IsRealLift J m) (hh : OffZero h m i) (hk : OffZero k m (i - d))
    (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy b k T)
    (hf : Everywhere a b Annulus (J, (S, T))) (hn : NearSeparator a b h k S T d) :
    SeparatorComparison a b h k S T d := by
  intro P R t r hP hR ha hb hb' ha' hsub
  by_cases hg : |realSideMean k R r - d - realSideMean h P t| < 2 * heightGap
  · exact hn P R t r hP hR ha hb hb' ha' hsub hg
  have h1 := trace_offZero (P205.sideChart_spec (hS.1 P hP).1 t).1 hh ((hs.1 P hP).2 t)
  have h2 := trace_offZero (P205.sideChart_spec (hT.1 R hR).1 r).1 hk ((ht.1 R hR).2 r)
  obtain ⟨X, u, hX, h3, h4⟩ := hf P R t r m _ _ hP hR ha hb' hm h1 h2 hsub (by
    refine (not_lt.1 hg).trans_eq (congrArg abs ?_)
    change _ = (realSideMean k R r + (i - d)) - (realSideMean h P t + i)
    ring)
  exact ⟨X, u, hX, h3, Or.inl h4⟩

theorem Gap5_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) : P1018.Gap5 := by
  intro hF hj hb hx hd Q hg hl
  obtain ⟨hf, hb'⟩ := h1 hF hj Q hg hl Annulus (h2 hF hj h4)
  have hr := ae_fullPair_swap (Q : Measure WallSample) (movedLaw Q .inversion) hb'
  filter_upwards [ae_pairLaw_of Q hg.field .inversion (hf.and hr),
    (P1063.Gap1_of Q hg .inversion).2.2.2, h3 hF hj hb hx hd Q hg hl]
    with x hx hv hnear h k j hh hk hhk hs ht
  obtain ⟨J, hJ, hf, hr⟩ := hx
  have hlift : IsRealLift J J.rep := Lib.N21_2.reduce_rep commonPeriod_pos J
  obtain ⟨i, hi⟩ := chart_aligned_of_lifts hh (k := J.rep) hJ
  have hm : OffZero h J.rep ((i : ℝ) * commonPeriod) := fun φ hφ => aligned_apply hi φ hφ
  have hn : OffZero k J.rep ((i : ℝ) * commonPeriod - (j : ℝ) * commonPeriod) := fun φ hφ => by
    rw [aligned_apply hi φ hφ, aligned_apply hhk φ hφ]
    ring
  have hn' : OffZero h J.rep ((i : ℝ) * commonPeriod - (j : ℝ) * commonPeriod -
      -((j : ℝ) * commonPeriod)) := by
    simpa only [sub_neg_eq_add, sub_add_cancel] using hm
  obtain ⟨n1, n2⟩ := hnear h k j hh hk hhk hs ht
  exact ⟨separator_of hv.1 hv.2 hlift hm hn hs ht hf n1,
    separator_of hv.2 hv.1 hlift hn hn' ht hs hr n2⟩

#print axioms Gap1_of_P1065
#print axioms Gap5_plan

end CriticalFK.P1225
