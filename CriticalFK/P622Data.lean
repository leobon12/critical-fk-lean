import CriticalFK.S49Statements4

/-! P622: input data for the punctured-chart to closed-record conversion. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P622
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)
open S49

/-- The data and precisely the hypotheses of `S49.E5_valid`. -/
structure ValidInput where
  r : Rec deletedPlane
  q : S08.QuantumPair
  Δ : Bool → LoopCollection
  a : ℂ
  x : ST2.State
  Γ : LoopCollection
  L : Loop
  M : ST3.Sphere ≃ₜ ST3.Sphere
  hole : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core
  simpleOld : r.1.1.2.IsSimpleDisjoint
  simpleNew : Γ.IsSimpleDisjoint
  simpleLoop : L.IsSimple
  pair : PairOf r q Δ
  state : StateOf r.1.1.1 a x
  dilation : ∀ z : ℂ, M (pt z) = pt (a * z)
  seen : SeenThrough M r.1.1.2 Γ r.1.2 L
  total : mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1
  outerPos : 0 < mass 2 r.rim.core.1
  innerPos : 0 < mass 2 r.core.1
  lenFirst : S04.CircleLength q.2.1.1.2.2 q.1.1
  lenSecond : S04.CircleLength q.2.1.2.2.2 q.1.1
  avoidsMark : ∀ i : Occurrence r.1.1.2, (occurrenceLoop i).trace ⊆ pt '' {0}ᶜ
  regSphere : ∀ M' : ST3.Sphere ≃ₜ ST3.Sphere, ST2.IsMobius M' →
    NegSobolev (1 / 8) (ST2.localField 2 (ST2.recoordinate 2 x.1 M'))
  regFirst : NegSobolev (1 / 8) q.2.1.1.1
  regSecond : NegSobolev (1 / 8) q.2.1.2.1

def pairDisk (v : ValidInput) (s : Bool) : S04.DiskState :=
  if s then v.q.2.1.2 else v.q.2.1.1

/-- A closed chart with its specified values off the area mark. These values,
not an arbitrary disk automorphism, fix the boundary phase and decoration. -/
structure ClosedCharts (v : ValidInput) where
  e : Bool → S08.SphereClosureMap
  inj : ∀ s, Function.Injective (e s)
  z₁ : ℂ
  z₂ : ℂ
  u₁ : ℝ
  u₂ : ℝ
  b : ℂ → ℂ
  c : ℂ → ℂ
  first : SideOf (areaOf v.r) v.r.core v.q.2.1.1 (v.Δ false) z₁ u₁
  second : SideOf (areaOf v.r) v.r.rim.core v.q.2.1.2 (v.Δ true) z₂ u₂
  phase : v.q.2.2 = Int.fract (-(u₁ + u₂))
  inner : RingChart 0 (inside v.r.1.2) (flat v.r.1.2.trace) v.r.2.1 b
  outer : RingChart 0 (outside deletedPlane v.r.1.2) (flat v.r.1.2.trace) v.r.2.1 c
  radiusZero : v.r.rim.1 = 0
  innerField : v.r.core.1 = chg 2 pWin b v.r.1.1.1
  outerField : v.r.rim.core.1 = chg 2 pWin c v.r.1.1.1
  firstValues : ∀ w ∈ ring 0, S08.closureExtension (e false)
    (rootMap z₁ (w / label 2 v.r.core.1 u₁)) = v.M.symm (pt (b w))
  secondValues : ∀ w ∈ ring 0, S08.closureExtension (e true)
    (rootMap z₂ (w / label 2 v.r.rim.core.1 u₂)) = v.M.symm (pt (c w))
  chart : ∀ s, ∃ (N : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius N ∧
    DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ InjOn φ (Metric.ball 0 1) ∧
    (fun w => N (pt (φ w))) '' Metric.ball 0 1 = S08.sideDomain v.L s ∧
    ∀ w ∈ Metric.ball (0 : ℂ) 1, S08.closureExtension (e s) w = N (pt (φ w))

theorem valid_parameters (v : ValidInput) :
    0 < v.q.1.1 ∧ 0 < v.q.1.2 ∧ v.q.1.2 < 1 ∧ v.q.2.2 ∈ Ico 0 1 := by
  obtain ⟨z₁, z₂, u₁, u₂, _, _, hq, hphase⟩ := v.pair
  have hA : 0 < areaOf v.r := ENNReal.toReal_pos v.state.2.1.ne' v.state.2.2.1.ne
  have hi : 0 < (mass 2 v.r.core.1).toReal :=
    ENNReal.toReal_pos v.innerPos.ne' v.hole.finite.1.2.2.ne
  have hoFin : mass 2 v.r.rim.core.1 < ⊤ := by
    apply lt_of_le_of_lt (le_add_right le_rfl)
    rw [← v.total]
    exact v.state.2.2.1
  have ho : 0 < (mass 2 v.r.rim.core.1).toReal :=
    ENNReal.toReal_pos v.outerPos.ne' hoFin.ne
  have hp : 0 < (perim 2 v.r.core.1).toReal :=
    ENNReal.toReal_pos v.hole.finite.1.1.ne' v.hole.finite.1.2.1.ne
  have hsum : areaOf v.r = (mass 2 v.r.rim.core.1).toReal + (mass 2 v.r.core.1).toReal := by
    rw [areaOf, v.total, ENNReal.toReal_add hoFin.ne v.hole.finite.1.2.2.ne]
  rw [hq, hphase]
  exact ⟨div_pos hp (Real.sqrt_pos.2 hA), div_pos hi hA,
    (div_lt_one hA).2 (by linarith), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩


#print axioms valid_parameters
end CriticalFK.P622
