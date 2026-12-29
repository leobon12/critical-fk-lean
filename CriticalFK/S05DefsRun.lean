import CriticalFK.S05DefsSurfaces
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Deterministic extraction from a parent field and an independent branch.
Rational interior probes enumerate components, never their disk payloads.
All limits, inverse clocks, inverse boundary maps and conformal charts are
total; their good-law properties are separate obligations. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def rationalPoint (n : ℕ) : ℂ :=
  let q := (Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)
  (q.1 : ℝ) + (q.2 : ℝ) * Complex.I

def firstProbe (U : Set ℂ) : ℕ :=
  if h : ∃ n, rationalPoint n ∈ U then Nat.find h else 0

def componentChart (U : Set ℂ) : ℂ → ℂ :=
  if h : ∃ f : ℂ → ℂ, IsComponentChart U f ∧ f 0 = rationalPoint (firstProbe U) ∧
      (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re then radialExtension h.choose
  else fun _ => 0

def primePreimage (f : ℂ → ℂ) (p : ℂ) : ℂ :=
  S04.circleFrom 1 (sInf {a : ℝ | a ∈ Icc 0 1 ∧ f (S04.circleFrom 1 a) = p})

def inverseChart (f : ℂ → ℂ) (p : ℂ) : ℂ :=
  if h : ∃! z, z ∈ IGBlueprint.D ∧ f z = p then h.exists.choose else 0

/-- Source access uses the Loewner inverse approach from the upper half-plane.
It is not an arbitrary preimage of the physical tip. -/
def tipPrime (d : MarkedD) (g : Geometry) (s : ℝ≥0) (f : ℂ → ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => inverseChart f
    (value (parentChart d (pt (QuantumZipper.fwdMapInv
      (fun u => g.driver u.toNNReal) s (Complex.I / ((n : ℂ) + 1))))))

def stateAt (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) : Component D :=
  let f := componentChart (targetComponent d g s)
  let disk := pulledDisk γ d.1.1 f
  let source := tipPrime d g s f
  let target := primePreimage f d.2
  { disk := (disk, source), chart := f, source := source, target := target,
    boundary := disk.2.2,
    prime := fun i q => S04.boundaryLabel disk.2.2 target
      ((if i then q else -q) / (disk.2.2 univ).toReal) }

def splitAt (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) : Split :=
  let c := stateAt γ d g s
  let x := (S04.arcMeasure c.boundary c.source c.target univ).toReal
  (x, (c.boundary univ).toReal - x)

def birthTime (d : MarkedD) (g : Geometry) (q : ℂ) : ℝ≥0∞ :=
  ⨅ s : {s : ℝ≥0 // q ∉ targetComponent d g s}, (s.val : ℝ≥0∞)

def bornRegion (d : MarkedD) (g : Geometry) (q : ℂ) : Set ℂ :=
  connectedComponentIn (complementAt d g (birthTime d g q).toNNReal) q

def isPositiveBirth (g : Geometry) (s : ℝ≥0) : Prop :=
  ∃ n a b, g.excursion n = some (a, b) ∧ s = b

/-- The side whose length jumps, in the convention of `splitAt` and `sidePrime`:
`false` is the arc counterclockwise from tip to target, the POSITIVE half-line of
`parentChart`. Force left of the driver: the left bank closes up, the loop is
counterclockwise and its outer side lies on the right of the tip, side `false`.
A cut region seen on the right of the driver just before the cut: side `false`.
The excursion is the one with the least index. -/
def birthSide (d : MarkedD) (g : Geometry) (q : ℂ) : Bool :=
  let s := (birthTime d g q).toNNReal
  if h : ∃ n a, g.excursion n = some (a, s) then
    let a := ((g.excursion (Nat.find h)).getD (0, 0)).1
    decide (g.driver ((a + s) / 2) - g.force ((a + s) / 2) < 0)
  else decide (∀ᶠ u in 𝓝[<] s,
    (QuantumZipper.fwdMap (fun t => g.driver t.toNNReal) u
      (value (IGBlueprint.InverseOn (parentChart d) half (pt q)))).re < 0)

/-- The start of the excursion of least index which ends at `s` (the one of `birthSide`). -/
def startOf (g : Geometry) {s : ℝ≥0} (h : ∃ n a, g.excursion n = some (a, s)) : ℝ≥0 :=
  ((g.excursion (Nat.find h)).getD (0, 0)).1

theorem startOf_spec (g : Geometry) {s : ℝ≥0} (h : ∃ n a, g.excursion n = some (a, s)) :
    g.excursion (Nat.find h) = some (startOf g h, s) := by
  obtain ⟨a, ha⟩ := Nat.find_spec h
  rw [startOf, ha]; rfl

/-- Each component occurs once, at its least rational interior probe.
The raw quantum time is filled in only after the common clock is recovered. -/
def rawCut (γ : ℝ) (d : MarkedD) (g : Geometry) (n : ℕ) : Option (PinchDisk D) :=
  let q := rationalPoint n
  let s := birthTime d g q
  let U := bornRegion d g q
  if q ∈ IGBlueprint.D ∧ s < ⊤ ∧ q ∈ U ∧
      n = firstProbe U ∧ U ≠ targetComponent d g s.toNNReal then
    let f := componentChart U
    let ds := pulledDisk γ d.1.1 f
    let root := parentTrace d g s.toNNReal
    let p := primePreimage f root
    let side := birthSide d g q
    let l := (ds.2.2 univ).toReal
    some {
      disk := (ds, p), time := s.toNNReal, side := side,
      positive := decide (isPositiveBirth g s.toNNReal), perimeter := l,
      root := root, chart := f, boundary := ds.2.2,
      prime := fun h => S04.boundaryLabel ds.2.2 p ((if side then h else -h) / l) }
  else none

def quantumClock (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) : ℝ :=
  recoveredClock γ (rawCut γ d g) 0 s

def completeAt (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0) : ℝ≥0 :=
  sInf {s | (t : ℝ) < quantumClock γ d g s}

def duration (γ : ℝ) (d : MarkedD) (g : Geometry) : ℝ≥0∞ :=
  ⨆ s, ENNReal.ofReal (quantumClock γ d g s)

/-- The raw split at the clock time `t`. -/
def rawSplit (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0) : Split :=
  if (t : ℝ≥0∞) < duration γ d g then splitAt γ d g (completeAt γ d g t) else 0

/-- The unique càdlàg version of the raw splits, with a total zero fallback. -/
def pathReadout (γ : ℝ) (d : MarkedD) (g : Geometry) : LengthPath :=
  if h : ∃ z : LengthPath, ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = rawSplit γ d g t.toNNReal then h.choose else constantLengths 0

/-- Two right continuous paths which agree at almost every time are equal. -/
theorem eq_of_ae {z w : ℝ≥0 → Split} (hz : IsCadlag z) (hw : IsCadlag w)
    (h : ∀ᵐ t : ℝ, 0 < t → z t.toNNReal = w t.toNNReal) : z = w := by
  funext t
  refine tendsto_nhds_unique_of_frequently_eq (hz.isRightContinuous t) (hw.isRightContinuous t) ?_
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨u, hu, hUu⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (show t < t + 1 by simp)).1 (mem_nhdsWithin_of_mem_nhds hU)
  have h1 : ∃ x ∈ Ioo (t : ℝ) u, 0 < x → z x.toNNReal = w x.toNNReal := by
    by_contra hn
    push Not at hn
    have h0 : 0 < volume (Ioo (t : ℝ) u) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.2 (NNReal.coe_lt_coe.2 hu)
    refine h0.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    have := hn x hx
    simpa using this
  obtain ⟨x, hx, e⟩ := h1
  have hx0 : 0 < x := t.coe_nonneg.trans_lt hx.1
  have hc : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0.le
  have a1 : t < x.toNNReal := NNReal.coe_lt_coe.1 (by rw [hc]; exact hx.1)
  have a2 : x.toNNReal < u := NNReal.coe_lt_coe.1 (by rw [hc]; exact hx.2)
  exact ⟨x.toNNReal, hUu ⟨a1.le, a2⟩, e hx0, a1⟩

theorem pathReadout_of {γ : ℝ} {d : MarkedD} {g : Geometry} {z : LengthPath}
    (h : ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = rawSplit γ d g t.toNNReal) : pathReadout γ d g = z := by
  have H : ∃ z : LengthPath, ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = rawSplit γ d g t.toNNReal := ⟨z, h⟩
  unfold pathReadout
  rw [dite_eq_left H]
  refine Subtype.ext (eq_of_ae H.choose.2 z.2 ?_)
  filter_upwards [H.choose_spec, h] with t a b ht using (a ht).trans (b ht).symm

/-- **What the readout in another chart needs**: equal raw splits at almost every time, nothing at exceptional times. -/
theorem pathReadout_congr {γ : ℝ} {d d' : MarkedD} {g g' : Geometry}
    (h : ∀ᵐ t : ℝ, 0 < t → rawSplit γ d g t.toNNReal = rawSplit γ d' g' t.toNNReal) : pathReadout γ d g = pathReadout γ d' g' := by
  by_cases H : ∃ z : LengthPath, ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = rawSplit γ d g t.toNNReal
  · obtain ⟨z, hz⟩ := H
    rw [pathReadout_of hz]
    exact (pathReadout_of (by filter_upwards [hz, h] with t a b ht using (a ht).trans (b ht))).symm
  · have H' : ¬ ∃ z : LengthPath, ∀ᵐ t : ℝ, 0 < t → z.val t.toNNReal = rawSplit γ d' g' t.toNNReal := fun ⟨z, hz⟩ =>
      H ⟨z, by filter_upwards [hz, h] with t a b ht using (a ht).trans (b ht).symm⟩
    unfold pathReadout
    rw [dite_eq_right H, dite_eq_right H']

def lengthReadout (γ : ℝ) (d : MarkedD) (g : Geometry) : LengthPath :=
  if γ = 2 then pathReadout γ d g else
  let z := fun t : ℝ≥0 => if (t : ℝ≥0∞) < duration γ d g then
    splitAt γ d g (completeAt γ d g t) else 0
  if h : IsCadlag z then ⟨z, h⟩ else constantLengths 0

/-- Away from the critical parameter the original pointwise reader is retained. -/
theorem lengthReadout_ne_two {γ : ℝ} (hγ : γ ≠ 2) (d : MarkedD) (g : Geometry) :
    lengthReadout γ d g =
      (let z := fun t : ℝ≥0 => if (t : ℝ≥0∞) < duration γ d g then
        splitAt γ d g (completeAt γ d g t) else 0
       if h : IsCadlag z then ⟨z, h⟩ else constantLengths 0) := by
  simp only [lengthReadout, if_neg hγ]

theorem lengthReadout_two (d : MarkedD) (g : Geometry) :
    lengthReadout 2 d g = pathReadout 2 d g := by
  simp [lengthReadout]

/-- A raw càdlàg path agrees with the total length reader. -/
theorem pathReadout_eq {γ : ℝ} {d : MarkedD} {g : Geometry}
    (h : IsCadlag (rawSplit γ d g)) : pathReadout γ d g = lengthReadout γ d g := by
  by_cases hγ : γ = 2
  · subst γ; exact (lengthReadout_two d g).symm
  · have e : lengthReadout γ d g = ⟨rawSplit γ d g, h⟩ := by
      rw [lengthReadout_ne_two hγ]
      exact dite_eq_left h
    rw [e]
    exact pathReadout_of (ae_of_all _ fun _ _ => rfl)

/-- Every nonzero value of the old reader also identifies its càdlàg version. -/
theorem pathReadout_of_ne {γ : ℝ} {d : MarkedD} {g : Geometry}
    (h : ∃ t, (lengthReadout γ d g).val t ≠ 0) : pathReadout γ d g = lengthReadout γ d g := by
  by_cases hγ : γ = 2
  · subst γ; exact (lengthReadout_two d g).symm
  · refine pathReadout_eq ?_
    by_contra hn
    obtain ⟨t, ht⟩ := h
    refine ht ?_
    have e : lengthReadout γ d g = constantLengths 0 := by
      rw [lengthReadout_ne_two hγ]
      exact dite_eq_right hn
    rw [e]; rfl

def run (γ : ℝ) (d : MarkedD) (g : Geometry) : E where
  geometry := { g with
    full := parentTrace d g,
    trunk := fun t => parentTrace d g (completeAt γ d g t),
    clock := fun s => (quantumClock γ d g s).toNNReal,
    complete := completeAt γ d g }
  lengths := lengthReadout γ d g
  lifetime := duration γ d g
  remaining t := if (t : ℝ≥0∞) < duration γ d g then
    some (stateAt γ d g (completeAt γ d g t)) else none
  offspring n := (rawCut γ d g n).map fun c =>
    { c with time := (quantumClock γ d g c.time).toNNReal }

def diskExploration (γ : ℝ) (z : Split) : Measure E :=
  ((J γ z).prod (branchLaw (kappa γ))).map (fun p => run γ p.1 p.2)

/-- Enumerating finite jump lists from the length path is an obligation:
the raw rational-probe indexing itself is deliberately NOT declared visible
in the length filtration. Laws quantify selectors of (time, side) below. -/
def cutAt (e : E) (t : ℝ≥0) (i : Bool) : Option (PinchDisk D) :=
  if h : ∃ n c, e.offspring n = some c ∧ c.time = t ∧ c.side = i
  then e.offspring (Nat.find h) else none

def jumpPayload (e : E) (p : ℝ≥0 × Bool) (F : D → ℝ≥0∞) : ℝ≥0∞ :=
  match cutAt e p.1 p.2 with | none => 0 | some c => F c.disk

def jumpKernel (γ : ℝ) (e : E) (p : ℝ≥0 × Bool) (F : D → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ d, F d ∂K γ |sideValue (jump e.lengths p.1) p.2|

/-- Version independent of the geometry-based enumeration, at a DETERMINISTIC
time `τ`, on the space of records. The requirement on the test event is asked
almost surely: the length past does not see the separate field `lifetime`, so asked
at every record it leaves only the empty event. For a
random time use `MarkedFactorizationOn`. -/
def MarkedFactorization (γ : ℝ) (P : Measure E) (τ : E → ℝ≥0)
    (past : MeasurableSpace E) : Prop :=
  ∀ n : ℕ, ∀ pick : E → Fin n → ℝ≥0 × Bool, Measurable[past] pick →
  (∀ e, Function.Injective (pick e)) →
  ∀ F : MarkedD → ℝ≥0∞, Measurable F → MarkInvariant γ F →
  (∀ d, F d ≤ 1) → ∀ G : Fin n → D → ℝ≥0∞,
  (∀ i, Measurable (G i)) → (∀ i, RootInvariant γ (G i)) →
  (∀ i d, G i d ≤ 1) → ∀ A : Set E, MeasurableSet[past] A →
  (∀ᵐ e ∂P, e ∈ A → Survives e (τ e) ∧ ∀ i,
    0 < (pick e i).1 ∧ (pick e i).1 ≤ τ e ∧
    sideValue (jump e.lengths (pick e i).1) (pick e i).2 ≠ 0) →
  (∫⁻ e in A, postValue e (τ e) F * ∏ i, jumpPayload e (pick e i) (G i) ∂P) =
    ∫⁻ e in A, (∫⁻ d, F d ∂J γ (e.lengths.val (τ e))) *
      ∏ i, jumpKernel γ e (pick e i) (G i) ∂P

/-- The same factorization with all integrals on the sample space `Ω` of the
records `X ω`, for random times `τ` too. A measurable function of the record reads
`e.remaining` at countably many times only, so `e.remaining (τ e)` at a time with a
diffuse law has no meaning for an integral over records: the lower integral is 0. -/
def MarkedFactorizationOn {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (μ : Measure Ω)
    (X : Ω → E) (τ : E → ℝ≥0) (past : MeasurableSpace E) : Prop :=
  ∀ n : ℕ, ∀ pick : E → Fin n → ℝ≥0 × Bool, Measurable[past] pick →
  (∀ e, Function.Injective (pick e)) →
  ∀ F : MarkedD → ℝ≥0∞, Measurable F → MarkInvariant γ F →
  (∀ d, F d ≤ 1) → ∀ G : Fin n → D → ℝ≥0∞,
  (∀ i, Measurable (G i)) → (∀ i, RootInvariant γ (G i)) →
  (∀ i d, G i d ≤ 1) → ∀ A : Set E, MeasurableSet[past] A →
  (∀ᵐ p ∂μ, X p ∈ A → Survives (X p) (τ (X p)) ∧ ∀ i,
    0 < (pick (X p) i).1 ∧ (pick (X p) i).1 ≤ τ (X p) ∧
    sideValue (jump (X p).lengths (pick (X p) i).1) (pick (X p) i).2 ≠ 0) →
  (∫⁻ p in X ⁻¹' A, postValue (X p) (τ (X p)) F *
      ∏ i, jumpPayload (X p) (pick (X p) i) (G i) ∂μ) =
    ∫⁻ p in X ⁻¹' A, (∫⁻ d, F d ∂J γ ((X p).lengths.val (τ (X p)))) *
      ∏ i, jumpKernel γ (X p) (pick (X p) i) (G i) ∂μ

example (γ : ℝ) (d : MarkedD) (g : Geometry) :
    (run γ d g).lifetime = duration γ d g := rfl
example (e : E) (t : ℝ≥0) (i : Bool)
    (h : ¬ ∃ n c, e.offspring n = some c ∧ c.time = t ∧ c.side = i) :
    cutAt e t i = none := by simp [cutAt, h]

end CriticalFK.S05
