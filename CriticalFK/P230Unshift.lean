import CriticalFK.P230Path
import CriticalFK.P230Readout
import CriticalFK.S11DefsScaling

/-! P230: remove the local constants from all copies; the readouts of the comparison without
constants give the scaled readouts (deterministic). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S11 S07

/-- The disk of a chart without the constant. -/
def unshQ (a : ℝ) (q : QuantumChart) : QuantumChart := ⟨resc (-a) q.disk, q.chart⟩

/-- All copies without their constants; walls, roots and charts stay. -/
def unsh (a : ℕ → ℝ) (b : ComparisonBase) : ComparisonBase where
  scalar := b.scalar
  liouville s := shift (b.liouville s) (-a s)
  roots := b.roots
  quantum s n := unshQ (a s) (b.quantum s n)

def unshS (a : ℕ → ℝ) (w : ComparisonSample) : ComparisonSample := (unsh a w.1, w.2)

theorem unsh_present (d : DepthReader) (a : ℕ → ℝ) (b : ComparisonBase) (s n : ℕ) :
    Present d (unsh a b) s n ↔ Present d b s n := Iff.rfl

theorem unsh_scalar (d : DepthReader) (a : ℕ → ℝ) (b : ComparisonBase) (s n : ℕ) :
    unitScalar d (unsh a b) s n = unitScalar d b s n := rfl

/-- The marks and the geometry of one slot and one target. -/
def slotMarks (w : ComparisonSample) (s n j : ℕ) : S05.MarkedD :=
  (((w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j)

def slotGeometry (d : DepthReader) (w : ComparisonSample) (s n j : ℕ) : S05.Geometry :=
  (signedExploration ((slotCaller d w.1 s n).node.mean * S10.heightGap) (w.2 s n).1
    ((w.2 s n).2 j) (unitScalar d w.1 s n)).geometry

theorem fullBranch_eq (d : DepthReader) (w : ComparisonSample) (s n j : ℕ) :
    fullBranch d w s n ((w.2 s n).2 j) =
      cutReadout 2 (slotMarks w s n j, slotGeometry d w s n j) := rfl

theorem unshS_geometry (d : DepthReader) (a : ℕ → ℝ) (w : ComparisonSample) (s n j : ℕ) :
    slotGeometry d (unshS a w) s n j = slotGeometry d w s n j := rfl

/-- What the almost sure part must give for a slot. -/
structure SlotGood (d : DepthReader) (w : ComparisonSample) (s n j : ℕ) : Prop where
  good : ∃ g, Good (slotMarks w s n j) g ∧
    ∀ d', cutReadout 2 (d', slotGeometry d w s n j) = cutReadout 2 (d', g)
  uniform : ∀ T : ℝ≥0, (T : ℝ≥0∞) < (branchPath (fullBranch d w s n ((w.2 s n).2 j))).1 →
    UniformClock (branchPath (fullBranch d w s n ((w.2 s n).2 j))) T

theorem SlotGood.run {d : DepthReader} {w : ComparisonSample} {s n j : ℕ}
    (h : SlotGood d w s n j) (a : ℕ → ℝ) : RunScaled (fac (-a s))
      (fullBranch d w s n ((w.2 s n).2 j)) (fullBranch d (unshS a w) s n ((w.2 s n).2 j)) := by
  obtain ⟨g, hg, e⟩ := h.good
  have hs : Shifted (-a s) (slotMarks w s n j) (slotMarks (unshS a w) s n j) := ⟨rfl, rfl, rfl⟩
  have e1 : fullBranch d w s n ((w.2 s n).2 j) = cutReadout 2 (slotMarks w s n j, g) := e _
  have e2 : fullBranch d (unshS a w) s n ((w.2 s n).2 j) =
      cutReadout 2 (slotMarks (unshS a w) s n j, g) := e _
  rw [e1, e2]
  exact hg.run hs

theorem fac_ratio (x y : ℝ) : (⟨Real.exp (x - y), (Real.exp_pos _).le⟩ : ℝ≥0) =
    (fac (-x))⁻¹ * fac (-y) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_inv, fac_coe, fac_coe, ← Real.exp_neg, ← Real.exp_add]
  show Real.exp (x - y) = _
  congr 1; ring

theorem fac_ratio_real (x y : ℝ) : Real.exp (x - y) = (fac (-x) : ℝ)⁻¹ * fac (-y) := by
  have := congrArg NNReal.toReal (fac_ratio x y)
  rwa [NNReal.coe_mul, NNReal.coe_inv] at this

/-- The boundary measure of a slot without the constant. -/
theorem unsh_boundary (w : ComparisonSample) (a : ℕ → ℝ) (s n : ℕ) (V : Window) :
    localBoundaryMeasure (unshS a w) s n V =
      ENNReal.ofReal (Real.exp (-a s)) • localBoundaryMeasure w s n V := by
  have e : (((unshS a w).1.quantum s n).disk.2.2 : Measure ℂ) =
      ENNReal.ofReal (Real.exp (-a s)) • ((w.1.quantum s n).disk.2.2 : Measure ℂ) := by
    show ((fac (-a s) • (w.1.quantum s n).disk.2.2 : FiniteMeasure ℂ) : Measure ℂ) = _
    rw [FiniteMeasure.toMeasure_smul]
    rfl
  unfold localBoundaryMeasure
  rw [e]
  show (Measure.map (w.1.quantum s n).embed _).restrict _ = _
  rw [Measure.map_smul _ (w.1.quantum s n).continuous_embed.measurable.aemeasurable,
    Measure.restrict_smul]

theorem weylBoundary_of {d : DepthReader} {w : ComparisonSample} {U : Window} {a : ℕ → ℝ}
    (H : S11.LocalLengthReadouts d (unshS a w) U) : WeylBoundary d w U a := by
  intro s n r m V arc h1 h2 hV harc hs
  have h := H.1 s n r m V arc h1 h2 hV harc hs
  rw [unsh_boundary, unsh_boundary, Measure.restrict_smul, Measure.restrict_smul] at h
  have h' := congrArg (fun μ : Measure Sph => ENNReal.ofReal (Real.exp (a s)) • μ) h
  simp only [smul_smul] at h'
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one,
    one_smul] at h'
  rw [h', sub_eq_add_neg]

/-- The conclusions of one matched segment, for two pairs of rescaled runs. -/
theorem scaled_conclusions {B B' C C' : CriticalBranch} {x y : ℝ} {f g : ℂ → Sph} {U : Window}
    {t u v z : ℝ≥0} (r1 : RunScaled (fac (-x)) B B') (r2 : RunScaled (fac (-y)) C C')
    (u1 : UniformClock (branchPath B) u) (u2 : UniformClock (branchPath C) z)
    (htu : t ≤ u) (hvz : v ≤ z)
    (H : ∀ F G : Finset (ℝ≥0 × S07.Side),
      P229.SharedJumps B' C' f g (fac (-x) * t) (fac (-x) * u) (fac (-y) * v) (fac (-y) * z) U F G →
      P229.SharedJumps C' B' g f (fac (-y) * v) (fac (-y) * z) (fac (-x) * t) (fac (-x) * u) U G F →
      (∀ side, localIncrement (branchPath B') side (fac (-x) * t) (fac (-x) * u) F =
        localIncrement (branchPath C') side (fac (-y) * v) (fac (-y) * z) G) ∧
      elapsedClock (branchPath B') (fac (-x) * t) (fac (-x) * u) F =
        elapsedClock (branchPath C') (fac (-y) * v) (fac (-y) * z) G ∧
      (SameFrontier B' C' f g (fac (-x) * t) (fac (-y) * v) U → F = ∅ → G = ∅ →
        fac (-x) * t < fac (-x) * u →
        ∀ δ : ℝ≥0, δ ≤ fac (-x) * u - fac (-x) * t →
          (branchPath B').2.val (fac (-x) * t + δ) = (branchPath C').2.val (fac (-y) * v + δ)))
    (F G : Finset (ℝ≥0 × S07.Side)) (hF : P229.SharedJumps B C f g t u v z U F G)
    (hG : P229.SharedJumps C B g f v z t u U G F) :
    (∀ side, localIncrement (branchPath B) side t u F =
      Real.exp (x - y) * localIncrement (branchPath C) side v z G) ∧
    elapsedClock (branchPath B) t u F = Real.exp (x - y) * elapsedClock (branchPath C) v z G ∧
    (SameFrontier B C f g t v U → F = ∅ → G = ∅ → t < u → ∀ δ : ℝ≥0, δ ≤ z - v →
      (branchPath B).2.val (t + ⟨Real.exp (x - y), (Real.exp_pos _).le⟩ * δ) =
        Real.exp (x - y) • (branchPath C).2.val (v + δ)) := by
  have hs : Real.exp (x - y) = (fac (-x) : ℝ)⁻¹ * fac (-y) := fac_ratio_real _ _
  have hs' := fac_ratio x y
  have b1 := fac_pos (-x)
  have b2 := fac_pos (-y)
  generalize fac (-x) = p at *
  generalize fac (-y) = q at *
  have b1' : (p : ℝ) ≠ 0 := (NNReal.coe_pos.2 b1).ne'
  obtain ⟨c1, c2, c3⟩ := H _ _ (r1.shared r2 b1 b2 hF) (r2.shared r1 b2 b1 hG)
  rw [P229.elapsedClock_of (mul_le_mul_right htu _) (r1.path.clock b1 u1),
    P229.elapsedClock_of (mul_le_mul_right hvz _) (r2.path.clock b2 u2)] at c2
  push_cast at c2
  refine ⟨fun side => ?_, ?_, fun hfr hF0 hG0 hlt δ hδ => ?_⟩
  · have := c1 side
    rw [r1.path.increment b1, r2.path.increment b2] at this
    rw [hs, mul_assoc, ← this, inv_mul_cancel_left₀ b1']
  · rw [P229.elapsedClock_of htu u1, P229.elapsedClock_of hvz u2, hs, mul_assoc,
      mul_sub (q : ℝ), ← c2, ← mul_sub, inv_mul_cancel_left₀ b1']
  · have hclock : p * (u - t) = q * (z - v) := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub htu, NNReal.coe_sub hvz]
      linarith
    have h := c3 (r1.frontier r2 hfr) (by rw [hF0]; rfl) (by rw [hG0]; rfl)
      (mul_lt_mul_of_pos_left hlt b1) (q * δ) (by
      rw [← mul_tsub, hclock]; exact mul_le_mul_right hδ _)
    have e5 : p * t + q * δ = p * (t + ⟨Real.exp (x - y), (Real.exp_pos _).le⟩ * δ) := by
      rw [hs', mul_add, mul_assoc, mul_inv_cancel_left₀ b1.ne']
    rw [e5, ← mul_add, r1.path.2, r2.path.2] at h
    have h' := congrArg (fun x : ℝ × ℝ => (p : ℝ)⁻¹ • x) h
    simp only [smul_smul] at h'
    rwa [inv_mul_cancel₀ b1', one_smul, ← hs] at h'

theorem weylSegments_of {d : DepthReader} {w : ComparisonSample} {U : Window} {a : ℕ → ℝ}
    (hg : ∀ s n j, Present d w.1 s n → SlotGood d w s n j)
    (H : S11.LocalLengthReadouts d (unshS a w) U) (s n j r m k : ℕ)
    (t u v z : ℝ≥0) (hM : MatchedInternalSegments w d s n j r m k t u v z U)
    (F G : Finset (ℝ≥0 × S07.Side))
    (hF : P229.SharedJumps (fullBranch d w s n ((w.2 s n).2 j)) (fullBranch d w r m ((w.2 r m).2 k))
      (w.1.quantum s n).embed (w.1.quantum r m).embed t u v z U F G)
    (hG : P229.SharedJumps (fullBranch d w r m ((w.2 r m).2 k)) (fullBranch d w s n ((w.2 s n).2 j))
      (w.1.quantum r m).embed (w.1.quantum s n).embed v z t u U G F) :
    let B := branchPath (fullBranch d w s n ((w.2 s n).2 j))
    let C := branchPath (fullBranch d w r m ((w.2 r m).2 k))
    (∀ side, localIncrement B side t u F =
      Real.exp (a s - a r) * localIncrement C side v z G) ∧
    elapsedClock B t u F = Real.exp (a s - a r) * elapsedClock C v z G ∧
    (SameFrontier (fullBranch d w s n ((w.2 s n).2 j)) (fullBranch d w r m ((w.2 r m).2 k))
        (w.1.quantum s n).embed (w.1.quantum r m).embed t v U → F = ∅ → G = ∅ → t < u →
      ∀ δ : ℝ≥0, δ ≤ z - v →
        B.2.val (t + ⟨Real.exp (a s - a r), (Real.exp_pos _).le⟩ * δ) =
          Real.exp (a s - a r) • C.2.val (v + δ)) := by
  obtain ⟨p1, p2, htu, hvz, hu, hz, e1, e2, e3⟩ := hM
  have g1 := hg s n j p1
  have g2 := hg r m k p2
  have r1 := g1.run a
  have r2 := g2.run a
  have hM' : MatchedInternalSegments (unshS a w) d s n j r m k (fac (-a s) * t) (fac (-a s) * u)
      (fac (-a r) * v) (fac (-a r) * z) U := by
    refine ⟨p1, p2, mul_le_mul_right htu _, mul_le_mul_right hvz _,
      (r1.path.lt_life (fac_pos _) u).2 hu, (r2.path.lt_life (fac_pos _) z).2 hz, ?_, ?_, ?_⟩
    · exact (r1.segment _ t u).trans (e1.trans (r2.segment _ v z).symm)
    · exact (r1.fullSegment _ t u).trans (e2.trans (r2.fullSegment _ v z).symm)
    · exact (congrArg (fun c : DirectedPortion => c.trace) (r1.fullSegment _ t u)).trans_subset e3
  exact scaled_conclusions r1 r2 (g1.uniform u hu) (g2.uniform z hz) htu hvz
    (H.2.2 s n j r m k _ _ _ _ hM') F G hF hG

theorem weylReadouts_of {d : DepthReader} {w : ComparisonSample} {U : Window} {a : ℕ → ℝ}
    (hg : ∀ s n j, Present d w.1 s n → SlotGood d w s n j)
    (H : S11.LocalLengthReadouts d (unshS a w) U) : S11.WeylReadouts d w U a :=
  ⟨weylBoundary_of H, fun s n j r m k t u v z hM => weylSegments_of hg H s n j r m k t u v z hM⟩

end CriticalFK.P230
