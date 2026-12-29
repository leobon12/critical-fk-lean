import CriticalFK.P1753Rank
import CriticalFK.P1300Atoms
import CriticalFK.P71Disks

/-! P1753: the mass of one block atom is `headBias` times the explicit weight times a function of the
finitely many scaled numbers of the block. No atom is excluded: the cemetery of the terminal stage has
the weight 1 of the point disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1753
open I01

theorem point_mass : S13.terminalAtomMass (some 0) ⟨0, S03.pointDisk⟩ = 1 := by
  simp [S13.terminalAtomMass, P71.partition_zero, S03.diskWeight, S03.diskLoops, S03.diskVolume,
    S03.pointDisk]

/-- The terminal stage at an atom of positive mass, cemetery included. -/
theorem terminal_atom {n : ℕ} (q : Fin n → Option ℕ) (d : Fin n → S13.TaggedDisk)
    (h : S13.normalizeOr (fun _ => ⟨0, S03.pointDisk⟩) (S13.atomicLaw fun ds : Fin n → S13.TaggedDisk =>
      ∏ i, S13.terminalAtomMass (q i) (ds i)) {d} ≠ 0) :
    S13.normalizeOr (fun _ => ⟨0, S03.pointDisk⟩) (S13.atomicLaw fun ds : Fin n → S13.TaggedDisk =>
      ∏ i, S13.terminalAtomMass (q i) (ds i)) {d} = ∏ i, S13.terminalAtomMass (some (d i).1) (d i) := by
  by_cases hq : ∀ i, ∃ p, q i = some p
  · choose p hp using hq
    obtain rfl : q = fun i => some (p i) := funext hp
    have h1 := P562.terminal_product_total p
    rw [P883.normalized_atom _ _ (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top),
      h1, div_one] at h ⊢
    refine Finset.prod_congr rfl fun i hi => ?_
    have h2 := Finset.prod_ne_zero_iff.1 h i hi
    have h3 : some (p i) = some (d i).1 := by
      by_contra hn
      exact h2 (ite_eq_right hn)
    exact congrArg (S13.terminalAtomMass · (d i)) h3
  · obtain ⟨i, hi⟩ := not_forall.1 hq
    have hi' : q i = none := Option.eq_none_iff_forall_ne_some.2 fun p hp => hi ⟨p, hp⟩
    have h0 : S13.atomicLaw (fun ds : Fin n → S13.TaggedDisk =>
        ∏ i, S13.terminalAtomMass (q i) (ds i)) univ = 0 := by
      rw [P309.atomicLaw_univ, ENNReal.tsum_eq_zero]
      exact fun ds => Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi', S13.terminalAtomMass_invalid])
    rw [S13.normalizeOr, ite_eq_left (Or.inl h0)] at h ⊢
    have hd : (fun _ => ⟨0, S03.pointDisk⟩ : Fin n → S13.TaggedDisk) = d := by
      by_contra hn
      exact h (by rw [Measure.dirac_apply' _ (measurableSet_singleton d)]; simp [hn])
    subst hd
    simp [point_mass]

/-- One count, in units of its scale. -/
def bump (u : ℝ) : ℝ := Real.exp (-(u - 1) ^ 2 / 2)

theorem bump_pos (u : ℝ) : 0 < bump u := Real.exp_pos _

theorem count_bump (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (S13.positiveCountMass s n).toReal = bump (n / s) := by
  rw [S13.positiveCountMass, ite_eq_right hn, ENNReal.toReal_ofReal (Real.exp_pos _).le, bump]

/-- True weights of steps and runs of a first stage. -/
def stageWords {s t : ℕ} (x : ReferenceRaw s t) : ℝ≥0∞ :=
  (∏ i, ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (x.1.2 i k).1) *
    stepDecorationMass (x.1.2 i k).1 (x.1.2 i k).2) * ∏ j, S13.chunkMass (x.2.1 j) (x.2.2 j)

theorem stage_real {s t : ℕ} {P : ℝ} (hP : 1 < P) (x : ReferenceRaw s t)
    (hx : P966.stageLaw s t P {x} ≠ 0) :
    (P966.stageLaw s t P {x}).toReal = (stageWords x).toReal *
      ((∏ i, bump (x.1.1 i / F05.peelingTime P) / P883.total (F05.peelingTime P)) *
        ∏ j, bump (x.2.1 j / P) / P883.total P) := by
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  have hu : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ =
      (∏ _i : Fin s, P966.countTotal (F05.peelingTime P)) * ∏ _j : Fin t, P966.countTotal P := by
    rw [P309.atomicLaw_univ, P966.stage_total]
  have h0 : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ ≠ 0 := by
    rw [hu]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos hT)
      (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos hP0)
  have h1 := (P562.rawReferenceMass_total_lt_top P1298.raw_law s t P hP).ne
  rw [P966.stageLaw, P883.normalized_atom _ _ h0 h1] at hx ⊢
  have hr : S13.rawReferenceMass stepDecorationMass P x ≠ 0 := fun h => hx (by rw [h, ENNReal.zero_div])
  have hne : (∀ i, x.1.1 i ≠ 0) ∧ ∀ j, x.2.1 j ≠ 0 := by
    simp only [S13.rawReferenceMass, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, P882.count_zero,
      not_or, Finset.mem_univ, true_and, not_exists] at hr
    exact ⟨fun i => (hr.1 i).1, fun j => (hr.2 j).1⟩
  have e : S13.rawReferenceMass stepDecorationMass P x = stageWords x *
      ((∏ i, S13.positiveCountMass (F05.peelingTime P) (x.1.1 i)) *
        ∏ j, S13.positiveCountMass P (x.2.1 j)) := by
    simp only [S13.rawReferenceMass, stageWords, Finset.prod_mul_distrib]
    ring
  rw [ENNReal.toReal_div, e, hu, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod,
    Finset.prod_congr rfl fun i _ => count_bump _ (hne.1 i),
    Finset.prod_congr rfl fun j _ => count_bump _ (hne.2 j), Finset.prod_div_distrib,
    Finset.prod_div_distrib, mul_div_assoc, mul_div_mul_comm]
  rfl

variable (c : FiniteChartCode) (b : Fin c.blocks)

/-- Density of a block atom relative to its weight, at size P. -/
def atomDens (P : ℝ) (x : P883.Coord c b) : ℝ :=
  ((∏ i, bump (x.2.1 i) / ((F05.peelingTime P)⁻¹ * P883.total (F05.peelingTime P))) *
    ∏ j, bump (x.2.2 j) / (P⁻¹ * P883.total P)) *
  (S13.gaussian 0 1 x.1 / P883.affineSum (P883.fibreLattice c b) P x.1)

theorem fibre_real {P : ℝ} (hP : 0 < P) (x : ReferenceRaw (compiledLayout c b).sweeps.length
    (compiledLayout c b).chunks.length) {o : Fin (c.dim b) → ℤ} (ho : o ∈ P883.fibre c b x) :
    (S13.fiberLaw (P883.fibre c b x) P 1 0 {o}).toReal = S13.gaussian 0 1 (fun i => (o i : ℝ) / P) /
      (P ^ Module.finrank ℤ (P883.fibreLattice c b) *
        P883.affineSum (P883.fibreLattice c b) P fun i => (o i : ℝ) / P) := by
  rw [S13.fiberLaw, P883.normalized_atom _ _ (P309.fiberMass_total_pos _ ⟨o, ho⟩ P 1 0).ne'
    (P309.fiberMass_total_lt_top _ P 1 hP one_pos 0).ne, ENNReal.toReal_div,
    P883.coset_total _ hP _ o (P883.fibre_iff c b x ho), S13.fiberMass, ite_eq_left ho, P883.weight_eq,
    ENNReal.toReal_ofReal (P310.gaussian_pos _ _ _).le]

theorem scale_eq (hc : c.Separable) {P : ℝ} (hP : 1 < P) :
    P1300.blockScale P1300.At.now c b P =
      (F05.peelingTime P)⁻¹ ^ (compiledLayout c b).sweeps.length *
        (P⁻¹ ^ (compiledLayout c b).chunks.length *
          (P ^ Module.finrank ℤ (P883.fibreLattice c b))⁻¹) := by
  have hP0 : P ≠ 0 := by linarith
  have h : (P1300.blockRank P1300.At.now c b : ℤ) = Module.finrank ℤ (P883.fibreLattice c b) +
      (2 * (compiledLayout c b).sweeps.length + (compiledLayout c b).chunks.length) := by
    exact_mod_cast fibre_rank c hc b
  rw [P1300.blockScale, h, P1300.blockSweeps, zpow_neg, zpow_natCast, inv_pow, inv_pow, ← mul_inv,
    ← pow_add, ← zpow_natCast P, ← zpow_neg]
  congr 2
  push_cast; ring

/-- **One block atom.** -/
theorem block_atom (hc : c.Separable) {P : ℝ} (hP : 1 < P) (a : BlockAtom c b)
    (ha : referenceBlockLaw c b P {a} ≠ 0) :
    (referenceBlockLaw c b P).real {a} = atomDens c b P (P883.coord c b (blockParameter a P)) *
      ((headBias (compiledLayout c b) a.1.1).toReal * P1300.blockWeight P1300.At.now c b P a) := by
  have hP0 : 0 < P := by linarith
  have hT := P163.clock_pos hP
  rw [P883.coord_block]
  obtain ⟨⟨x, o⟩, D⟩ := a
  let R := localReferenceRecipe (compiledProgram c) b (compiledLayout c b)
  have e : referenceBlockLaw c b P {((x, o), D)} = S13.terminalLaw R o {D} *
      (S13.fiberLaw (P883.fibre c b x) P 1 0 {o} *
        (headBias (compiledLayout c b) x * P966.stageLaw _ _ P {x})) := by
    rw [← P884.bias_atom _ hP]
    exact P562.referenceExperiment_atom R P x o D
  rw [e] at ha
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 ha
  obtain ⟨h3, h5⟩ := mul_ne_zero_iff.1 h2
  obtain ⟨-, h4⟩ := mul_ne_zero_iff.1 h5
  have ho : o ∈ P883.fibre c b x := by
    by_contra hn
    rw [S13.fiberLaw, P883.normalized_atom _ _
      (P309.fiberMass_total_pos _ (P1298.local_fibre_nonempty c hc b x) P 1 0).ne'
      (P309.fiberMass_total_lt_top _ P 1 hP0 one_pos 0).ne, S13.fiberMass_outside _ _ _ _ _ hn,
      ENNReal.zero_div] at h3
    exact h3 rfl
  have ht : S13.terminalLaw R o {D} = ∏ j, S13.terminalAtomMass (some (D j).1) (D j) :=
    terminal_atom _ D h1
  have hw : (P1300.blockWords (((x, o), D) : BlockAtom c b)).toReal = (stageWords x).toReal *
      (∏ j, S13.terminalAtomMass (some (D j).1) (D j)).toReal := ENNReal.toReal_mul
  rw [measureReal_def, e, ht, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    fibre_real c b hP0 x ho, stage_real hP x h4, P1300.blockWeight, hw, scale_eq c b hc hP]
  have t1 := (P883.total_pos hT).ne'
  have t2 := (P883.total_pos hP0).ne'
  have t3 := hT.ne'
  have t4 := hP0.ne'
  simp only [atomDens, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow, inv_pow]
  field_simp

end CriticalFK.P1753
