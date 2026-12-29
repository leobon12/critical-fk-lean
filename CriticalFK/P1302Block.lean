import CriticalFK.P1302Main
import CriticalFK.P1302BlockRows
import CriticalFK.P1302BlockMass

/-! P1302: the reference mass of a block atom in the tube from below. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

theorem linear_bound {d : ℕ} (φ : F07.IntVec d →ₗ[ℤ] ℤ) (y : F07.IntVec d) {B : ℝ}
    (hy : ∀ a, |(y a : ℝ)| ≤ B) :
    |(φ y : ℝ)| ≤ (∑ a, |((φ (Pi.single a 1) : ℤ) : ℝ)|) * B := by
  have h : y = ∑ a, y a • (Pi.single a 1 : F07.IntVec d) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : (φ y : ℝ) = ∑ a, (y a : ℝ) * (φ (Pi.single a 1) : ℝ) := by
    conv_lhs => rw [h, map_sum]
    simp only [map_smul, smul_eq_mul]
    push_cast; rfl
  rw [h2, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, mul_comm]
  gcongr
  exact hy a

/-- Size of the coefficients of all rows of one block. -/
def rowNorm (c : FiniteChartCode) (b : Fin c.blocks) : ℝ :=
  ∑ i, ((∑ a, |(((compiledProgram c).compile.M (Pi.single a 1) b i : ℤ) : ℝ)|) +
    (∑ a, |(((compiledProgram c).compile.C (Pi.single a 1) b i : ℤ) : ℝ)|) +
    |(((compiledProgram c).compile.c b i : ℤ) : ℝ)|)

theorem rowNorm_nonneg (c : FiniteChartCode) (b : Fin c.blocks) : 0 ≤ rowNorm c b := by
  unfold rowNorm; positivity

theorem row_bound {c : FiniteChartCode} {K P : ℝ} (hK : 1 ≤ K) (hP : 1 < P) {x : PalmSample}
    {m : MosaicMarks} (hb : InBounds c K P x m) (b : Fin c.blocks) (i : Fin (c.dim b)) :
    |(((actualBlockAtom c b x P m).1.2 i : ℤ) : ℝ)| ≤ (rowNorm c b * K) * P := by
  obtain ⟨-, hY, -, -, he, -⟩ := hb
  have hP0 : 0 < P := by linarith
  have hs : Real.sqrt P ≤ P := Real.sqrt_le_iff.mpr ⟨hP0.le, by nlinarith⟩
  have he' : ∀ j, |((chartCoordinates c.key x P m).e j : ℝ)| ≤ K * P := fun j =>
    (he j).trans (by gcongr)
  let φ : F07.IntVec c.key.schema.first.length →ₗ[ℤ] ℤ :=
    (LinearMap.proj i).comp ((LinearMap.proj b).comp (compiledProgram c).compile.M)
  let ψ : F07.IntVec c.key.schema.chunks →ₗ[ℤ] ℤ :=
    (LinearMap.proj i).comp ((LinearMap.proj b).comp (compiledProgram c).compile.C)
  have h1 := linear_bound φ (chartCoordinates c.key x P m).Y hY
  have h2 := linear_bound ψ (chartCoordinates c.key x P m).e he'
  have h3 : |(((compiledProgram c).compile.c b i : ℤ) : ℝ)| ≤
      |(((compiledProgram c).compile.c b i : ℤ) : ℝ)| * (K * P) :=
    le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
  have ho : (actualBlockAtom c b x P m).1.2 i = φ (chartCoordinates c.key x P m).Y +
      ψ (chartCoordinates c.key x P m).e + (compiledProgram c).compile.c b i := by
    rw [actualBlockAtom_completion, P1117.eval_eq]; rfl
  rw [ho]
  push_cast
  have hterm : ∀ i, 0 ≤ (∑ a, |(((compiledProgram c).compile.M (Pi.single a 1) b i : ℤ) : ℝ)|) +
    (∑ a, |(((compiledProgram c).compile.C (Pi.single a 1) b i : ℤ) : ℝ)|) +
    |(((compiledProgram c).compile.c b i : ℤ) : ℝ)| := fun i => by positivity
  have hsum := Finset.single_le_sum (f := fun i =>
    (∑ a, |(((compiledProgram c).compile.M (Pi.single a 1) b i : ℤ) : ℝ)|) +
    (∑ a, |(((compiledProgram c).compile.C (Pi.single a 1) b i : ℤ) : ℝ)|) +
    |(((compiledProgram c).compile.c b i : ℤ) : ℝ)|) (fun i _ => hterm i) (Finset.mem_univ i)
  calc _ ≤ |(φ (chartCoordinates c.key x P m).Y : ℝ)| + |(ψ (chartCoordinates c.key x P m).e : ℝ)| +
        |(((compiledProgram c).compile.c b i : ℤ) : ℝ)| := abs_add_three _ _ _
    _ ≤ ((∑ a, |(((compiledProgram c).compile.M (Pi.single a 1) b i : ℤ) : ℝ)|) +
          (∑ a, |(((compiledProgram c).compile.C (Pi.single a 1) b i : ℤ) : ℝ)|) +
          |(((compiledProgram c).compile.c b i : ℤ) : ℝ)|) * (K * P) := by
        rw [add_mul, add_mul]; exact add_le_add (add_le_add h1 h2) h3
    _ ≤ rowNorm c b * (K * P) := by gcongr; exact hsum
    _ = _ := by ring

/-- All lengths of the raw stage of a realized atom in the tube. -/
theorem raw_lengths {c : FiniteChartCode} (hc : c.Separable) {K P : ℝ} (hP : 1 < P)
    {x : PalmSample} {m : MosaicMarks} (hx : c.Realized x P m) (hb : InBounds c K P x m)
    (b : Fin c.blocks) {K' : ℝ} (hK' : K ≤ K')
    (ho : ∀ i, |(((actualBlockAtom c b x P m).1.2 i : ℤ) : ℝ)| ≤ K' * P) :
    (∀ i, (actualBlockAtom c b x P m).1.1.1.1 i ≠ 0 ∧
      ((actualBlockAtom c b x P m).1.1.1.1 i : ℝ) ≤ K' * F05.peelingTime P) ∧
    ∀ j, (actualBlockAtom c b x P m).1.1.2.1 j ≠ 0 ∧
      ((actualBlockAtom c b x P m).1.1.2.1 j : ℝ) ≤ K' * P := by
  have hpos := (P1116.Gap3_of c x P m hc hx hP).1 b
  unfold S13.rawReferenceMass at hpos
  have h1 : ∀ i, (actualBlockAtom c b x P m).1.1.1.1 i ≠ 0 := by
    intro i h0
    refine hpos.ne' (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _)
    exact mul_eq_zero_of_left ((congrArg _ h0).trans (S13.positiveCountMass_zero _)) _
  have h2 : ∀ j, (actualBlockAtom c b x P m).1.1.2.1 j ≠ 0 := by
    intro j h0
    refine hpos.ne' (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_))
    exact mul_eq_zero_of_left ((congrArg _ h0).trans (S13.positiveCountMass_zero _)) _
  refine ⟨fun i => ⟨h1 i, ?_⟩, fun j => ⟨h2 j, ?_⟩⟩
  · have hi : (compiledLayout c b).sweeps[i] < c.key.schema.sweeps :=
      P1116.layout_sweep_lt hx b (List.getElem_mem i.isLt)
    have hl := P562.actualSweep_length c x P m hx ⟨_, hi⟩
    have := (hb.2.2.1 ⟨_, hi⟩).2
    rw [← hl] at this
    refine this.trans ?_
    have := peelingTime_pos hP
    gcongr
  · obtain ⟨J, hJ⟩ := positions hx b
    have hf := (P1117.local_fiber hc hx b).2 (J (.inr j))
    obtain ⟨z, hz⟩ := item_value c b (actualBlockAtom c b x P m).1.1 (.inr j)
    have hk : (compiledProgram c).compile.rowKind b (J (.inr j)) = (itemRow c b (.inr j)).kind :=
      congrArg SlotRowQuery.kind (hJ (.inr j))
    have h3 := hf z (hk ▸ hz)
    obtain ⟨j', hj', hzj⟩ := Option.map_eq_some_iff.mp hz
    have hj2 : (compiledLayout c b).chunks[j'].val = (compiledLayout c b).chunks[j].val := by
      simpa using List.find?_some hj'
    have hj3 : j' = j := Fin.ext
      (((List.nodup_finRange _).filter _ : (compiledLayout c b).chunks.Nodup).getElem_inj_iff.mp
        (Fin.ext hj2))
    subst hj3
    have := ho (J (.inr j'))
    rw [h3, ← hzj] at this
    simpa using this

/-- One block: the constant is explicit. -/
theorem block_floor (hE : S08.E5_1) {c : FiniteChartCode} (hc : c.Separable) {K P : ℝ}
    (hK : 1 ≤ K) (hP : 1 < P) {x : PalmSample} {m : MosaicMarks} (hx : c.Realized x P m)
    (hb : InBounds c K P x m) (b : Fin c.blocks) :
    ENNReal.ofReal (blockScale c b P) * blockWords (actualBlockAtom c b x P m) ≤
      ENNReal.ofReal (20 ^ (blockSweeps c b + (compiledLayout c b).chunks.length) *
        8 ^ (blockRank c b) / floorFactor ((rowNorm c b + 1) * K) ^
          (blockSweeps c b + (compiledLayout c b).chunks.length + c.dim b)) *
        referenceBlockLaw c b P {actualBlockAtom c b x P m} := by
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  have hn := rowNorm_nonneg c b
  set K' := (rowNorm c b + 1) * K with hK'
  have hKK : K ≤ K' := by nlinarith
  have hK1 : 1 ≤ K' := hK.trans hKK
  set a := actualBlockAtom c b x P m with ha
  set s := blockSweeps c b with hs
  set t := (compiledLayout c b).chunks.length with ht
  set r := blockRank c b with hr
  set δ := floorFactor K' with hδ
  have hδ0 : 0 < δ := floorFactor_pos K'
  have ho : ∀ i, |((a.1.2 i : ℤ) : ℝ)| ≤ K' * P := fun i =>
    (row_bound hK hP hb b i).trans (by gcongr; nlinarith)
  obtain ⟨l1, l2⟩ := raw_lengths hc hP hx hb b hKK ho
  obtain ⟨hrank, htot⟩ := completion_total hc hx hP.le b a.1.1
  have q0 := weight_le_normalized (P1402.blockMass (compiledLayout c b) P) a.1.1
      (referenceCemetery _ _) ((P1402.block_total _ P).le.trans (raw_total hE _ _ hP)) (by finiteness)
  have q1' : S13.rawReferenceMass stepDecorationMass P a.1.1 ≤
      ENNReal.ofReal (10 * F05.peelingTime P) ^ s * ENNReal.ofReal (20 * P) ^ t *
      S13.firstLaw (chartReferenceRecipe c b) P {a.1.1} := by
    have h2 : (2 : ℝ≥0∞) ^ t * 2⁻¹ ^ t = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
    have h3 : ENNReal.ofReal (20 * P) = 2 * ENNReal.ofReal (10 * P) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    calc _ = (2 : ℝ≥0∞) ^ t * (S13.rawReferenceMass stepDecorationMass P a.1.1 * 2⁻¹ ^ t) := by
          rw [mul_left_comm, h2, mul_one]
      _ ≤ 2 ^ t * P1402.blockMass (compiledLayout c b) P a.1.1 :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (P1402.headBias_ge _ _))
      _ ≤ 2 ^ t * (ENNReal.ofReal (10 * F05.peelingTime P) ^ s * ENNReal.ofReal (10 * P) ^ t *
            S13.firstLaw (chartReferenceRecipe c b) P {a.1.1}) := mul_le_mul' le_rfl q0
      _ = _ := by rw [h3, mul_pow]; ring
  have q1 := (raw_floor hP hK1 a.1.1 l1 l2).trans q1'
  have q2 : ENNReal.ofReal δ ^ c.dim b ≤ _ := (gauss_floor hP0 a.1.2 ho).trans
    ((le_of_eq (ite_eq_left (P1117.local_fiber hc hx b)).symm).trans
      (weight_le_normalized (S13.fiberMass (localReferenceFiber (compiledProgram c).compile b
        (compiledLayout c b) a.1.1) P 1 0) a.1.2 0 htot (by finiteness)))
  have hterm : ∀ i, terminalDegree (compiledProgram c).compile b a.1.2
      (compiledLayout c b).terminals[i] = some (a.2 i).1 := P1117.terminal_degree hc hx b
  have q3 := weight_le_normalized (fun ds : Fin (compiledLayout c b).terminals.length → S13.TaggedDisk =>
      ∏ i, S13.terminalAtomMass (terminalDegree (compiledProgram c).compile b a.1.2
        (compiledLayout c b).terminals[i]) (ds i)) a.2 (fun _ => ⟨0, S03.pointDisk⟩)
      (T := 1) (by simp_rw [hterm]; exact (P562.terminal_product_total _).le) ENNReal.one_ne_top
  have href : referenceBlockLaw c b P {a} = _ :=
    P562.referenceExperiment_atom (chartReferenceRecipe c b) P a.1.1 a.1.2 a.2
  have q3' : ∏ i, S13.terminalAtomMass (some (a.2 i).1) (a.2 i) ≤ _ :=
    (le_of_eq (Finset.prod_congr rfl fun i _ => by rw [hterm i])).trans q3
  set A₁ := S13.firstLaw (chartReferenceRecipe c b) P {a.1.1}
  set A₂ := S13.completionLaw (chartReferenceRecipe c b) P a.1.1 {a.1.2}
  set A₃ := S13.terminalLaw (chartReferenceRecipe c b) a.1.2 {a.2}
  have hreal : blockScale c b P * ((10 * F05.peelingTime P) ^ s * (20 * P) ^ t *
      (8 * P) ^ (r - (2 * s + t))) ≤ 20 ^ (s + t) * 8 ^ r := by
    obtain ⟨k, hk⟩ : ∃ k, r = 2 * s + t + k := ⟨r - (2*s+t), by omega⟩
    have hk' : r - (2 * s + t) = k := by omega
    rw [hk', blockScale, ← hs, ← hr, hk]
    have e1 : F05.peelingTime P ^ (-(s : ℤ)) * F05.peelingTime P ^ s = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hT.ne')]
    have e2 : P ^ (2 * (s : ℤ) - ((2 * s + t + k : ℕ) : ℤ)) * (P ^ t * P ^ k) = 1 := by
      rw [← pow_add, ← zpow_natCast, ← zpow_add₀ hP0.ne']
      convert zpow_zero P using 2
      push_cast; ring
    have e3 : (8 : ℝ) ^ k ≤ 8 ^ (2 * s + t + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ = (F05.peelingTime P ^ (-(s : ℤ)) * F05.peelingTime P ^ s) *
          (P ^ (2 * (s : ℤ) - ((2 * s + t + k : ℕ) : ℤ)) * (P ^ t * P ^ k)) *
            (10 ^ s * 20 ^ t * 8 ^ k) := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ ≤ _ := by
        rw [e1, e2, one_mul, one_mul, pow_add]
        gcongr
        norm_num
  have hbs := blockScale_pos c b hP
  have hN : 0 < δ ^ (s + t + c.dim b) := by positivity
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hN).ne' ENNReal.ofReal_ne_top).mp ?_
  calc _ = ENNReal.ofReal (blockScale c b P) * ((ENNReal.ofReal δ ^ (s + t) *
        ((∏ i, ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.1.1.1.2 i k).1) *
          stepDecorationMass (a.1.1.1.2 i k).1 (a.1.1.1.2 i k).2) *
          ∏ j, S13.chunkMass (a.1.1.2.1 j) (a.1.1.2.2 j))) * ENNReal.ofReal δ ^ c.dim b *
          ∏ i, S13.terminalAtomMass (some (a.2 i).1) (a.2 i)) := by
        rw [ENNReal.ofReal_pow hδ0.le, blockWords, pow_add (ENNReal.ofReal δ) (s + t)]
        ring
    _ ≤ ENNReal.ofReal (blockScale c b P) * ((ENNReal.ofReal (10 * F05.peelingTime P) ^ s *
          ENNReal.ofReal (20 * P) ^ t * A₁) *
          (ENNReal.ofReal (8 * P) ^ (r - (2 * s + t)) * A₂) * (1 * A₃)) :=
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' q1 q2) q3')
    _ = ENNReal.ofReal (blockScale c b P * ((10 * F05.peelingTime P) ^ s * (20 * P) ^ t *
          (8 * P) ^ (r - (2 * s + t)))) * (A₃ * (A₂ * A₁)) := by
        rw [ENNReal.ofReal_mul hbs.le,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (10 * F05.peelingTime P) ^ s * (20 * P) ^ t),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (10 * F05.peelingTime P) ^ s),
          ENNReal.ofReal_pow (by positivity : 0 ≤ 10 * F05.peelingTime P),
          ENNReal.ofReal_pow (by positivity : 0 ≤ 20 * P),
          ENNReal.ofReal_pow (by positivity : 0 ≤ 8 * P)]
        ring
    _ ≤ ENNReal.ofReal (20 ^ (s + t) * 8 ^ r) * referenceBlockLaw c b P {a} := by
        rw [href]; gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hN.le, mul_div_cancel₀ _ hN.ne']

/-- REFERENCE FROM BELOW: in the tube the reference mass of a block atom is at least a constant
times its word weights times `blockScale`. -/
theorem reference_floor (hE : S08.E5_1) (c : FiniteChartCode) (hc : c.Separable) (K : ℝ)
    (hK : 1 ≤ K) : ∃ C P₀ : ℝ, ∀ P ≥ P₀,
    ∀ (x : PalmSample) (m : MosaicMarks), c.Realized x P m → InBounds c K P x m →
      ∀ b, ENNReal.ofReal (blockScale c b P) * blockWords (actualBlockAtom c b x P m) ≤
        ENNReal.ofReal C * referenceBlockLaw c b P {actualBlockAtom c b x P m} := by
  refine ⟨∑ b, 20 ^ (blockSweeps c b + (compiledLayout c b).chunks.length) *
        8 ^ (blockRank c b) / floorFactor ((rowNorm c b + 1) * K) ^
          (blockSweeps c b + (compiledLayout c b).chunks.length + c.dim b), 2,
    fun P hP x m hx hb b => (block_floor hE hc hK (by linarith) hx hb b).trans ?_⟩
  gcongr
  have hpos : ∀ b, 0 < floorFactor ((rowNorm c b + 1) * K) := fun b => floorFactor_pos _
  exact Finset.single_le_sum (f := fun b => (20 : ℝ) ^ (blockSweeps c b +
      (compiledLayout c b).chunks.length) * 8 ^ (blockRank c b) /
        floorFactor ((rowNorm c b + 1) * K) ^
          (blockSweeps c b + (compiledLayout c b).chunks.length + c.dim b))
    (fun b _ => by have := hpos b; positivity) (Finset.mem_univ b)

#print axioms reference_floor
end CriticalFK.P1302
