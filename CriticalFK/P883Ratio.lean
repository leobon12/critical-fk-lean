import CriticalFK.P883Count
import CriticalFK.P884Bias
import CriticalFK.P883Gauss
import CriticalFK.P1298Blocks

/-! P883: the atomic likelihood of one block is an explicit function of the parameter. The sampled
point lies in its own fibre, so both Gaussian normalizers are functions of the scaled integers. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P883
open I01 P597

theorem row_isSome {n : ℕ} (l : ReferenceLayout n)
    (a a' : ReferenceRaw l.sweeps.length l.chunks.length) (q : S12.LocalRowKind) :
    (localRetainedRow l a q).isSome = (localRetainedRow l a' q).isSome := by
  cases q <;> simp only [localRetainedRow, Option.isSome_map]

variable (c : FiniteChartCode) (b : Fin c.blocks)

/-- Differences of two points of one local fibre. -/
def fibreLattice : Submodule ℤ (Fin (c.dim b) → ℤ) where
  carrier := {v | v ∈ (compiledProgram c).compile.lattice b ∧ ∀ i,
    (localRetainedRow (compiledLayout c b) (referenceCemetery _ _)
      ((compiledProgram c).compile.rowKind b i)).isSome = true → v i = 0}
  add_mem' := fun h h' => ⟨Submodule.add_mem _ h.1 h'.1, fun i hi => by
    rw [Pi.add_apply, h.2 i hi, h'.2 i hi, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun n v h => ⟨Submodule.smul_mem _ n h.1, fun i hi => by
    rw [Pi.smul_apply, h.2 i hi, smul_zero]⟩

abbrev fibre (x : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length) :
    Set (Fin (c.dim b) → ℤ) :=
  localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) x

theorem fibre_iff (x : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)
    {o : Fin (c.dim b) → ℤ} (ho : o ∈ fibre c b x) (o' : Fin (c.dim b) → ℤ) :
    o' ∈ fibre c b x ↔ o' - o ∈ fibreLattice c b := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := Submodule.sub_mem _ h.1 ho.1
      rwa [sub_sub_sub_cancel_right] at this
    · rw [row_isSome _ _ x] at hi
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hi
      rw [Pi.sub_apply, h.2 i z hz, ho.2 i z hz, sub_self]
  · intro h
    refine ⟨?_, fun i z hz => ?_⟩
    · have := Submodule.add_mem _ h.1 ho.1
      rwa [sub_add_sub_cancel] at this
    · have h1 := h.2 i (by rw [row_isSome _ _ x, hz]; rfl)
      rw [Pi.sub_apply, ho.2 i z hz] at h1
      linarith

/-- The scaled integers, durations and outer sizes. -/
abbrev Coord := (Fin (c.dim b) → ℝ) × (Fin (compiledLayout c b).sweeps.length → ℝ) ×
  (Fin (compiledLayout c b).chunks.length → ℝ)

def coord (s : BlockParameter) : Coord c b :=
  (fun i => s.1 i, fun i => s.1 (c.dim b + i),
    fun i => s.1 (c.dim b + (compiledLayout c b).sweeps.length + i))

theorem coord_continuous : Continuous (coord c b) := by
  unfold coord
  fun_prop

theorem coord_block (a : BlockAtom c b) (P : ℝ) : coord c b (blockParameter a P) =
    (fun i => (a.1.2 i : ℝ) / P, fun i => (a.1.1.1.1 i : ℝ) / F05.peelingTime P,
      fun i => (a.1.1.2.1 i : ℝ) / P) := by
  have h1 (m n k : ℕ) : ¬ m + n + k < m := by omega
  have h2 (m n k : ℕ) : m + n + k - m = n + k := by omega
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> have := i.2 <;>
    simp [coord, blockParameter, List.getElem?_append, List.getElem?_ofFn, h1, h2]

/-- The explicit likelihood; `A`, `B` are ratios of count normalizers, `S`, `S'` the two normalizers
of the completion. -/
def dens {d s t : ℕ} (k : ℕ) (A B ρ τ : ℝ) (S S' : (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin s → ℝ) × (Fin t → ℝ)) : ℝ :=
  ((∏ i, A * countFactor τ (x.2.1 i)) * ∏ j, B * countFactor ρ (x.2.2 j)) *
    (S13.gaussian 0 1 (ρ⁻¹ • x.1) / S13.gaussian 0 1 x.1 * (S x.1 / (ρ ^ k * S' (ρ⁻¹ • x.1))))

/-- The likelihood at two finite sizes. -/
def finiteDens (P P' : ℝ) : Coord c b → ℝ :=
  dens (Module.finrank ℤ (fibreLattice c b)) (total (F05.peelingTime P) / total (F05.peelingTime P'))
    (total P / total P') (P' / P) (F05.peelingTime P' / F05.peelingTime P)
    (affineSum (fibreLattice c b) P) (affineSum (fibreLattice c b) P')

/-- The completion at two sizes, at a point of the fibre. -/
theorem completion_ratio {P P' : ℝ} (hP : 0 < P) (hP' : 0 < P')
    (F : Set (Fin (c.dim b) → ℤ)) {o : Fin (c.dim b) → ℤ} (ho : o ∈ F)
    (hF : ∀ o', o' ∈ F ↔ o' - o ∈ fibreLattice c b) :
    (S13.fiberLaw F P' 1 0 {o} / S13.fiberLaw F P 1 0 {o}).toReal =
      S13.gaussian 0 1 ((P' / P)⁻¹ • fun i => (o i : ℝ) / P) /
        S13.gaussian 0 1 (fun i => (o i : ℝ) / P) *
      (affineSum (fibreLattice c b) P (fun i => (o i : ℝ) / P) /
        ((P' / P) ^ Module.finrank ℤ (fibreLattice c b) *
          affineSum (fibreLattice c b) P' ((P' / P)⁻¹ • fun i => (o i : ℝ) / P))) := by
  have hs : ((P' / P)⁻¹ • fun i => (o i : ℝ) / P) = fun i => (o i : ℝ) / P' := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
  have h : ∀ {Q : ℝ}, 0 < Q → (S13.fiberLaw F Q 1 0 {o}).toReal =
      S13.gaussian 0 1 (fun i => (o i : ℝ) / Q) / (Q ^ Module.finrank ℤ (fibreLattice c b) *
        affineSum (fibreLattice c b) Q fun i => (o i : ℝ) / Q) := by
    intro Q hQ
    rw [S13.fiberLaw, normalized_atom _ _ (P309.fiberMass_total_pos F ⟨o, ho⟩ Q 1 0).ne'
      (P309.fiberMass_total_lt_top F Q 1 hQ one_pos 0).ne, ENNReal.toReal_div,
      coset_total _ hQ F o hF, S13.fiberMass, ite_eq_left ho, weight_eq,
      ENNReal.toReal_ofReal (P310.gaussian_pos _ _ _).le]
  rw [ENNReal.toReal_div, h hP, h hP', hs, div_pow]
  have := (P310.gaussian_pos 0 1 fun i => (o i : ℝ) / P).ne'
  have h1 := (pow_pos hP (Module.finrank ℤ (fibreLattice c b))).ne'
  have h2 := (pow_pos hP' (Module.finrank ℤ (fibreLattice c b))).ne'
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **The atomic likelihood of a separable chart is a function of the parameter.** -/
theorem likelihood_eq (hc : c.Separable) {P P' : ℝ} (hP : 1 < P) (hP' : 1 < P') (a : BlockAtom c b)
    (ha : referenceBlockLaw c b P {a} ≠ 0) :
    rawLikelihood c b P P' a = finiteDens c b P P' (coord c b (blockParameter a P)) := by
  have hP0 : 0 < P := by linarith
  have hP0' : 0 < P' := by linarith
  rw [coord_block]
  obtain ⟨⟨x, o⟩, D⟩ := a
  let R := localReferenceRecipe (compiledProgram c) b (compiledLayout c b)
  have e {Q : ℝ} (hQ : 1 < Q) : referenceBlockLaw c b Q {((x, o), D)} = S13.terminalLaw R o {D} *
      (S13.fiberLaw (fibre c b x) Q 1 0 {o} * (headBias (compiledLayout c b) x * P966.stageLaw _ _ Q {x})) := by
    rw [← P884.bias_atom _ hQ]
    exact P562.referenceExperiment_atom R Q x o D
  rw [e hP] at ha
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 ha
  obtain ⟨h3, h5⟩ := mul_ne_zero_iff.1 h2
  obtain ⟨h6, h4⟩ := mul_ne_zero_iff.1 h5
  have h7 : (headBias (compiledLayout c b) x).toReal ≠ 0 := (ENNReal.toReal_pos h6 (P884.bias_top _ _)).ne'
  have hpr : IsProbabilityMeasure (S13.terminalLaw R o) := S13.normalizeOr_probability _ _
  have h1' : (S13.terminalLaw R o {D}).toReal ≠ 0 :=
    (ENNReal.toReal_pos h1 (measure_ne_top _ _)).ne'
  have ho : o ∈ fibre c b x := by
    by_contra hn
    rw [S13.fiberLaw, normalized_atom _ _
      (P309.fiberMass_total_pos _ (P1298.local_fibre_nonempty c hc b x) P 1 0).ne'
      (P309.fiberMass_total_lt_top _ P 1 hP0 one_pos 0).ne, S13.fiberMass_outside _ _ _ _ _ hn,
      ENNReal.zero_div] at h3
    exact h3 rfl
  have hx : S13.rawReferenceMass stepDecorationMass P x ≠ 0 := by
    intro hn
    have hz : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P
        (sweeps := (compiledLayout c b).sweeps.length)
        (chunks := (compiledLayout c b).chunks.length)) univ ≠ 0 := by
      rw [P309.atomicLaw_univ, P966.stage_total]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos (P163.clock_pos hP))
        (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos hP0)
    rw [P966.stageLaw, normalized_atom _ _ hz
      (P562.rawReferenceMass_total_lt_top P1298.raw_law _ _ P hP).ne, hn, ENNReal.zero_div] at h4
    exact h4 rfl
  have key : rawLikelihood c b P P' ((x, o), D) =
      (P966.stageLaw _ _ P' {x} / P966.stageLaw _ _ P {x}).toReal *
      (S13.fiberLaw (fibre c b x) P' 1 0 {o} / S13.fiberLaw (fibre c b x) P 1 0 {o}).toReal := by
    rw [rawLikelihood, e hP', e hP]
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul]
    rw [mul_div_mul_left _ _ h1', mul_div_mul_comm, mul_div_mul_left _ _ h7, mul_comm]
  rw [key, stage_ratio hP hP' x hx, completion_ratio c b hP0 hP0' _ ho (fibre_iff c b x ho)]
  rfl

end CriticalFK.P883
