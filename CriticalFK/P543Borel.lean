import CriticalFK.P541Repair
import CriticalFK.P541Defs
import CriticalFK.P538ELMeasurable
import CriticalFK.P541Trans

/-! P543: with the repaired array every value is a Borel function of the germ sample (this is also `P541.Gap5`).
The pairs (f, g) of inverse maps form a closed set of a Polish space on which the first coordinate is injective, so
(Lusin--Souslin) the inverse is a Borel function on the Borel set of all homeomorphisms. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P543
open CriticalFK.S15 CriticalFK.I01

/-- Pairs of inverse maps of the sphere. -/
def inversePairs : Set (I01.SphereMap × I01.SphereMap) :=
  {p | p.1.comp p.2 = ContinuousMap.id _ ∧ p.2.comp p.1 = ContinuousMap.id _}

theorem isClosed_inversePairs : IsClosed inversePairs :=
  (isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)

theorem fst_embedding : MeasurableEmbedding (fun p : inversePairs => p.1.1) := by
  have : PolishSpace inversePairs := isClosed_inversePairs.polishSpace
  refine (continuous_fst.comp continuous_subtype_val).measurableEmbedding fun p q h => ?_
  have h' : p.1.1 = q.1.1 := h
  refine Subtype.ext (Prod.ext h' ?_)
  calc p.1.2 = (q.1.2.comp q.1.1).comp p.1.2 := by rw [q.2.2]; rfl
    _ = q.1.2.comp (p.1.1.comp p.1.2) := by rw [h']; rfl
    _ = q.1.2 := by rw [p.2.1]; rfl

/-- The value of a test as a function of the chart. -/
def chartEL (q k : ℕ) (f : I01.SphereMap) : ℝ≥0∞ :=
  extremalLength (X := ST1.Sphere) roundArea {γ | ∃ h : ST1.Sphere ≃ₜ ST1.Sphere, (∀ p, f p = h p) ∧
    (tests q k).Accepts (S12.curveRead ((⟨h.symm, h.symm.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ))}

theorem chartEL_homeo (q k : ℕ) {f : I01.SphereMap} (h : ST1.Sphere ≃ₜ ST1.Sphere) (hf : ∀ p, f p = h p) :
    chartEL q k f = P538.bufferedELReader q k ⟨h.symm, h.symm.continuous⟩ := by
  unfold chartEL P538.bufferedELReader
  congr 1
  ext γ
  constructor
  · rintro ⟨h', h1, h2⟩
    have : h' = h := Homeomorph.ext fun p => (h1 p).symm.trans (hf p)
    subst this; exact h2
  · exact fun h2 => ⟨h, hf, h2⟩

theorem chartEL_testFamily (q k : ℕ) {f : I01.SphereMap} (h : ST1.Sphere ≃ₜ ST1.Sphere) (hf : ∀ p, f p = h p) :
    chartEL q k f = extremalLength (X := ST1.Sphere) roundArea (P703.testFamily h q k) :=
  chartEL_homeo q k h hf

theorem measurable_chartEL (q k : ℕ) : Measurable (chartEL q k) := by
  have h1 : Measurable fun p : inversePairs => P538.bufferedELReader q k p.1.2 :=
    (P538.bufferedELReader_measurable q k).comp (measurable_snd.comp measurable_subtype_coe)
  have h2 := fst_embedding.measurable_extend h1
    (measurable_const (a := extremalLength (X := ST1.Sphere) roundArea (∅ : Set (Curve ST1.Sphere))))
  convert h2 using 1
  funext f
  by_cases hf : ∃ p : inversePairs, p.1.1 = f
  · obtain ⟨p, rfl⟩ := hf
    rw [fst_embedding.injective.extend_apply (fun p : inversePairs => P538.bufferedELReader q k p.1.2)]
    exact chartEL_homeo q k
      { toFun := p.1.1, invFun := p.1.2, left_inv := fun y => congrArg (fun g : I01.SphereMap => g y) p.2.2
        right_inv := fun y => congrArg (fun g : I01.SphereMap => g y) p.2.1 } fun _ => rfl
  · rw [Function.extend_apply' _ _ _ hf]
    unfold chartEL
    congr 1
    refine eq_empty_of_forall_notMem fun γ => ?_
    rintro ⟨h, h1, -⟩
    refine hf ⟨⟨(f, ⟨h.symm, h.symm.continuous⟩), ?_, ?_⟩, rfl⟩
    · ext y : 1; exact (h1 _).trans (h.apply_symm_apply y)
    · ext y : 1; exact (congrArg h.symm (h1 y)).trans (h.symm_apply_apply y)

/-- The unit only divides the value. -/
theorem value_eq {M : Type} (unit : ℕ → ℝ) (s : GermSample M) (j q k : ℕ) :
    (P541.germArray unit s).value j q k = extremalLength (X := ST1.Sphere) (ENNReal.ofReal (unit j) • roundArea)
      {γ | ∃ h : ST1.Sphere ≃ₜ ST1.Sphere, (∀ p, s.2.1 j p = h p) ∧
        (tests q k).Accepts (S12.curveRead ((⟨h.symm, h.symm.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ))} := rfl

theorem extremalLength_smul {b : ℝ≥0∞} (h0 : b ≠ 0) (ht : b ≠ ∞) (A : Measure ST1.Sphere) (Γ : Set (Curve ST1.Sphere)) :
    extremalLength (b • A) Γ = extremalLength A Γ / b := by
  have he : ∀ ρ : ST1.Sphere → ℝ≥0∞, energy (b • A) ρ = b * energy A ρ := fun ρ => lintegral_smul_measure _ _
  unfold extremalLength
  simp only [div_eq_mul_inv, ENNReal.iSup_mul]
  refine iSup_congr fun ρ => ?_
  have ha : AdmissibleDensity (b • A) ρ ↔ AdmissibleDensity A ρ := by
    unfold AdmissibleDensity
    rw [he]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [ENNReal.mul_pos_iff]; exact ⟨fun h => h.2, fun h => ⟨pos_iff_ne_zero.2 h0, h⟩⟩
    · rw [ENNReal.mul_lt_top_iff]
      constructor
      · rintro (h | h | h)
        · exact h.2
        · exact absurd h h0
        · rw [h]; exact ENNReal.zero_lt_top
      · exact fun h => Or.inl ⟨ht.lt_top, h⟩
  refine iSup_congr_Prop ha fun h => ?_
  rw [he, ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  ring

theorem value_div {M : Type} {unit : ℕ → ℝ} (hu : ∀ j, 0 < unit j) (s : GermSample M) (j q k : ℕ) :
    (P541.germArray unit s).value j q k = chartEL q k (s.2.1 j) / ENNReal.ofReal (unit j) := by
  rw [value_eq, extremalLength_smul (ENNReal.ofReal_pos.2 (hu j)).ne' ENNReal.ofReal_ne_top]; rfl

theorem measurable_value {M : Type} [MeasurableSpace M] {unit : ℕ → ℝ} (hu : ∀ j, 0 < unit j) (j q k : ℕ) :
    Measurable fun s : GermSample M => (P541.germArray unit s).value j q k := by
  simp only [value_div hu]
  exact ((measurable_chartEL q k).comp ((measurable_pi_apply j).comp measurable_snd.fst)).div_const _

theorem Gap5_of_P541 : ∀ (M : Type) [MeasurableSpace M] (j q k : ℕ),
    Measurable fun s : GermSample M => (P541.germArray (fun _ => 1) s).value j q k :=
  fun _ _ => measurable_value fun _ => one_pos

end CriticalFK.P543

#print axioms CriticalFK.P543.measurable_value
