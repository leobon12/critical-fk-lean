import CriticalFK.P511Normalization

/-! P511: independent finite-word, compactness, and dilation interfaces.
The assembly below proves the exact three owner statements from these pieces. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P511

/-- Bound the finite-prefix/address lift by its raw product reference.
Use P395.lift_eq_withDensity in P395Lift, the failure lower bound,
the deterministic candidate-cardinality bound, and the last RawAdmissible clause. -/
def Gap1 : Prop :=
  ∀ (c : S20.ScaleParameters) (E : Experiment),
    S20.RawAdmissible c E → PrefixDomination c E

/-- Uniform raw tightness on each stopped annulus, with a deterministic base.
Use P162.L5_10e_of (P162), P163.raw_stopped_weak (P163RawStopping),
and P398.units/shifts (P398Scales); obtain E3_3 from P73.E3_3_of.
translate/reverse iid increments, then use a sequential contradiction over levels.
Keep the endpoint U fixed, where the Cauchy limit has no fixed jump. -/
def Gap2 : Prop :=
  ∀ (c : S20.ScaleParameters) (E : Experiment),
    S20.RawAdmissible c E → RawAnnulusTight c E

/-- Exponential concentration of the fraction of noncompact annular windows.
Choose a fixed stride making the stopped annuli disjoint within each residue;
use independence under S08.rawWordLaw, a Bernoulli Chernoff bound, and
P511.logLevels_card_lower. Choose the raw bad-window mass arbitrarily small. -/
def Gap3 : Prop :=
  ∀ (c : S20.ScaleParameters) (E : Experiment),
    S20.RawAdmissible c E → RawAnnulusTight c E → AnnulusConcentration c E

/-- Transfer concentration to tightness of each full local-J1 path coordinate.
Multiply the rare-event bound by the prefix likelihood bound with L>C,
then bound the expected bad fraction by epsilon plus this vanishing remainder.
Identify actual and prefix increments inside the finite word; exhaust stopped
horizons using GMCTilings.Skorokhod local-J1 compactness. Finite initial laws
have countable support. -/
def Gap4 : Prop :=
  ∀ (c : S20.ScaleParameters) (E : Experiment),
    S20.RawAdmissible c E → PrefixDomination c E → AnnulusConcentration c E →
      WindowTight (jointLaw c E)

/-- Joint extraction from coordinate tightness, allowing initial nonprobabilities.
Use compact EReal and ENNReal, countable-product compact sets with summable
error budgets, and Mathlib's isCompact_closure_of_isTightMeasureSet.
P511Topology supplies second countability and Hausdorffness; no complete
metric on the path space is needed for this direction of Prokhorov. -/
def Gap5 : Prop :=
  ∀ (d : ℕ) (ν : ℕ → Measure (I01.MainTangentArray d)),
    (∀ n, IsFiniteMeasure (ν n)) →
    (∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) → WindowTight ν →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (μ : Measure (I01.MainTangentArray d)),
        StrictMono ψ ∧ IsProbabilityMeasure μ ∧
          S03.WeakLimit (fun n => ν (φ (ψ n))) μ

/-- Shift invariance from the two endpoint terms of a uniform integer interval.
For a bounded continuous test, telescope the finite logLevels sum and bound
the error by 2*norm(test)/card; use P511.logLevels_card_inv_tendsto.
The lifted mass is at most one; pass through WeakLimit and use
P511.weak_unique (P511Topology). -/
def Gap6 : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (I01.MainTangentArray c.moment)),
    S20.AdmissibleSequence c s → I01.PersistentFailure c buffers s interval →
    I01.IsMainTangentExtraction c buffers s interval φ μ →
      μ.map (fun w h => w (h + 1)) = μ

/-- Oscillation dilation in the compact extended-nonnegative coordinates.
Couple a joint weakly convergent subsequence using LQGMetric.exists_skData.
P398Scales gives the perimeter ratio; adjacent rounded radii differ by at
most a bounded number of steps. Control their increments through the J1
windows at their zero anchor, then take the ENNReal limit. -/
def Gap7 : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (I01.MainTangentArray c.moment)),
    S20.AdmissibleSequence c s → I01.PersistentFailure c buffers s interval →
    I01.IsMainTangentExtraction c buffers s interval φ μ →
      ∀ᵐ w ∂μ, ∀ a h j,
        (w (h + 1) a).oscillation j =
          (c.shellRatio : ℝ≥0∞) *
            (w h a).oscillation (c.shellRatio * (j + 1) - 1)

/-- Dilation of the right/left readouts reconstructed from offsets and windows.
Use LQGMetric.exists_skData, P398Scales, and simultaneous J1 convergence
of the overlapping windows. Compare the whole translated/rescaled paths,
not discontinuous point evaluations in isolation; match finite offsets or
their extended signs, then take both right and left values at rational t. -/
def Gap8 : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (I01.MainTangentArray c.moment)),
    S20.AdmissibleSequence c s → I01.PersistentFailure c buffers s interval →
    I01.IsMainTangentExtraction c buffers s interval φ μ →
      ∀ᵐ w ∂μ, ∀ a h (t : ℚ) (b : S21.Bit) (left : Bool), 0 < t →
        S20.tangentAt (w (h + 1) a) b left t =
          (c.shellRatio : EReal) *
            S20.tangentAt (w h a) b left ((t : ℝ) / c.shellRatio)

theorem MainTangentExtractionExists_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (hRaw : I01.MainRawAdmissible) :
    I01.MainTangentExtractionExists := by
  intro c buffers s interval hs hp φ hφ
  obtain ⟨n₀, hn₀⟩ := hRaw c buffers (s ∘ φ) (interval ∘ φ)
    (admissible_comp hs hφ) (failure_comp hp φ)
  let E := I01.mainExperiment c buffers (fun n => (s ∘ φ) (n + n₀))
    (fun n => (interval ∘ φ) (n + n₀))
  have hE : S20.RawAdmissible c E := hn₀
  have ht := h4 c E hE (h1 c E hE) (h3 c E hE (h2 c E hE))
  obtain ⟨θ, μ, hθ, hμ, hw⟩ := h5 c.moment (jointLaw c E)
    (jointLaw_finite hE) (jointLaw_eventually_probability hE) ht id strictMono_id
  let ψ : ℕ → ℕ := fun n => θ n + n₀
  have hψ : StrictMono ψ := fun _ _ hab => Nat.add_lt_add_right (hθ hab) n₀
  refine ⟨ψ, μ, hψ, hφ.comp hψ, hμ, ?_⟩
  exact hw

theorem L10_12_extraction_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (hRaw : I01.MainRawAdmissible) :
    I01.L10_12_extraction_actual := by
  intro c buffers s interval hs hp φ hφ
  obtain ⟨ψ, μ, hψ, hx⟩ :=
    MainTangentExtractionExists_plan h1 h2 h3 h4 h5 hRaw
      c buffers s interval hs hp φ hφ
  haveI := hx.2.1
  have he : Continuous (fun w : I01.MainTangentArray c.moment => w 0) :=
    continuous_apply 0
  refine ⟨ψ, μ.map (fun w => w 0), hψ,
    inferInstance, hx.1, ?_⟩
  have hw := weak_map hx.2.2 he
  have heq : ∀ n, (I01.mainShiftLaw c buffers s interval n).map (fun w => w 0) =
      (S20.typicalLaw c (I01.mainExperiment c buffers s interval) n).map
        (S20.tangentReading c (I01.mainExperiment c buffers s interval) n) := by
    intro n
    rw [I01.mainShiftLaw, Measure.map_map he.measurable (measurable_of_countable _)]
    congr 1
    funext z
    simp [Function.comp_def, S20.shiftedTangentReading]
  simpa only [heq] using hw

theorem L10_12_stationarity_actual_plan (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) :
    I01.L10_12_stationarity_actual := by
  intro c buffers s interval φ μ hs hp hx
  refine ⟨h6 c buffers s interval φ μ hs hp hx,
    mainTangent_marginals c buffers s interval φ μ hx 0, ?_⟩
  filter_upwards [h7 c buffers s interval φ μ hs hp hx,
    h8 c buffers s interval φ μ hs hp hx] with w ho hp
  exact fun a => ⟨ho a, hp a⟩

end CriticalFK.P511
