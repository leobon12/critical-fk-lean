import CriticalFK.P586Average
import CriticalFK.P586Support

/-! The two independent selections at one size. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace CriticalFK.P586
open I01

theorem retained_at (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (interval K h : ℕ) (η tolerance base slope C c₀ α : ℝ)
    (μ : Measure (HelperSample × (Fin c.moment → ℤ))) [IsProbabilityMeasure μ]
    (hK : 0 < K)
    (hsupport : ∀ᵐ x ∂μ, ∀ a, x.2 a ∈ mainCandidates c s interval)
    (hphase : (μ.prod (S20.uniformOn (Finset.range K)))
      {z | η * (s.N : ℝ) / ((S20.shellScales c s).g * K) <
        (S21.failedProbes (actualWitness c s z.1) (S20.shellScales c s)
          c.aPlus c.bMinus K h z.2 C c₀ α : ℝ)} ≤ 1/4)
    (hgrid : ∀ (n : ℕ) (F : S21.Leaves n) (replace : Fin n → Bool)
      (X : ℤ → Fin 2 → ℤ),
      (∀ e, 0 ≤ F.time e ∧ (F.time e : ℝ) ≤ s.T ∧ F.depth e ≤ (S20.shellScales c s).J) →
      S21.gridTranslation s.T {U | let G := S21.representativeLeaves F replace X (S20.shellScales c s) U
        base * n + slope / c.shellRatio * G.V (S20.shellScales c s) U <
          S21.gridExcess G (S20.shellScales c s) U} ≤ 1/4) :
    ∃ φ < K, ∃ U ∈ Ico 0 s.T,
      (1/2 : ℝ≥0∞) ≤ μ (retainedEvent c s
        (addressFrame c s interval K h φ U tolerance base slope η) C c₀ α) := by
  have := P395.uniformOn_prob (s := Finset.range K) ⟨0,Finset.mem_range.mpr hK⟩
  let failure := fun x φ => η * (s.N : ℝ) / ((S20.shellScales c s).g * K) <
    (S21.failedProbes (actualWitness c s x) (S20.shellScales c s)
      c.aPlus c.bMinus K h φ C c₀ α : ℝ)
  obtain ⟨φ,hφ,hφmass⟩ := section_le μ (S20.uniformOn (Finset.range K))
    {z | failure z.1 z.2} .of_discrete {φ | φ < K} (phase_support K)
  have hφbound : μ {x | failure x φ} ≤ 1/4 := hφmass.trans hphase
  let G := {x | (∀ a, x.2 a ∈ mainCandidates c s interval) ∧ ¬ failure x φ}
  have hG : μ Gᶜ ≤ 1/4 := by
    have heq : μ Gᶜ = μ {x | failure x φ} := by
      apply measure_congr
      filter_upwards [hsupport] with x hx
      simp [G,hx]
    exact heq.trans_le hφbound
  let f := addressFrame c s interval K h φ 0 tolerance base slope η
  have hex (x : HelperSample × (Fin c.moment → ℤ)) (hx : x ∈ G) :
      ∃ w q, WitnessTable f (actualWitness c s x) C c₀ α w q := by
    apply witness_table
    · exact fun a => candidate_bounds c s interval (hx.1 a)
    · exact le_of_not_gt hx.2
  choose w q hw using hex
  let bad := fun x => if hx : x ∈ G then
    {U | let F := S21.representativeLeaves (f.trueLeaves (w x hx) x.2 (q x hx)) (Fin.addCases (fun _ => false) fun _ => true) (actualWitness c s x).main f.scales U
      base * ((c.moment + (w x hx).links : ℕ) : ℝ) +
        slope / c.shellRatio * F.V f.scales U < S21.gridExcess F f.scales U}
    else ∅
  have hbad x : S21.gridTranslation s.T (bad x) ≤ 1/4 := by
    by_cases hx : x ∈ G
    · simpa only [bad, dite_eq_left hx, f, addressFrame] using hgrid _
        (f.trueLeaves (w x hx) x.2 (q x hx)) _ _ (hw x hx).2.2
    · simp [bad,hx]
  have := grid_probability (time_pos s)
  obtain ⟨U,hU,hUmass⟩ := select_grid μ (S21.gridTranslation s.T) G bad
    (Ico 0 s.T) (grid_support s.T) hG hbad
  refine ⟨φ,hφ,U,hU,hUmass.trans (measure_mono ?_)⟩
  intro x hx
  refine ⟨hx.1.1,w x hx.1,q x hx.1,(hw x hx.1).1,(hw x hx.1).2.1,?_⟩
  have hb := hx.2
  simpa only [bad, dite_eq_left hx.1, mem_ofPred_eq, not_lt, f, addressFrame,
    AddressFrame.trueLeaves, actualWitness, S20.shellScales] using hb

end CriticalFK.P586
