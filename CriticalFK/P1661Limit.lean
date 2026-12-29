import CriticalFK.P1661Dip
import CriticalFK.P1645Equal
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! P1661: the law of the whole scaled path of the peeling converges along converging starts. Up to a time shortly
before the end this is the local coupling; behind it the side sum stays small outside of a dip. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1661
open F14 S08 GMCTilings

/-- The path read from a peeling sequence. -/
def route (P : ℝ) (b : SideLengths) (s : PeelingSequence) : S12.SidePath := P967.routePath P (b,S48.stopWord s)

theorem measurable_word {α : Type*} [MeasurableSpace α] (f : List Step → α) :
    Measurable fun s : PeelingSequence => f (S48.stopWord s) := by
  have := P163.countable_step
  exact (Measurable.of_discrete (f := f)).comp P483.measurable_stopWord

theorem measurable_route (P : ℝ) (b : SideLengths) : Measurable (route P b) :=
  measurable_word fun w => P967.routePath P (b,w)

theorem measurable_dip (Q δ ε : ℝ) (b : SideLengths) :
    MeasurableSet {s : PeelingSequence | Dip Q δ ε b (S48.stopWord s)} :=
  measurableSet_setOfPred.2 (measurable_word fun w => Dip Q δ ε b w)

instance (b : SideLengths) : IsProbabilityMeasure (peelingSequenceLaw b) := (P483.sequence_spec b).1

def routeLaw (P : ℝ) (b : SideLengths) : ProbabilityMeasure S12.SidePath :=
  ⟨(peelingSequenceLaw b).map (route P b),
    (Measure.isProbabilityMeasure_map_iff (measurable_route P b).aemeasurable).2 inferInstance⟩

/-- Small dips at some late level have small probability, uniformly. -/
theorem dips_small {θ : ℝ≥0∞} (hθ : 0 < θ) : ∃ M : ℕ, ∀ (Q : ℝ), 0 < Q → ∀ b,
    peelingSequenceLaw b (⋃ m : ℕ, {s | Dip Q ((1/2)^(2*(m+M))) ((1/2)^(m+M)) b (S48.stopWord s)}) ≤ θ := by
  obtain ⟨C, hC, H⟩ := dip_mass
  let f : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (C * (1/4)^m)
  have hs : Summable fun m : ℕ => C * (1/4:ℝ)^m := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hf : ∑' m, f m ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]; exact ENNReal.ofReal_ne_top
  obtain ⟨M, hM⟩ := (ENNReal.tendsto_nhds_zero.1 (ENNReal.tendsto_sum_nat_add f hf) θ hθ).exists
  refine ⟨M, fun Q hQ b => (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun m => ?_).trans hM)⟩
  refine (H Q _ _ hQ (by positivity) (by positivity) b).trans (le_of_eq ?_)
  simp only [f]
  congr 2
  have hx : (0:ℝ) < (1/2)^(m+M) := by positivity
  rw [mul_comm 2, pow_mul, pow_two ((1/2:ℝ)^(m+M)), mul_div_assoc, div_self hx.ne', mul_one, ← pow_mul,
    mul_comm (m+M) 2, pow_mul]
  norm_num

/-- **Convergence of the law of the whole path.** -/
theorem route_converges {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z) :
    ∃ ν : ProbabilityMeasure S12.SidePath, Tendsto (fun n => routeLaw (P n) (b n)) atTop (𝓝 ν) := by
  obtain ⟨Q, hQ, hW, -, hae⟩ := P163.path_coupling (P161.E5_1_of P483.recursion) (P162.L5_10e_of P483.recursion)
    P483.corner_law P483.sequences hs
  have hm : ∀ n, Measurable fun x : (ℕ → PeelingSequence) × S07.CornerPath => x.1 n := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  let X : ℕ → (ℕ → PeelingSequence) × S07.CornerPath → S12.SidePath := fun n x => route (P n) (b n) (x.1 n)
  let Z : (ℕ → PeelingSequence) × S07.CornerPath → S12.SidePath := fun x => P661.limPath x.2 1
  have hX : ∀ n, Measurable (X n) := fun n => (measurable_route _ _).comp (hm n)
  have hZ : Measurable Z := P1645.limPath_measurable.comp (measurable_snd.prodMk measurable_const)
  have htr : ∀ n {p : PeelingSequence → Prop}, (∀ᵐ s ∂peelingSequenceLaw (b n), p s) → ∀ᵐ x ∂Q, p (x.1 n) := fun n p hp =>
    ae_of_ae_map (hm n).aemeasurable (by rw [hW n]; exact hp)
  have h1 := ae_all_iff.2 fun n => htr n (P483.sequence_word (b n))
  have h2 := ae_all_iff.2 fun n => htr n (admissible_word (b n))
  have hmeas : TendstoInMeasure Q X atTop Z := by
    intro ε hε
    refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
    have hθ2 : 0 < θ/2 := ENNReal.half_pos hθ.ne'
    obtain ⟨M, hM⟩ := dips_small hθ2
    let D : ℕ → Set PeelingSequence := fun n =>
      ⋃ m : ℕ, {s | Dip (P n) ((1/2)^(2*(m+M))) ((1/2)^(m+M)) (b n) (S48.stopWord s)}
    have hD : ∀ n, MeasurableSet (D n) := fun n => .iUnion fun m => measurable_dip _ _ _ _
    let B : ℕ → Set ((ℕ → PeelingSequence) × S07.CornerPath) := fun n => (fun x => x.1 n) ⁻¹' D n
    have hB : ∀ n, MeasurableSet (B n) := fun n => hm n (hD n)
    have hBle : ∀ n, Q (B n) ≤ θ/2 := fun n => by
      have e : Q (B n) = peelingSequenceLaw (b n) (D n) := by rw [← hW n, Measure.map_apply (hm n) (hD n)]
      rw [e]
      exact hM _ (by linarith [hs.1 n]) _
    let A : ℕ → Set ((ℕ → PeelingSequence) × S07.CornerPath) := fun n => {x | ε ≤ edist (X n x) (Z x)} \ B n
    have hA : ∀ n, MeasurableSet (A n) := fun n =>
      (measurableSet_le measurable_const ((hX n).edist hZ)).diff (hB n)
    have hAt : Tendsto (fun n => Q (A n)) atTop (𝓝 (Q ∅)) := by
      refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty hA ?_
      filter_upwards [hae, h1, h2] with x hx h1 h2
      obtain ⟨hv, -, hJ, -⟩ := hx
      choose c hc using h2
      obtain ⟨m, hm⟩ := close_edist (Z x) hε
      have hJ' : PreterminalJ1 (fun n => sequencePath (P n) (b n) (S48.asSequence (S48.stopWord (x.1 n)))) x.2 := by
        simp only [h1]; exact hJ
      filter_upwards [close_or_dip hs.1 hs.2.1 hv hc hJ' (δ := (1/2)^(2*(m+M))) (ε := (1/2)^(m+M)) (by positivity) (by positivity)]
        with n hn
      refine iff_of_false ?_ (notMem_empty _)
      rintro ⟨h3, h4⟩
      rcases hn with hn | hn
      · exact h4 (mem_iUnion.2 ⟨m, hn⟩)
      · refine absurd (hm (m+M) (Nat.le_add_right _ _) (X n x) ?_) (not_lt.2 h3)
        have e : X n x = P661.sidesPath (P n) (c n) := by
          simp only [X, route, P967.routePath, hc, Option.getD_some]
        rw [e]; exact hn
    rw [measure_empty] at hAt
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hAt _ hθ2] with n hn
    refine (measure_mono (t := A n ∪ B n) fun x hx => ?_).trans ((measure_union_le _ _).trans
      ((add_le_add hn (hBle n)).trans (ENNReal.add_halves θ).le))
    by_cases h : x ∈ B n
    exacts [.inr h, .inl ⟨hx, h⟩]
  have hd := (hmeas.tendstoInDistribution fun n => (hX n).aemeasurable).tendsto
  refine ⟨_, hd.congr fun n => Subtype.ext ?_⟩
  change Q.map (X n) = (peelingSequenceLaw (b n)).map (route (P n) (b n))
  rw [← hW n, Measure.map_map (measurable_route _ _) (hm n)]
  rfl

end CriticalFK.P1661
#print axioms CriticalFK.P1661.route_converges
