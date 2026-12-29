import CriticalFK.P472Mix
import CriticalFK.P225Null
import CriticalFK.P114Lift
import CriticalFK.P105Excursion
import CriticalFK.S44StatementsMap

/-! P472, part 9: **almost every geometry is the exploration of a field**, up to the coordinates which the branch does not read. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open CriticalFK.S05 S44
open P114 (Same)

/-- What is known of a field with its exploration. -/
structure Crit (h : HField) (g : Geometry) : Prop where
  tour : IsTour h g
  t_cont : Continuous (trunkAt h)
  t_inj : Function.Injective (trunkAt h)
  t_zero : trunkAt h 0 = 0
  t_half : ∀ u, 0 ≤ (trunkAt h u).im
  t_real : interior {u | (trunkAt h u).im = 0} = ∅
  valid : S10.ValidLayer dWin (loopLayer h)
  cell : ∀ n, S10.CellIndex dWin (loopLayer h) n →
    ((loopLayer h).label n = 2 * S10.heightGap ∨ (loopLayer h).label n = -(2 * S10.heightGap)) ∧
      S10.IsJordanWindow (S10.cell dWin (loopLayer h) n) ∧ closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D
  apart : ∀ n m, S10.CellIndex dWin (loopLayer h) n → S10.CellIndex dWin (loopLayer h) m → n ≠ m →
      Disjoint (closure (points (S10.cell dWin (loopLayer h) n))) (closure (points (S10.cell dWin (loopLayer h) m)))
  small : ∀ ε : ℝ, 0 < ε → {n | S10.CellIndex dWin (loopLayer h) n ∧ ε < Metric.diam (points (S10.cell dWin (loopLayer h) n))}.Finite
  off : ∀ n, S10.CellIndex dWin (loopLayer h) n → ∀ u, trunkAt h u ∉ filling h n
  thin : ∀ n, S10.CellIndex dWin (loopLayer h) n → interior {u | trunkAt h u ∈ ring h n} = ∅
  dense : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v

theorem ae_crit_field (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) :
    ∀ᵐ h ∂zeroLaw, Crit h (crit h) := by
  filter_upwards [(crit_spec h1).2.2, h2.2.2.2, h3.2, h4, h5] with h a b c d e
  exact ⟨a, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.2, c.1, c.2.1, c.2.2.1, c.2.2.2, d.1, d.2.2, e⟩

/-- Countably many readings. -/
def rds (g : Geometry) : ℕ → ℂ × ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0) := fun n =>
  (g.full (rationalTime n), g.driver (rationalTime n), g.force (rationalTime n), if P106.has n g then 1 else 0, P106.ends n g)

instance : StandardBorelSpace ℝ≥0 := by
  have : PolishSpace ℝ≥0 := NNReal.isClosedEmbedding_coe.polishSpace
  infer_instance

theorem rds_meas : Measurable rds := Measurable.of_eval fun n => (P106.measurable_full _).prodMk ((P106.measurable_driver _).prodMk
  ((P106.measurable_force _).prodMk ((Measurable.ite (P106.has_meas n) measurable_const measurable_const).prodMk (P106.ends_meas n))))

theorem dense_times : Dense (range rationalTime) := P105.rational_dense

theorem same_of_rds {g g' : Geometry} (e : rds g = rds g') (h : Steady g) (h' : Steady g') : Same g g' := by
  have k := fun n => congrFun e n
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.1.ext_on dense_times h'.1 (by rintro _ ⟨n, rfl⟩; exact congrArg Prod.fst (k n))
  · exact h.2.2.1.ext_on dense_times h'.2.2.1 (by rintro _ ⟨n, rfl⟩; exact congrArg (fun x => x.2.1) (k n))
  · exact h.2.2.2.ext_on dense_times h'.2.2.2 (by rintro _ ⟨n, rfl⟩; exact congrArg (fun x => x.2.2.1) (k n))
  · funext n
    have k1 : (if P106.has n g then 1 else 0) = if P106.has n g' then 1 else 0 := congrArg (fun x => x.2.2.2.1) (k n)
    have k2 : P106.ends n g = P106.ends n g' := congrArg (fun x => x.2.2.2.2) (k n)
    unfold P106.has at k1
    unfold P106.ends at k2
    rcases e1 : g.excursion n with _ | x <;> rcases e2 : g'.excursion n with _ | y
    · rfl
    · rw [e1, e2] at k1; simp at k1
    · rw [e1, e2] at k1; simp at k1
    · rw [e1, e2] at k2; exact congrArg some k2

/-- **Almost every geometry is one of these**, up to `Same`. -/
theorem ae_real (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) :
    ∀ᵐ g ∂critLaw, ∃ h g₀, Crit h g₀ ∧ Same g g₀ := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hp := critLaw_prob
  obtain ⟨Z, hZ, mZ, zZ⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_crit_field h1 h2 h3 h4 h5))
  have hm : Measurable (rds ∘ crit) := rds_meas.comp measurable_crit
  have hN := P225.null_image hm mZ.compl (critLaw.map rds)
  have hfull : ∀ᵐ y ∂critLaw.map rds, y ∈ (rds ∘ crit) '' Zᶜ := by
    have e : critLaw.map rds = zeroLaw.map (rds ∘ crit) := by unfold critLaw; rw [Measure.map_map rds_meas measurable_crit]
    rw [ae_iff]
    change (critLaw.map rds) ((rds ∘ crit) '' Zᶜ)ᶜ = 0
    rw [e] at hN ⊢
    rw [Measure.map_apply₀ hm.aemeasurable hN.compl]
    refine measure_mono_null (fun h hh => ?_) zZ
    by_contra k
    exact hh ⟨h, k, rfl⟩
  have hst : ∀ᵐ g ∂critLaw, Steady g := ae_critLaw measurableSet_steady.nullMeasurableSet (ae_of_all _ steady_crit)
  filter_upwards [ae_of_ae_map rds_meas.aemeasurable hfull, hst] with g ⟨h, hh, e⟩ hs
  have hc : Crit h (crit h) := by by_contra k; exact hh (hZ k)
  exact ⟨h, crit h, hc, same_of_rds e.symm hs (steady_crit h)⟩

/-! ### From the marginals to random splits -/

theorem ae_geo {R : Geometry → Prop} (h : ∀ᵐ g ∂critLaw, R g) {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) : ∀ᵐ p ∂cutMix ρ, R p.2 := by
  have hp := critLaw_prob
  obtain ⟨Z, hZ, mZ, zZ⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : cutMix ρ (Prod.snd ⁻¹' Z) = 0 := mix_null hρ (measurable_snd mZ) fun z _ => by
    have h2 : (univ : Set S05.MarkedD) ×ˢ Z = Prod.snd ⁻¹' Z := by ext; simp
    unfold cutLaw
    rw [← h2, Measure.prod_prod, zZ, mul_zero]
  rw [ae_iff]
  exact measure_mono_null (fun p hp => hZ hp) h1

theorem ae_disk {R : S05.MarkedD → Prop} (hR : MeasurableSet {d | R d}) (h : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ d ∂S05.J 2 z, R d)
    {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) : ∀ᵐ p ∂cutMix ρ, R p.1 := by
  have hp := critLaw_prob
  rw [ae_iff]
  refine mix_null hρ (N := {p : S07.CutSample | ¬ R p.1}) (measurable_fst hR.compl) fun z hz => ?_
  have h2 : {d : S05.MarkedD | ¬ R d} ×ˢ (univ : Set Geometry) = {p : S07.CutSample | ¬ R p.1} := by ext; simp
  unfold cutLaw
  rw [← h2, Measure.prod_prod, ae_iff.1 (h z hz), zero_mul]

/-- The branch reads only these coordinates. -/
theorem same_run {γ : ℝ} {d : S05.MarkedD} {g g' : Geometry} (h : Same g g') : S07.cutReadout γ (d, g) = S07.cutReadout γ (d, g') := by
  obtain ⟨a, b, c, e⟩ := h
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  rfl

end CriticalFK.P472
