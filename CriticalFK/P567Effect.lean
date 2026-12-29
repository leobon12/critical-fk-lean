import CriticalFK.P567Gain
import CriticalFK.P567Success
import CriticalFK.P570Output
import CriticalFK.P570Transport

/-! P567: the saving of one output (deterministic), and the measurable choice of a successful proposal. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem exists_pick {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [Nonempty ι] (I : Finset ι) {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) :
    ∃ sel : X → ι, Measurable sel ∧ ∀ v, (∃ i ∈ I, v ∈ A i) → sel v ∈ I ∧ v ∈ A (sel v) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary ι, measurable_const, by simp⟩
  | insert i I _ ih =>
    obtain ⟨sel, h1, h2⟩ := ih
    refine ⟨fun v => if v ∈ A i then i else sel v, Measurable.ite (hA i) measurable_const h1, fun v hv => ?_⟩
    by_cases h : v ∈ A i
    · simp [h]
    · obtain ⟨j, hj, hv⟩ := hv
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hv h
      · have := h2 v ⟨j, hj, hv⟩
        simp only [h, ite_false]
        exact ⟨Finset.mem_insert_of_mem this.1, this.2⟩

/-- The regions of a compartment lie in the enlarged disk of the shell. -/
theorem placed_disk {r : CapShape} (hr : r.Geometry) (c : S15.GridCode) {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hz : Metric.closedBall z (8 * s) ⊆ ring) (m : ℕ) (k : Fin r.bins) :
    placed (sub (actualShell c) z s m) (r.V k) ⊆ disk c := by
  rintro p ⟨w, hw, hp⟩
  have h1 : w ∈ ring := (hr.2.2.2 k).2.2.2.1 (subset_closure hw)
  have h2 : z + s * w ∈ ring := hz (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    nlinarith [h1.2])
  have hc := P1450.radius_pos c
  have e : p.1 = (actualShell c).center + (actualShell c).radius * (z + s * w) := by
    rw [← hp]; simp only [place, sub]; push_cast; ring
  change p.1 ∈ Metric.ball _ _
  rw [Metric.mem_ball, e, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h4 : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
  rw [h4]
  nlinarith [h2.2]

/-- Equal profiles in a region give equal lower profiles of all tests of the region. -/
theorem lower_of_profiles {x : OrdinaryData Ω} {ξ : ℝ} {V : Set ℂ} {ω ω' : OrdinaryFieldSample Ω}
    (h : profilesIn x ξ V ω' = profilesIn x ξ V ω) : P569.SameLower x ξ V ω'.1 ω.1 := by
  intro q hq
  have h1 := congrFun (congrArg Prod.fst h) q
  change (x.observations ξ 0 ω'.1).lowerProfile (supportCoordinate V q) =
    (x.observations ξ 0 ω.1).lowerProfile (supportCoordinate V q) at h1
  rw [supportCoordinate_exact V q hq] at h1
  exact h1.symm

/-- The saving of one output: the shortcut of the proposal P is in the region, all shortest paths cross it. -/
theorem gain_at {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric}
    (hE : S17.Splicing (x.passage ξ.val 0)) (hpos : (x.passage ξ.val 0).PositiveUnits) {C c₁ : ℝ≥0} (hc : c₁ < C)
    {r : CapShape} (hr : r.Geometry) {a e B a' : ℝ} (ha : 0 < a) (he : 0 < e) (he2 : e < ((C:ℝ) - c₁) * a / (16 * C))
    {c : S15.GridCode} {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : Metric.closedBall z (8 * s) ⊆ ring) {m : ℕ} {k : Fin r.bins}
    {y : ShellSystem Ω} (y1 : y.offset = m) (y2 : y.saving = ((C:ℝ) - c₁) * a / 2) (y3 : y.chamber = B) (y4 : 0 ≤ y.error)
    (y5 : y.length = a')
    {P : OrdinaryFieldSample Ω} {ω : OrdinaryProposalSample Ω} (h1 : x.NormalizedComparison 0 ω.1.1)
    (h2 : P569.Settled x ξ.val ω.1.1) (h3 : P570.Regular x ξ D C ω.1.1)
    (hp : profilesIn x ξ.val (place (sub (actualShell c) z s m) '' r.V k) ω.1 =
      profilesIn x ξ.val (place (sub (actualShell c) z s m) '' r.V k) P)
    {V : Set Chart} {p₀ p₁ p q : Chart} {d : ℝ≥0∞}
    (hd : ENNReal.ofReal (a * S18.weight ξ.val ((actualShell c).label + m)) ≤ d) {K : Set Chart} {t : ℝ≥0}
    (hK : K ⊆ placed (sub (actualShell c) z s m) (r.V k))
    (hcert : S17.ProtectedCertificate (x.passage ξ.val 0) P.1 K p q t) (ht : (t : ℝ≥0∞) ≤ c₁ * d)
    (hcross : Crosses (x.metric ξ D ω.1.1) (disk c) V p₀ p₁ p q d B a' e (S18.weight ξ.val ((actualShell c).label + m))) :
    ShellGain x ξ D y C c V p₀ p₁ ω := by
  have hu : 0 < S18.weight ξ.val ((actualShell c).label + m) := Real.rpow_pos_of_pos two_pos _
  have hop : IsOpen (place (sub (actualShell c) z s m) '' r.V k) := by
    have hR : (0:ℝ) < (sub (actualShell c) z s m).radius := mul_pos (P1450.radius_pos c) hs
    have hne : ((sub (actualShell c) z s m).radius : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    exact ((Homeomorph.mulLeft₀ _ hne).trans (Homeomorph.addLeft (sub (actualShell c) z s m).center)).isOpenMap _
      (hr.2.2.2 k).1
  have hc2 : S17.ProtectedCertificate (x.passage ξ.val 0) ω.1.1 K p q t :=
    certificate_transfer hx.2.2.1 h1 h2 hE.1.1 hop (lower_of_profiles hp) hcert fun v hv => hK hv
  intro U L γ _ hU hγ _
  obtain ⟨s', t', k1, k2, k3, k4, k5, k6, v, w, k7, k8, k9⟩ := hcross L γ hγ
  refine ⟨s', t', ?_⟩
  have h := gain_of_crosses hE hpos h3.circuits h3.upper hU (hK.trans (placed_disk hr c hs hz m k)) hc2 ht ha hu he hc he2
    hd k1 k2 k3 k4 k5 k6 k7 k8 k9
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  rw [y1, y2, y3, y5]
  refine ⟨g1, g2, g3, g4.trans ?_, g5, g6⟩
  exact mul_le_mul_of_nonneg_right (by linarith) hu.le

end CriticalFK.P567
