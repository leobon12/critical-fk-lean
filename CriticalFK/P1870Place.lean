import CriticalFK.P1870Random
import CriticalFK.P1433Sample

/-! P1870: the place is chosen by the area of the field itself. In a small cell the shift seen from the place vanishes, so
the area there does not move; the ring is cut into countably many small cells. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 MoT.S03S2 P54 P1433

/-- The fields whose area is finite and moves by a density. -/
def Tame (k : CylinderField) : Prop := Chaotic (chargedCylinder 2 k) ∧ chaosOf k univ ≠ ∞

/-- The area does not move where the change vanishes. -/
theorem chaos_same {k : CylinderField} (H : Chaotic (chargedCylinder 2 k)) {g : ℂ → ℝ} (hg : Continuous g) {B : Set ℂ}
    (hB : MeasurableSet B) (h0 : ∀ u ∈ B, g u = 0) :
    (chaosOf (k + regular deletedPlane g)).restrict B = (chaosOf k).restrict B := by
  have e : chaosOf (k + regular deletedPlane g) = (chaosOf k).withDensity fun z => ENNReal.ofReal (Real.exp (2 * g z)) := by
    unfold chaosOf
    rw [charged_add]
    exact P53.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2 hg.continuousOn)
  rw [e, restrict_withDensity hB]
  have h1 : (fun z => ENNReal.ofReal (Real.exp (2 * g z))) =ᵐ[(chaosOf k).restrict B] fun _ => 1 := by
    filter_upwards [ae_restrict_mem hB] with u hu
    rw [h0 u hu, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  rw [withDensity_congr_ae h1]
  exact withDensity_one

theorem measurable_mass {B : Set ℂ} (hB : MeasurableSet B) : Measurable fun k : CylinderField => chaosOf k B :=
  (Measure.measurable_coe hB).comp measurable_chaosOf

/-- The area on a set, divided by one plus its mass. -/
def cut (B : Set ℂ) (hB : MeasurableSet B) : Kernel CylinderField ℂ := ⟨fun k => (1 + chaosOf k B)⁻¹ • (chaosOf k).restrict B, by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : Measurable fun k : CylinderField => (1 + chaosOf k B)⁻¹ * chaosOf k (s ∩ B) :=
    ((measurable_mass hB).const_add 1).inv.mul (measurable_mass (hs.inter hB))
  have e : (fun k : CylinderField => ((1 + chaosOf k B)⁻¹ • (chaosOf k).restrict B) s) =
      fun k => (1 + chaosOf k B)⁻¹ * chaosOf k (s ∩ B) := by
    funext k
    rw [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  rw [e]; exact h⟩

theorem cut_apply {B : Set ℂ} (hB : MeasurableSet B) (k : CylinderField) :
    cut B hB k = (1 + chaosOf k B)⁻¹ • (chaosOf k).restrict B := rfl

instance {B : Set ℂ} (hB : MeasurableSet B) : IsFiniteKernel (cut B hB) := ⟨1, ENNReal.one_lt_top, fun k => by
  rw [cut_apply, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  calc (1 + chaosOf k B)⁻¹ * chaosOf k B ≤ (1 + chaosOf k B)⁻¹ * (1 + chaosOf k B) := by gcongr; exact le_add_self
    _ ≤ 1 := ENNReal.inv_mul_le_one _⟩

theorem cut_int {B : Set ℂ} (hB : MeasurableSet B) {k : CylinderField} (hk : chaosOf k B ≠ ∞) (F : ℂ → ℝ≥0∞) :
    (1 + chaosOf k B) * ∫⁻ u, F u ∂cut B hB k = ∫⁻ u in B, F u ∂chaosOf k := by
  rw [cut_apply, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp [hk]), one_mul]

theorem measurable_place {B : Set ℂ} (hB : MeasurableSet B) {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun k => (1 + chaosOf k B) * ∫⁻ u, Φ (k, u) ∂cut B hB k :=
  ((measurable_mass hB).const_add 1).mul hΦ.lintegral_kernel_prod_right'

section
variable {Q : Measure CylinderField} [IsFiniteMeasure Q] (hQ : ∀ᵐ k ∂Q, Tame k)
include hQ

/-- The formula for a fixed place, with the place chosen by the area in a cell as a passenger. -/
theorem fixed_of {B : Set ℂ} (hB : MeasurableSet B) (hB0 : (0 : ℂ) ∉ B) (g : Test deletedPlane)
    (hg : ∀ c ∈ B, ∀ u ∈ B, g (c⁻¹ * u) = 0)
    (h : ∀ c ∈ B, Q.map (S16.addCylinder (seen g c)) =
      Q.withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen g c)) (S16.dirichletPairing (seen g c) k)) :
    Fixed (Q ⊗ₘ cut B hB) B g := by
  intro c hc Ψ hΨ
  have hc0 : c ≠ 0 := fun h => hB0 (h ▸ hc)
  have mg : Measurable (S16.addCylinder (seen g c)) := P355.measurable_shift _
  have m1 : Measurable fun p : CylinderField × ℂ => Ψ (p.1 + regS g c, p.2) :=
    hΨ.comp ((mg.comp measurable_fst).prodMk measurable_snd)
  have mp : Measurable fun k : CylinderField => pr g (k, c) := (measurable_pr g).comp measurable_prodMk_right
  have mL : Measurable fun k : CylinderField => Lik (S16.shiftEnergy g) (pr g (k, c)) :=
    (continuous_lik _).measurable.comp mp
  have m2 : Measurable fun p : CylinderField × ℂ => Ψ p * Lik (S16.shiftEnergy g) (pr g (p.1, c)) :=
    hΨ.mul (mL.comp measurable_fst)
  let G : CylinderField → ℝ≥0∞ := fun k => ∫⁻ u, Ψ (k, u) ∂cut B hB k
  have mG : Measurable G := hΨ.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd m1, Measure.lintegral_compProd m2]
  have e1 : ∫⁻ k, ∫⁻ u, Ψ (k + regS g c, u) ∂cut B hB k ∂Q = ∫⁻ k, G (S16.addCylinder (seen g c) k) ∂Q := by
    refine lintegral_congr_ae (hQ.mono fun k hk => ?_)
    have e := chaos_same hk.1 (seen_smooth g c).continuous hB (hg c hc)
    have e' : cut B hB (k + regS g c) = cut B hB k := by
      have e2 : chaosOf (k + regS g c) B = chaosOf k B := by
        have := congrArg (fun μ : Measure ℂ => μ univ) e
        simpa only [Measure.restrict_apply_univ] using this
      rw [cut_apply, cut_apply, e2, e]
    change _ = ∫⁻ u, Ψ (k + regS g c, u) ∂cut B hB (k + regS g c)
    rw [e']
  have eL : (fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen g c)) (S16.dirichletPairing (seen g c) k)) =
      fun k => Lik (S16.shiftEnergy g) (pr g (k, c)) := by
    funext k
    rw [energy_seen g hc0, ← pair_seen k g hc0]
    rfl
  change ∫⁻ k, ∫⁻ u, Ψ (k + regS g c, u) ∂cut B hB k ∂Q = _
  rw [e1, ← lintegral_map mG mg, h c hc, eL, lintegral_withDensity_eq_lintegral_mul _ mL mG]
  refine lintegral_congr fun k => ?_
  change Lik (S16.shiftEnergy g) (pr g (k, c)) * G k = ∫⁻ u, Ψ (k, u) * Lik (S16.shiftEnergy g) (pr g (k, c)) ∂cut B hB k
  rw [lintegral_mul_const' _ _ (lik_ne_top _ _), mul_comm]

omit hQ in
theorem cut_mem {B : Set ℂ} (hB : MeasurableSet B) (k : CylinderField) : ∀ᵐ u ∂cut B hB k, u ∈ B := by
  rw [cut_apply]; exact Measure.ae_smul_measure (ae_restrict_mem hB) _

omit hQ in
theorem left_cut {B : Set ℂ} (hB : MeasurableSet B) {f : Test deletedPlane} (hf : ∀ c ∈ B, ∀ u ∈ B, f (c⁻¹ * u) = 0)
    (Φ : CylinderField × ℂ → ℝ≥0∞) {k : CylinderField} (hk : Tame k) :
    ∫⁻ u in B, Φ (k + regS f u, u) ∂chaosOf k =
      ∫⁻ u, (1 + chaosOf (k + regS f u) B) * Φ (k + regS f u, u) ∂cut B hB k := by
  have hkB : chaosOf k B ≠ ∞ := ((measure_mono (subset_univ _)).trans_lt hk.2.lt_top).ne
  have hc : 1 + chaosOf k B ≠ ∞ := by simp [hkB]
  rw [← cut_int hB hkB, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr_ae ((cut_mem hB k).mono fun u hu => ?_)
  have e2 : chaosOf (k + regS f u) B = chaosOf k B := by
    have := congrArg (fun μ : Measure ℂ => μ univ) (chaos_same hk.1 (seen_smooth f u).continuous hB (hf u hu))
    simpa only [Measure.restrict_apply_univ] using this
  exact congrArg (fun x => (1 + x) * Φ (k + regS f u, u)) e2.symm

omit hQ in
theorem right_cut {B : Set ℂ} (hB : MeasurableSet B) {f : Test deletedPlane}
    (Φ : CylinderField × ℂ → ℝ≥0∞) {k : CylinderField} (hk : Tame k) :
    ∫⁻ u in B, Φ (k, u) * Lik (S16.shiftEnergy f) (pr f (k, u)) ∂chaosOf k =
      ∫⁻ u, (1 + chaosOf k B) * Φ (k, u) * Lik (S16.shiftEnergy f) (pr f (k, u)) ∂cut B hB k := by
  have hkB : chaosOf k B ≠ ∞ := ((measure_mono (subset_univ _)).trans_lt hk.2.lt_top).ne
  have hc : 1 + chaosOf k B ≠ ∞ := by simp [hkB]
  rw [← cut_int hB hkB, ← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun u => (mul_assoc _ _ _).symm

omit hQ in
theorem unfold_cut {B : Set ℂ} (hB : MeasurableSet B) {F : CylinderField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(Q ⊗ₘ cut B hB) = ∫⁻ k, ∫⁻ u, F (k, u) ∂cut B hB k ∂Q := Measure.lintegral_compProd hF

omit hQ in
theorem mem_comp {B : Set ℂ} (hB : MeasurableSet B) : ∀ᵐ p ∂(Q ⊗ₘ cut B hB), p.2 ∈ B := by
  have m : MeasurableSet {p : CylinderField × ℂ | p.2 ∈ B} := measurable_snd hB
  exact (Measure.ae_compProd_iff m).2 (ae_of_all _ fun k => cut_mem hB k)

theorem cell_cut {B : Set ℂ} (hB : MeasurableSet B) (hB0 : (0 : ℂ) ∉ B) {f : Test deletedPlane}
    (hf : ∀ c ∈ B, ∀ u ∈ B, f (c⁻¹ * u) = 0)
    (h1 : ∀ c ∈ B, Q.map (S16.addCylinder (seen f c)) =
      Q.withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen f c)) (S16.dirichletPairing (seen f c) k))
    (h2 : ∀ c ∈ B, Q.map (S16.addCylinder (seen (-f) c)) =
      Q.withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen (-f) c)) (S16.dirichletPairing (seen (-f) c) k))
    {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ k, ∫⁻ u, Φ (k + regS f u, u) ∂cut B hB k ∂Q =
      ∫⁻ k, ∫⁻ u, Φ (k, u) * Lik (S16.shiftEnergy f) (pr f (k, u)) ∂cut B hB k ∂Q := by
  have hf' : ∀ c ∈ B, ∀ u ∈ B, (-f : Test deletedPlane) (c⁻¹ * u) = 0 := fun c hc u hu => by
    change -(f (c⁻¹ * u)) = 0
    rw [hf c hc u hu, neg_zero]
  have key := eq_all hB0 (mem_comp (Q := Q) hB) (fixed_of hQ hB hB0 f hf h1) (fixed_of hQ hB hB0 (-f) hf' h2) hΦ
  have mL : Measurable fun p => Lik (S16.shiftEnergy f) (pr f p) := (continuous_lik _).measurable.comp (measurable_pr f)
  have n1 : Measurable fun p : CylinderField × ℂ => Φ (p.1 + regS f p.2, p.2) := hΦ.comp (measurable_shifted f)
  have n2 : Measurable fun p : CylinderField × ℂ => Φ p * Lik (S16.shiftEnergy f) (pr f p) := hΦ.mul mL
  exact (unfold_cut hB n1).symm.trans (key.trans (unfold_cut hB n2))

/-- One cell. -/
theorem cell_eq {B : Set ℂ} (hB : MeasurableSet B) (hB0 : (0 : ℂ) ∉ B) {f : Test deletedPlane}
    (hf : ∀ c ∈ B, ∀ u ∈ B, f (c⁻¹ * u) = 0)
    (h1 : ∀ c ∈ B, Q.map (S16.addCylinder (seen f c)) =
      Q.withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen f c)) (S16.dirichletPairing (seen f c) k))
    (h2 : ∀ c ∈ B, Q.map (S16.addCylinder (seen (-f) c)) =
      Q.withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen (-f) c)) (S16.dirichletPairing (seen (-f) c) k))
    {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ k, ∫⁻ u in B, Φ (k + regS f u, u) ∂chaosOf k ∂Q =
      ∫⁻ k, ∫⁻ u in B, Φ (k, u) * Lik (S16.shiftEnergy f) (pr f (k, u)) ∂chaosOf k ∂Q := by
  have key := cell_cut hQ hB hB0 hf h1 h2 (Φ := fun p => (1 + chaosOf p.1 B) * Φ p)
    ((((measurable_mass hB).comp measurable_fst).const_add 1).mul hΦ)
  exact (lintegral_congr_ae (hQ.mono fun k hk => left_cut hB hf Φ hk)).trans
    (key.trans (lintegral_congr_ae (hQ.mono fun k hk => (right_cut hB (f := f) Φ hk).symm)))

/-- The ring of the places. -/
def ring : Set ℂ := {u | 0 ≤ Real.log ‖u‖ ∧ Real.log ‖u‖ < 1 ∧ u ≠ 0}

omit hQ in
theorem measurableSet_ring : MeasurableSet ring := by
  have m : Measurable fun u : ℂ => Real.log ‖u‖ := Real.measurable_log.comp measurable_norm
  exact (measurableSet_le measurable_const m).inter ((measurableSet_lt m measurable_const).inter (measurableSet_singleton 0).compl)

omit hQ in
theorem ring_norm {u : ℂ} (hu : u ∈ ring) : 1 ≤ ‖u‖ := by
  by_contra h
  exact absurd hu.1 (not_le.2 (Real.log_neg (norm_pos_iff.2 hu.2.2) (not_le.1 h)))

/-- **The formula at a place of the ring chosen by the area.** -/
theorem ring_eq {f : Test deletedPlane} (h1f : (1 : ℂ) ∉ tsupport f)
    (h1 : ∀ c ∈ ring, Q.map (S16.addCylinder (seen f c)) =
      Q.withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen f c)) (S16.dirichletPairing (seen f c) k))
    (h2 : ∀ c ∈ ring, Q.map (S16.addCylinder (seen (-f) c)) =
      Q.withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy (seen (-f) c)) (S16.dirichletPairing (seen (-f) c) k))
    {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ k, ∫⁻ u in ring, Φ (k + regS f u, u) ∂chaosOf k ∂Q =
      ∫⁻ k, ∫⁻ u in ring, Φ (k, u) * Lik (S16.shiftEnergy f) (pr f (k, u)) ∂chaosOf k ∂Q := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport f).isOpen_compl 1 h1f
  let D : ℕ → Set ℂ := disjointed fun n => Metric.ball (TopologicalSpace.denseSeq ℂ n) (δ / 2)
  let B : ℕ → Set ℂ := fun n => ring ∩ D n
  have mD : ∀ n, MeasurableSet (D n) := fun n => MeasurableSet.disjointed (fun _ => measurableSet_ball) n
  have mB : ∀ n, MeasurableSet (B n) := fun n => measurableSet_ring.inter (mD n)
  have dB : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  have uB : ring = ⋃ n, B n := by
    have : (⋃ n, D n) = univ := by
      rw [iUnion_disjointed]
      refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (half_pos hδ)
      exact ⟨n, hn⟩
    rw [← inter_iUnion, this, inter_univ]
  have hf : ∀ n, ∀ c ∈ B n, ∀ u ∈ B n, f (c⁻¹ * u) = 0 := by
    intro n c hc u hu
    refine image_eq_zero_of_notMem_tsupport (hball ?_)
    have a1 := Metric.mem_ball.1 (disjointed_subset _ n hc.2)
    have a2 := Metric.mem_ball.1 (disjointed_subset _ n hu.2)
    have a3 : dist u c < δ := (dist_triangle_right u c _).trans_lt (by linarith)
    have hn := ring_norm hc.1
    rw [Metric.mem_ball, dist_eq_norm, show c⁻¹ * u - 1 = c⁻¹ * (u - c) by rw [mul_sub, inv_mul_cancel₀ hc.1.2.2],
      norm_mul, norm_inv]
    rw [dist_eq_norm] at a3
    calc ‖c‖⁻¹ * ‖u - c‖ ≤ 1 * ‖u - c‖ := by gcongr; exact inv_le_one_of_one_le₀ hn
      _ < δ := by rwa [one_mul]
  have fin : ∀ᵐ k ∂Q, ∀ n, chaosOf k (B n) ≠ ∞ := hQ.mono fun k hk n => ((measure_mono (subset_univ _)).trans_lt hk.2.lt_top).ne
  have split : ∀ {Ψ : CylinderField × ℂ → ℝ≥0∞}, Measurable Ψ →
      ∫⁻ k, ∫⁻ u in ring, Ψ (k, u) ∂chaosOf k ∂Q = ∑' n, ∫⁻ k, ∫⁻ u in B n, Ψ (k, u) ∂chaosOf k ∂Q := by
    intro Ψ mΨ
    rw [← lintegral_tsum fun n => ⟨_, measurable_place (mB n) mΨ, fin.mono fun k hk => (cut_int (mB n) (hk n) _).symm⟩]
    refine lintegral_congr fun k => ?_
    rw [uB, lintegral_iUnion mB dB]
  have mL : Measurable fun p => Lik (S16.shiftEnergy f) (pr f p) := (continuous_lik _).measurable.comp (measurable_pr f)
  have s1 := split (hΦ.comp (measurable_shifted f))
  have s2 := split (hΦ.mul mL)
  refine s1.trans (Eq.trans (tsum_congr fun n => ?_) s2.symm)
  exact cell_eq hQ (mB n) (fun h => h.1.2.2 rfl) (hf n) (fun c hc => h1 c hc.1) (fun c hc => h2 c hc.1) hΦ

end

end CriticalFK.P1870
