import CriticalFK.P114Perm
import CriticalFK.P106Exc

/-! P114: **from almost every sample to almost every geometry.** A property of the geometry which holds for almost
every sample holds for almost every geometry, also when it is not measurable, if it reads only the trace, the driver,
the force and the excursions. The sample is reconstructed from the geometry; the unused signs are fixed once. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P100 (Ex Conv)

/-- Two geometries with the same trace, driver, force and excursions. -/
structure Same (g g' : Geometry) : Prop where
  full : g.full = g'.full
  driver : g.driver = g'.driver
  force : g.force = g'.force
  exc : g.excursion = g'.excursion

theorem geo_congr (κ : ℝ) {b b' : BranchSample} (e : signedGap b = signedGap b') (h : b.1 = b'.1) :
    branchGeometry κ b = branchGeometry κ b' := by
  have e1 : pvIntegral b = pvIntegral b' := by funext t; unfold pvIntegral pvApprox; rw [e]
  have e2 : branchForce κ b = branchForce κ b' := by funext t; unfold branchForce; rw [e1]
  have e3 : branchDriver κ b = branchDriver κ b' := by funext t; unfold branchDriver; rw [e, e2]
  have e4 : fullTrace κ b = fullTrace κ b' := by unfold fullTrace; rw [e3]
  have e5 : localTime κ b = localTime κ b' := by funext t; unfold localTime; rw [e]
  have e6 : inverseLocalTime κ b = inverseLocalTime κ b' := by funext t; unfold inverseLocalTime; rw [e5]
  have e7 : trunkTrace κ b = trunkTrace κ b' := by funext t; unfold trunkTrace; rw [e4, e6]
  have e8 : excursionInterval b = excursionInterval b' := by funext n; unfold excursionInterval; rw [h]
  unfold branchGeometry
  rw [e2, e3, e4, e5, e6, e7, e8]

/-! ### The unused signs -/

open scoped Classical in
def mixS (E : ℕ → Prop) (ε η : ℕ → Bool) : ℕ → Bool := fun n => if E n then ε n else η n

theorem meas_mixS (E : ℕ → Prop) : Measurable fun q : (ℕ → Bool) × (ℕ → Bool) => mixS E q.1 q.2 := by
  classical
  refine measurable_pi_iff.2 fun n => ?_
  unfold mixS
  by_cases h : E n
  · simp only [ite_eq_left h]; exact (measurable_pi_apply n).comp measurable_fst
  · simp only [ite_eq_right h]; exact (measurable_pi_apply n).comp measurable_snd

theorem mix_law (E : ℕ → Prop) : (fairSigns.prod fairSigns).map (fun q => mixS E q.1 q.2) = fairSigns := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (meas_mixS E) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : (ℕ → Bool) × (ℕ → Bool) => mixS E q.1 q.2) ⁻¹' Set.pi s t =
      (Set.pi (s.filter E : Finset ℕ) t) ×ˢ (Set.pi (s.filter fun n => ¬ E n : Finset ℕ) t) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter, mixS]
    constructor
    · intro h
      exact ⟨fun i hi => by have := h i hi.1; rwa [ite_eq_left hi.2] at this,
        fun i hi => by have := h i hi.1; rwa [ite_eq_right hi.2] at this⟩
    · rintro ⟨h1, h2⟩ i hi
      split_ifs with k
      · exact h1 i ⟨hi, k⟩
      · exact h2 i ⟨hi, k⟩
  rw [e, Measure.prod_prod]
  unfold fairSigns
  rw [Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s E _

/-- The sample with other unused signs. -/
def rho (b : BranchSample) (η : ℕ → Bool) : BranchSample := (b.1, mixS (Ex b.1) b.2 η)

theorem meas_rho : Measurable fun q : BranchSample × (ℕ → Bool) => rho q.1 q.2 := by
  classical
  refine measurable_fst.fst.prodMk (measurable_pi_iff.2 fun n => ?_)
  exact Measurable.ite (measurable_fst.fst (meas_Ex n)) ((measurable_pi_apply n).comp measurable_fst.snd)
    ((measurable_pi_apply n).comp measurable_snd)

theorem gap_rho (b : BranchSample) (η : ℕ → Bool) : signedGap (rho b η) = signedGap b := by
  funext t
  unfold signedGap rho mixS
  by_cases ht : 0 < b.1 t
  · simp only [ite_eq_left (P100.index_mem ht)]
  · have : Real.sqrt (b.1 t) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 ht)
    dsimp only
    rw [this, mul_zero, mul_zero]

theorem geo_rho (κ : ℝ) (b : BranchSample) (η : ℕ → Bool) : branchGeometry κ (rho b η) = branchGeometry κ b :=
  geo_congr κ (gap_rho b η) rfl

instance sample_sfinite (κ : ℝ) : SFinite (branchSampleLaw κ) := by unfold branchSampleLaw; infer_instance

theorem rho_null (κ : ℝ) {N : Set BranchSample} (hN : MeasurableSet N) (h0 : branchSampleLaw κ N = 0) :
    ∀ᵐ q ∂(branchSampleLaw κ).prod fairSigns, rho q.1 q.2 ∉ N := by
  have mN : MeasurableSet {q : BranchSample × (ℕ → Bool) | rho q.1 q.2 ∉ N} := (meas_rho hN).compl
  refine (Measure.ae_prod_iff_ae_ae mN).2 ?_
  have mF : MeasurableSet {b : BranchSample | fairSigns {η | rho b η ∈ N} = 0} :=
    (measurable_measure_prodMk_left (meas_rho hN)) (measurableSet_singleton 0)
  have key : ∀ᵐ b ∂branchSampleLaw κ, fairSigns {η | rho b η ∈ N} = 0 := by
    refine (Measure.ae_prod_iff_ae_ae mF).2 ?_
    filter_upwards [(Measure.measure_prod_null hN).1 h0] with w hw
    have h1 : (fairSigns.prod fairSigns) ((fun q => mixS (Ex w) q.1 q.2) ⁻¹' (Prod.mk w ⁻¹' N)) = 0 := by
      rw [← Measure.map_apply (meas_mixS _) (measurable_prodMk_left hN), mix_law]; exact hw
    exact (Measure.measure_prod_null ((meas_mixS (Ex w)) (measurable_prodMk_left hN))).1 h1
  filter_upwards [key] with b hb
  rw [ae_iff]; simpa using hb

/-- One choice of the unused signs is good for almost every sample. -/
theorem exists_signs (κ : ℝ) {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {Z : Set (X × BranchSample)}
    (hZ : MeasurableSet Z) (h0 : (μ.prod (branchSampleLaw κ)) Z = 0) :
    ∃ η : ℕ → Bool, ∀ᵐ x ∂μ, ∀ᵐ b ∂branchSampleLaw κ, (x, rho b η) ∉ Z := by
  have mm : Measurable fun q : (X × BranchSample) × (ℕ → Bool) => (q.1.1, rho q.1.2 q.2) :=
    measurable_fst.fst.prodMk (meas_rho.comp (measurable_fst.snd.prodMk measurable_snd))
  have h1 : ∀ᵐ q ∂(μ.prod (branchSampleLaw κ)).prod fairSigns, (q.1.1, rho q.1.2 q.2) ∉ Z := by
    have h2 : ∀ᵐ x ∂μ, ∀ᵐ q ∂(branchSampleLaw κ).prod fairSigns, (x, rho q.1 q.2) ∉ Z := by
      filter_upwards [(Measure.measure_prod_null hZ).1 h0] with x hx
      exact rho_null κ (measurable_prodMk_left hZ) hx
    have mm' : Measurable fun q : X × (BranchSample × (ℕ → Bool)) => (q.1, rho q.2.1 q.2.2) :=
      measurable_fst.prodMk (meas_rho.comp measurable_snd)
    have h3 := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := (branchSampleLaw κ).prod fairSigns)
      (p := fun q => (q.1, rho q.2.1 q.2.2) ∉ Z) (mm' hZ).compl).2 h2
    exact (measurePreserving_prodAssoc μ (branchSampleLaw κ) fairSigns).quasiMeasurePreserving.ae h3
  obtain ⟨η, hη⟩ := (P107.ae_swap h1).exists
  exact ⟨η, Measure.ae_ae_of_ae_prod hη⟩

/-! ### The sample of a geometry -/

open scoped Classical in
def pathOf (κ : ℝ) (g : Geometry) : RadialPath :=
  if h : Continuous g.driver ∧ Continuous g.force then ⟨fun t => (g.driver t - g.force t) ^ 2 / κ, by
    have := h.1; have := h.2; fun_prop⟩ else 0

def rd (κ : ℝ) (η : ℕ → Bool) (g : Geometry) : BranchSample :=
  rho (pathOf κ g, fun n => decide (0 < g.driver (rationalTime n) - g.force (rationalTime n))) η

theorem meas_pathOf (κ : ℝ) : Measurable (pathOf κ) := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun g : Geometry => pathOf κ g t) = fun g => if Continuous g.driver ∧ Continuous g.force then
      (g.driver t - g.force t) ^ 2 / κ else 0 := by
    funext g; unfold pathOf; split_ifs <;> rfl
  show Measurable fun g : Geometry => pathOf κ g t
  rw [e]
  exact Measurable.ite (P106.measurableSet_driver.inter P106.measurableSet_force)
    ((((P106.measurable_driver t).sub (P106.measurable_force t)).pow_const 2).div_const κ) measurable_const

theorem meas_rd (κ : ℝ) (η : ℕ → Bool) : Measurable (rd κ η) := by
  have h1 : Measurable fun g : Geometry => ((pathOf κ g, fun n => decide (0 < g.driver (rationalTime n) - g.force (rationalTime n))) : BranchSample) := by
    refine (meas_pathOf κ).prodMk (measurable_pi_iff.2 fun n => ?_)
    have mS := measurableSet_lt (measurable_const (a := (0 : ℝ))) ((P106.measurable_driver (rationalTime n)).sub (P106.measurable_force (rationalTime n)))
    refine measurable_to_bool ?_
    convert mS using 1
    ext g; simp
  exact meas_rho.comp (h1.prodMk measurable_const)

theorem rd_geo {κ : ℝ} (hκ : 0 < κ) (η : ℕ → Bool) {b : BranchSample} (hb : ∀ t, 0 ≤ b.1 t)
    (h1 : Continuous (branchGeometry κ b).driver) (h2 : Continuous (branchGeometry κ b).force) :
    rd κ η (branchGeometry κ b) = rho b η := by
  have hg : ∀ t, (branchGeometry κ b).driver t - (branchGeometry κ b).force t = Real.sqrt κ * signedGap b t := fun t => by
    show branchDriver κ b t - branchForce κ b t = _
    unfold branchDriver; ring
  have hs : ∀ t, signedGap b t ^ 2 = b.1 t := fun t => by
    unfold signedGap
    rw [mul_pow, Real.sq_sqrt (hb t)]
    split_ifs <;> ring
  have e1 : pathOf κ (branchGeometry κ b) = b.1 := by
    ext t
    unfold pathOf
    rw [dite_eq_left ⟨h1, h2⟩]
    show ((branchGeometry κ b).driver t - (branchGeometry κ b).force t) ^ 2 / κ = _
    rw [hg, mul_pow, Real.sq_sqrt hκ.le, hs]; field_simp
  unfold rd rho
  rw [e1]
  refine Prod.ext rfl (funext fun n => ?_)
  show mixS (Ex b.1) _ η n = mixS (Ex b.1) b.2 η n
  unfold mixS
  split_ifs with hn
  · have hp : 0 < Real.sqrt κ * Real.sqrt (b.1 (rationalTime n)) := mul_pos (Real.sqrt_pos.2 hκ) (Real.sqrt_pos.2 hn.1)
    show decide (0 < (branchGeometry κ b).driver (rationalTime n) - (branchGeometry κ b).force (rationalTime n)) = b.2 n
    rw [hg]
    unfold signedGap
    rw [hn.2]
    cases b.2 n
    · refine decide_eq_false ?_
      simp only [Bool.false_eq_true, if_false]; linarith
    · refine decide_eq_true ?_
      simp only [if_true]; linarith
  · rfl

/-- **From samples to geometries.** -/
theorem lift_sample (h0 : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) {X : Type} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {p : X → BranchSample → Prop} (h : ∀ᵐ q ∂μ.prod (branchSampleLaw (kappa γ)), p q.1 q.2)
    {Q : X → Geometry → Prop}
    (hQ : ∀ x b g, p x b → Conv (kappa γ) b → Same g (branchGeometry (kappa γ) b) → Q x g) :
    ∀ᵐ q ∂μ.prod (branchLaw (kappa γ)), Q q.1 q.2 := by
  have hm := ((h0.2.2 γ hγ).2.2.1)
  have hκ : 0 < kappa γ := by exact pow_pos hγ.1 2
  have hB := (h0.2.2 γ hγ).2.1
  set κ := kappa γ
  have hc := P100.ae_conv h0 hγ
  have hgg : ∀ᵐ b ∂branchSampleLaw κ, branchGeometry κ b = hm.mk _ b := hm.ae_eq_mk
  have hall : ∀ᵐ q ∂μ.prod (branchSampleLaw κ), p q.1 q.2 ∧ Conv κ q.2 ∧ branchGeometry κ q.2 = hm.mk _ q.2 := by
    filter_upwards [h, Measure.quasiMeasurePreserving_snd.ae (hc.and hgg)] with q a b using ⟨a, b.1, b.2⟩
  obtain ⟨Z, hZ, mZ, zZ⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  obtain ⟨η, hη⟩ := exists_signs κ μ mZ zZ
  set W : Set (X × Geometry) := {q | (q.1, rd κ η q.2) ∉ Z ∧ P103.Tame q.2 ∧ Continuous q.2.driver ∧ Continuous q.2.force ∧
    ∀ n, q.2.full (rationalTime n) = (hm.mk _ (rd κ η q.2)).full (rationalTime n) ∧
      q.2.driver (rationalTime n) = (hm.mk _ (rd κ η q.2)).driver (rationalTime n) ∧
      q.2.force (rationalTime n) = (hm.mk _ (rd κ η q.2)).force (rationalTime n) ∧
      q.2.excursion n = (hm.mk _ (rd κ η q.2)).excursion n} with hW
  have mR : Measurable fun g : Geometry => hm.mk _ (rd κ η g) := hm.measurable_mk.comp (meas_rd κ η)
  have mW : MeasurableSet W := by
    refine (((measurable_fst.prodMk ((meas_rd κ η).comp measurable_snd)) mZ).compl).inter ((measurable_snd P103.measurableSet_tame).inter
      ((measurable_snd P106.measurableSet_driver).inter ((measurable_snd P106.measurableSet_force).inter ?_)))
    have : MeasurableSet {g : Geometry | ∀ n, g.full (rationalTime n) = (hm.mk _ (rd κ η g)).full (rationalTime n) ∧
      g.driver (rationalTime n) = (hm.mk _ (rd κ η g)).driver (rationalTime n) ∧
      g.force (rationalTime n) = (hm.mk _ (rd κ η g)).force (rationalTime n) ∧
      g.excursion n = (hm.mk _ (rd κ η g)).excursion n} := by
      rw [show {g : Geometry | ∀ n, g.full (rationalTime n) = (hm.mk _ (rd κ η g)).full (rationalTime n) ∧
        g.driver (rationalTime n) = (hm.mk _ (rd κ η g)).driver (rationalTime n) ∧
        g.force (rationalTime n) = (hm.mk _ (rd κ η g)).force (rationalTime n) ∧
        g.excursion n = (hm.mk _ (rd κ η g)).excursion n} = ⋂ n, ({g | g.full (rationalTime n) = (hm.mk _ (rd κ η g)).full (rationalTime n)} ∩
        ({g | g.driver (rationalTime n) = (hm.mk _ (rd κ η g)).driver (rationalTime n)} ∩
        ({g | g.force (rationalTime n) = (hm.mk _ (rd κ η g)).force (rationalTime n)} ∩
        {g | g.excursion n = (hm.mk _ (rd κ η g)).excursion n}))) by ext g; simp]
      exact MeasurableSet.iInter fun n => (measurableSet_eq_fun (P106.measurable_full _) ((P106.measurable_full _).comp mR)).inter
        ((measurableSet_eq_fun (P106.measurable_driver _) ((P106.measurable_driver _).comp mR)).inter
        ((measurableSet_eq_fun (P106.measurable_force _) ((P106.measurable_force _).comp mR)).inter
        (measurableSet_eq_fun (P106.measurable_excursion _) ((P106.measurable_excursion _).comp mR))))
    exact measurable_snd this
  have hP := (h0.2.2 γ hγ).1
  have hpos : ∀ᵐ b ∂branchSampleLaw κ, ∀ t, 0 ≤ b.1 t :=
    Measure.quasiMeasurePreserving_fst.ae (hP.2.1.mono fun w hw => hw.2)
  have g1 := ae_of_ae_map hm (P103.ae_tame h0 hγ)
  have g2 := ae_of_ae_map hm (P106.ae_gen h0 hγ)
  have g3 := ae_of_ae_map hm (P106.ae_exc h0 hγ)
  have hWae : ∀ᵐ q ∂μ.prod (branchLaw κ), q ∈ W := by
    refine (Measure.ae_prod_iff_ae_ae mW).2 ?_
    filter_upwards [hη] with x hx
    unfold branchLaw
    refine (ae_map_iff hm (p := fun g => (x, g) ∈ W) (measurable_prodMk_left mW)).2 ?_
    filter_upwards [hx, hpos, g1, g2, g3] with b b1 b2 b3 b4 b5
    have e := rd_geo hκ η b2 b4.cont b5.1
    have e2 : hm.mk _ (rho b η) = branchGeometry κ b := by
      have k : p x (rho b η) ∧ Conv κ (rho b η) ∧ branchGeometry κ (rho b η) = hm.mk _ (rho b η) := by
        by_contra k; exact b1 (hZ k)
      rw [← k.2.2, geo_rho]
    refine ⟨?_, b3, b4.cont, b5.1, fun n => ?_⟩
    · show (x, rd κ η (branchGeometry κ b)) ∉ Z
      rw [e]; exact b1
    · show _ ∧ _ ∧ _ ∧ _
      dsimp only
      rw [e, e2]; exact ⟨rfl, rfl, rfl, rfl⟩
  filter_upwards [hWae] with q hq
  obtain ⟨a1, a2, a3, a4, a5⟩ := hq
  have k : p q.1 (rd κ η q.2) ∧ Conv κ (rd κ η q.2) ∧ branchGeometry κ (rd κ η q.2) = hm.mk _ (rd κ η q.2) := by
    by_contra k; exact a1 (hZ k)
  have G := P100.gen_of k.2.1
  have ho := k.2.2
  rw [← ho] at a5
  refine hQ _ _ _ k.1 k.2.1 ⟨?_, ?_, ?_, funext fun n => (a5 n).2.2.2⟩
  · exact P105.rational_dense.equalizer a2.1 G.tame.1 (funext fun n => (a5 n).1)
  · exact P105.rational_dense.equalizer a3 G.cont (funext fun n => (a5 n).2.1)
  · refine P105.rational_dense.equalizer a4 ?_ (funext fun n => (a5 n).2.2.1)
    refine P106.force_cont (fun t => ?_) G.cont
    show 0 ≤ pathOf κ q.2 t
    unfold pathOf
    split_ifs
    · exact div_nonneg (sq_nonneg _) hκ.le
    · exact le_rfl

end CriticalFK.P114
