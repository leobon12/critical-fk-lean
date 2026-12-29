import CriticalFK.P539Common
import CriticalFK.P539Weights
import CriticalFK.P539Build
import CriticalFK.P513Ordinary

/-! P539: the free maps of all offsets as an input of the construction `Input.build`. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

theorem ends_measurable : MeasurableSet {z : SphereMarked | OrdinaryEnds z} := by
  have h (k : Fin 3) (b : Bool) : MeasurableSet {z : SphereMarked | z.1.2 k ∈ S08.sideDomain z.2.1 b} := by
    have h1 : Measurable fun z : SphereMarked => (((z.2.1,b),z.1.2 k) : (ST3.Loop × Bool) × ST3.Sphere) :=
      (measurable_snd.fst.prodMk measurable_const).prodMk ((measurable_pi_apply k).comp measurable_fst.snd)
    exact h1 P170.measurableSet_side
  exact (measurable_snd.snd (measurableSet_singleton false)).inter
    (((h 0 false).inter (h 2 true)).union ((h 0 true).inter (h 2 false)))

theorem class_eq : ordinaryContinuumClass = pairContinuumClass.restrict (Prod.fst ⁻¹' {z | OrdinaryEnds z}) := by
  have := P192.marked_sfinite
  have e : (Prod.fst ⁻¹' {z | OrdinaryEnds z} : Set (SphereMarked × ℝ)) = {z | OrdinaryEnds z} ×ˢ univ := by
    ext v; simp
  rw [ordinaryContinuumClass, pairContinuumClass, e, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict ends_measurable]
  congr 2
  ext z
  exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩

/-- The change of height for offset `i`. -/
def shiftBy (i : ℤ) : SphereMarked × ℝ ≃ᵐ SphereMarked × ℝ :=
  (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.addRight (-((i : ℝ) * Real.log 2)))

theorem shiftBy_apply (i : ℤ) (q : SphereMarked × ℝ) : shiftBy i q = (q.1,q.2 + -((i : ℝ) * Real.log 2)) := rfl

variable {j : ℕ → ℕ} {T : ℕ → ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem Common.limit_meas (c : Common j T Ω) : Measurable fun ω => (c.sphere ω,c.height ω) :=
  c.sphere_meas.prodMk c.height_meas

theorem Common.ae (c : Common j T Ω) {p : SphereMarked → Prop} (hp : ∀ᵐ z ∂sphereMarkedLaw, z.2.2 = false → p z) :
    ∀ᵐ ω ∂c.law, p (c.sphere ω) := by
  have hf : MeasurableSet {z : SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
  have h4 : ∀ᵐ v ∂pairContinuumClass, p v.1 := Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_iff' hf).2 hp)
  exact ae_of_ae_map c.limit_meas.aemeasurable (c.ac.ae_le h4)

def Common.A (c : Common j T Ω) : Set Ω := {ω | OrdinaryEnds (c.sphere ω)}

theorem Common.A_meas (c : Common j T Ω) : MeasurableSet c.A := c.sphere_meas ends_measurable

theorem Common.A_pos (c : Common j T Ω) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : c.law c.A ≠ 0 := by
  have := P192.marked_sfinite
  intro h
  have h1 : (c.law.map fun ω => (c.sphere ω,c.height ω)) (Prod.fst ⁻¹' {z | OrdinaryEnds z}) = 0 := by
    rw [Measure.map_apply c.limit_meas (measurable_fst ends_measurable)]; exact h
  have h2 := c.ca h1
  have e : (Prod.fst ⁻¹' {z | OrdinaryEnds z} : Set (SphereMarked × ℝ)) = {z | OrdinaryEnds z} ×ˢ univ := by ext v; simp
  rw [pairContinuumClass, e, Measure.prod_prod, measure_univ, mul_one, Measure.restrict_apply ends_measurable,
    inter_eq_left.2 fun z hz => hz.1] at h2
  exact ends_positive hC h9 h2

/-- Law of the limit under the condition of opposite ends. -/
def Common.nu (c : Common j T Ω) : Measure (SphereMarked × ℝ) :=
  ((c.law c.A)⁻¹ • c.law.restrict c.A).map fun ω => (c.sphere ω,c.height ω)

theorem Common.nu_class (c : Common j T Ω) (_hA : c.law c.A ≠ 0) :
    c.nu ≪ ordinaryContinuumClass ∧ ordinaryContinuumClass ≪ c.nu := by
  have := c.prob
  have e : c.nu = (c.law c.A)⁻¹ • (c.law.map fun ω => (c.sphere ω,c.height ω)).restrict
      (Prod.fst ⁻¹' {z | OrdinaryEnds z}) := by
    rw [Common.nu, Measure.restrict_map c.limit_meas (measurable_fst ends_measurable)]
    exact Measure.map_smul _ c.limit_meas.aemeasurable
  rw [e, class_eq]
  exact ⟨(c.ac.restrict _).smul_left _, (c.ca.restrict _).smul_right (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))⟩

theorem Common.nu_shift (c : Common j T Ω) (hA : c.law c.A ≠ 0) (i : ℤ) :
    c.nu.map (shiftBy i) ≪ c.nu ∧ c.nu ≪ c.nu.map (shiftBy i) := by
  obtain ⟨h1, h2⟩ := c.nu_class hA
  have h3 := P513.class_shift (-((i : ℝ) * Real.log 2))
  have h4 := P513.class_shift ((i : ℝ) * Real.log 2)
  have e3 : (shiftBy i : SphereMarked × ℝ → _) = Prod.map id fun t => t + -((i : ℝ) * Real.log 2) := rfl
  refine ⟨((h1.map (shiftBy i).measurable).trans h3).trans h2, h1.trans (Measure.AbsolutelyContinuous.trans ?_
    (h2.map (shiftBy i).measurable))⟩
  have h5 := h4.map (shiftBy i).measurable
  rw [Measure.map_map (shiftBy i).measurable (by fun_prop)] at h5
  convert h5
  rw [e3, show (Prod.map id (fun t : ℝ => t + -((i : ℝ) * Real.log 2)) ∘ Prod.map id fun t => t + (i : ℝ) * Real.log 2) =
    (id : SphereMarked × ℝ → SphereMarked × ℝ) from
    funext fun v => Prod.ext rfl (add_neg_cancel_right _ _), Measure.map_id]

variable {L : ST2.State × Loop → ℝ} {ρ : ST2.SphereProbability → ST2.State}

theorem reading_pos {S : SphereMarked} (h : Facts L ρ S) (t : ℝ) : 0 < (limitRead L (S,t)).2.2.2 := by
  obtain ⟨i, hi⟩ := h.good.central
  refine mul_pos ?_ (Real.exp_pos _)
  rw [← h.length, ← hi]
  exact h.good.length i

theorem ends_near {z : ℕ → PalmSample} {P : ℕ → ℝ} {S : SphereMarked} {t : ℝ} (h : Near z P S t) (hS : Facts L ρ S) :
    ∀ᶠ n in atTop, (OppositeEnds (z n) ↔ OrdinaryEnds S) := by
  obtain ⟨i, hi⟩ := hS.good.central
  exact h.ends hS.good.blue (hi ▸ hS.good.simple i) (hi ▸ hS.good.planar i) hS.first hS.last

theorem input_exists (hL : Measurable L) (c : Common j T Ω) (hj : StrictMono j)
    (hf : ∀ᵐ ω ∂c.law, Facts L ρ (c.sphere ω)) (hA : c.law c.A ≠ 0) :
    ∃ x : Input ℤ Ω (SphereMarked × ℝ) PalmSample Reading, x.law = c.law ∧ x.limit = (fun ω => (c.sphere ω,c.height ω)) ∧
      x.read = limitRead L ∧ x.var = c.maps 0 ∧ x.A = c.A ∧ x.target = (fun i n => ordinaryLaw (per j i n)) ∧
      x.zero = 0 ∧ x.shift = shiftBy := by
  have := c.prob
  have hr := limitRead_measurable hL
  have key (i : ℤ) := weights (μ := c.law) (x := c.maps 0) (y := c.maps i) (P := per j 0) (P' := per j i)
    (per_pos j 0) (per_pos j i) (c.maps_law 0) (c.maps_law i)
    (fun n => (P514.OrdinaryProbability_of _ (per_pos j i n)).2.2.2) (t := (2 : ℝ) ^ i) (zpow_pos two_pos i) (per_quot hj i)
    c.A_meas hA
    (by filter_upwards [c.near 0, hf] with ω h1 h2 using ends_near h1 h2)
    (by filter_upwards [c.near i, hf] with ω h1 h2 using ends_near h1 h2)
    (r := fun ω => limitRead L (c.sphere ω,c.height ω)) (r' := fun ω => limitRead L (shiftBy i (c.sphere ω,c.height ω)))
    (hr.comp c.limit_meas) (hr.comp ((shiftBy i).measurable.comp c.limit_meas))
    (by filter_upwards [c.near 0, hf] with ω h1 h2 using
      read_limit h2.good.blue h2.length (per_tendsto hj 0) h1.normal h1.central h1.marked h1.area)
    (by
      filter_upwards [c.near i, hf] with ω h1 h2
      refine read_limit h2.good.blue h2.length (per_tendsto hj 0) h1.normal h1.central h1.marked ?_
      have h3 := (areaUnit_quot (per_tendsto hj 0) (zpow_pos two_pos i) (per_quot hj i)).mul h1.area
      rw [← Real.exp_add, Real.log_zpow] at h3
      change Tendsto _ _ (𝓝 (Real.exp (2 * (c.height ω + -((i : ℝ) * Real.log 2)))))
      rw [show 2 * (c.height ω + -((i : ℝ) * Real.log 2)) = 2 * -((i : ℝ) * Real.log 2) + 2 * c.height ω by ring]
      refine h3.congr' ?_
      filter_upwards [(per_tendsto hj i).eventually_gt_atTop 1] with n hn
      have h4 : pairAreaUnit (per j i n) ≠ 0 := by
        have := (Real.log_pos hn).ne'
        have := Real.pi_pos.ne'
        have := (per_pos j i n).ne'
        unfold pairAreaUnit
        positivity
      field_simp)
    (hf.mono fun ω h => reading_pos h _) (hf.mono fun ω h => reading_pos h _)
  choose d w k1 k2 k3 k4 k5 k6 k7 using key
  exact ⟨{
    law := c.law
    prob := c.prob
    limit := fun ω => (c.sphere ω,c.height ω)
    limit_meas := c.limit_meas
    read := limitRead L
    read_meas := hr
    var := c.maps 0
    var_meas := fun n => (c.maps_law 0 n).1
    A := c.A
    A_meas := c.A_meas
    A_pos := hA
    target := fun i n => ordinaryLaw (per j i n)
    dens := d
    dens_meas := k1
    dens_one := k2
    target_eq := k3
    weight := w
    weight_meas := k4
    weight_one := k5
    weight_lim := k6
    zero := 0
    shift := shiftBy
    shift_zero := fun q => by simp [shiftBy_apply]
    shift_law := k7
    shift_ac := c.nu_shift hA }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CriticalFK.P539
