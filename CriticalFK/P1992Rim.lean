import CriticalFK.P1992Rings
import CriticalFK.P1897Chart
import CriticalFK.P1863Start
import CriticalFK.P1964Loops
import CriticalFK.P1998Moves
import CriticalFK.P569Area

/-! P1992, the rim of a caller and of its image under the similarity w ↦ z + a w. If the rim lies where the real fields differ by the similarity and one constant, then the two charts differ
by an automorphism of the disk which carries the one length to a multiple of the other (`rim_moved`, from `P1897.length_moved`); so all turns on the rim are the same (`turn_moved`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1992
open S10 S11 K13 P231 P1832 P1853 P1864 P1855 P1551
open S04 (DiskAut autMap boundaryCircle lengthTurn)

/-- What is used of one exploration for the roots. -/
structure Rimmed (r : Tour) : Prop where
  sound : Sound r
  tour : P1863.GoodTour r
  disks : ∀ n, Met r.2.1 n → P223.GoodDisk (quantum r.2.1 n).disk

variable {r r' : Tour}

/-- Turns do not see a factor of the length. -/
theorem turn_smul {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (ν : Measure ℂ) (x y : ℂ) : lengthTurn (c • ν) x y = lengthTurn ν x y := by
  unfold S04.lengthTurn
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.mul_div_mul_left _ _ hc hc']

theorem turn_moved {ν ν' : Measure ℂ} {A : DiskAut} {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (h : ν'.map (autMap A) = c • ν) (h0 : ν' boundaryCircleᶜ = 0) {x y : ℂ}
    (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) : lengthTurn ν' x y = lengthTurn ν (autMap A x) (autMap A y) := by
  rw [← turn_smul hc hc' ν, ← h]
  unfold S04.lengthTurn
  rw [P1863.arc_move rfl h0 hx hy, Measure.map_apply (P88.measurable_autMap A) MeasurableSet.univ, preimage_univ]

/-- The change of the real field on U. -/
theorem real_moved {t : ℝ} {z a : ℂ} {U : Window} {S : Finset ℂ} {ρ : ℝ} {p : P701.Fields × P701.Fields} (hS : ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ))
    (h : P1998.MovedFields t z a U S ρ p) :
    restrictField U p.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) p.1.1) (2 * Real.log ‖a‖ + -Real.log t)) := by
  obtain ⟨-, f, ⟨h1, -, hf⟩, h2⟩ := h
  have e1 : (I01.zoomFields z a 0 p.1).1 = shift (MoT.S03F1.comp ⊤ (P1897.af z a) p.1.1) (2 * Real.log ‖a‖) := by
    show shift _ (2 * Real.log ‖a‖ + 0) = _
    rw [add_zero]; rfl
  have e2 : regular U f = regular U fun _ => -Real.log t := MoT.S03S2.reg_congr hf
  rw [h2 U hS, e1, ← P356.shift_shift, P569.restrict_add h1.continuous, e2]
  exact (P569.restrict_add continuous_const _).symm

theorem region_domain (h : Rimmed r) (h' : Rimmed r') {z a : ℂ} (ha : a ≠ 0) {n n' : ℕ} (m : Met r.2.1 n) (m' : Met r'.2.1 n')
    (hR : region r' n' = P1917.aff z a ha ⁻¹' region r n) : (caller r'.2.1 n').node.domain = P1897.bk z a (caller r.2.1 n).node.domain := by
  have f := P231.fits_slot (h.tour.charts.charts n m)
  have f' := P231.fits_slot (h'.tour.charts.charts n' m')
  refine SetLike.coe_injective (Set.ext fun w => ?_)
  refine (f'.mem_iff (z := w)).symm.trans ?_
  have e : pt w ∈ region r' n' ↔ pt (z + a * w) ∈ region r n := by rw [hR, mem_preimage, P1917.aff_pt]
  exact e.trans (f.mem_iff (z := z + a * w))

/-- **Charts and lengths of one caller, seen through the similarity.** -/
theorem rim_moved (h : Rimmed r) (h' : Rimmed r') {z a : ℂ} (ha : a ≠ 0) {n n' : ℕ} (m : Met r.2.1 n) (m' : Met r'.2.1 n')
    (hR : region r' n' = P1917.aff z a ha ⁻¹' region r n) {U : Window} {τ : ℝ}
    (hL : restrictField U r'.2.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) r.2.1.1.2.1) (2 * Real.log ‖a‖ + τ)))
    (hU : ∀ v ∈ boundaryCircle, (quantum r'.2.1 n').embed v ∈ onSphere U) :
    ∃ A : DiskAut, (∀ v ∈ Metric.closedBall (0 : ℂ) 1, P1917.aff z a ha ((quantum r'.2.1 n').embed v) = (quantum r.2.1 n).embed (autMap A v)) ∧
      (rim r'.2.1 n').map (autMap A) = ENNReal.ofReal (Real.exp τ) • rim r.2.1 n := by
  have v := h.tour.charts.charts n m
  have v' := h'.tour.charts.charts n' m'
  have f := P231.fits_slot v
  have f' := P231.fits_slot v'
  have hD := region_domain h h' ha m m' hR
  obtain ⟨A, hA⟩ := P231.exists_relative (hD ▸ f' : P223.Fits _ (P1897.bk z a (caller r.2.1 n).node.domain)) (P1897.mvC_fits z ha (quantum r.2.1 n).disk f)
  have hA' : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, P1917.aff z a ha ((quantum r'.2.1 n').embed v) = (quantum r.2.1 n).embed (autMap A v) := fun v hv => by
    have e : (quantum r'.2.1 n').embed v = (P1917.aff z a ha).symm ((quantum r.2.1 n).embed (autMap A v)) := hA.2.2 v hv
    rw [e, Homeomorph.apply_symm_apply]
  refine ⟨A, hA', ?_⟩
  have L : (((rim r'.2.1 n').map (quantum r'.2.1 n').embed).restrict (onSphere U)).map (P1917.aff z a ha) =
      ENNReal.ofReal (Real.exp τ) • ((rim r.2.1 n).map (quantum r.2.1 n).embed).restrict (P1917.aff z a ha '' onSphere U) := P1897.length_moved ha f f' hD τ v.2.2 v'.2.2 hL (h.disks n m) (h'.disks n' m')
  have o : rim r.2.1 n boundaryCircleᶜ = 0 := (h.tour.charts.disks n m).rim.1
  have o' : rim r'.2.1 n' boundaryCircleᶜ = 0 := (h'.tour.charts.disks n' m').rim.1
  have mq := (quantum r.2.1 n).continuous_embed.measurable
  have mq' := (quantum r'.2.1 n').continuous_embed.measurable
  have mf := (P1917.aff z a ha).continuous.measurable
  have mA := P88.measurable_autMap A
  have hO : MeasurableSet (onSphere U) := (P223.open_on U).measurableSet
  have inj := P1863.embed_inj h.tour.charts m
  have mC : MeasurableSet (Metric.closedBall (0 : ℂ) 1) := Metric.isClosed_closedBall.measurableSet
  -- both sides on sets of the sphere
  have key : ∀ T : Set Sph, MeasurableSet T → rim r'.2.1 n' {v | (quantum r.2.1 n).embed (autMap A v) ∈ T} = ENNReal.ofReal (Real.exp τ) * rim r.2.1 n ((quantum r.2.1 n).embed ⁻¹' T) := by
    intro T mT
    have e := congrArg (fun μ : Measure Sph => μ T) L
    simp only [Measure.smul_apply, smul_eq_mul] at e
    rw [Measure.map_apply mf mT, Measure.restrict_apply (mf mT), Measure.map_apply mq' ((mf mT).inter hO), Measure.restrict_apply mT,
      Measure.map_apply mq (mT.inter (by rw [Homeomorph.image_eq_preimage_symm]; exact (P1917.aff z a ha).symm.continuous.measurable hO))] at e
    refine Eq.trans ?_ (e.trans ?_)
    · refine measure_congr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 o'] with x hx
      have hx : x ∈ boundaryCircle := not_not.1 hx
      refine propext ?_
      show (quantum r.2.1 n).embed (autMap A x) ∈ T ↔ P1917.aff z a ha ((quantum r'.2.1 n').embed x) ∈ T ∧ (quantum r'.2.1 n').embed x ∈ onSphere U
      rw [hA' x (P1863.circle_closed hx)]
      exact (and_iff_left (hU x hx)).symm
    · congr 1
      refine measure_congr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 o] with x hx
      have hx : x ∈ boundaryCircle := not_not.1 hx
      refine propext ?_
      refine and_iff_left ?_
      rw [← P1853.circle_onto A] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨_, hU y hy, hA' y (P1863.circle_closed hy)⟩
  ext T mT
  rw [Measure.map_apply mA mT, Measure.smul_apply, smul_eq_mul]
  have mI : MeasurableSet ((quantum r.2.1 n).embed '' (T ∩ Metric.closedBall 0 1)) :=
    (mT.inter mC).image_of_continuousOn_injOn (quantum r.2.1 n).continuous_embed.continuousOn (inj.mono inter_subset_right)
  refine Eq.trans (measure_congr ?_) ((key _ mI).trans (congrArg _ (measure_congr ?_)))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 o'] with x hx
    have hx : x ∈ boundaryCircle := not_not.1 hx
    have hy := P1863.circle_closed (P88.autMap_circle A hx)
    exact propext ⟨fun k => ⟨_, ⟨k, hy⟩, rfl⟩, fun ⟨y, hy1, hy2⟩ => (inj hy1.2 hy hy2).subst (motive := fun w => w ∈ T) hy1.1⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 o] with x hx
    have hx : x ∈ boundaryCircle := not_not.1 hx
    have hy := P1863.circle_closed hx
    exact propext ⟨fun ⟨y, hy1, hy2⟩ => (inj hy1.2 hy hy2).subst (motive := fun w => w ∈ T) hy1.1, fun k => ⟨_, ⟨k, hy⟩, rfl⟩⟩

end CriticalFK.P1992
