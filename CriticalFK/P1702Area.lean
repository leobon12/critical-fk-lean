import CriticalFK.P1702Weak
import CriticalFK.P1702Size
import CriticalFK.P1701Area
import CriticalFK.P1160Small
import CriticalFK.P1480Side
import CriticalFK.P873Leaf

/-! P1702: the clause `area` of `P1637.BareSpatial`: the placed areas converge weakly to the area of the sphere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open I01 S48 P1637 P594

theorem sideOf_side (s : Bool) (a : List ℕ) : P661.sideOf (sideAddress s a) = (s, a) := by
  cases s <;> cases a <;> rfl

theorem side_caller {x : PalmSample} {s : Bool} {a : List ℕ} {c} (h : finiteCaller x (sideAddress s a) = some c) :
    ∃ pair, embeddedCut (markedLoop x) = some pair ∧
      descendCaller x.2.1 (freshCaller x.2.1 (if s then pair.2 else pair.1) true) a = some c := by
  unfold finiteCaller at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨pair, hp, h⟩ := h
  refine ⟨pair, hp, ?_⟩
  cases s <;> cases a <;> exact h

/-- Disks at different addresses of one generation have different flags; also on the two sides. -/
theorem caller_apart {x : PalmSample} {s s' : Bool} {a b : List ℕ} {c d} (hl : a.length = b.length) (hn : (s, a) ≠ (s', b))
    (hc : finiteCaller x (sideAddress s a) = some c) (hd : finiteCaller x (sideAddress s' b) = some d) :
    Disjoint (range c.disk.dart) (range d.disk.dart) := by
  obtain ⟨pair, hp, hc⟩ := side_caller hc
  obtain ⟨pair', hp', hd⟩ := side_caller hd
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  have h0 := P1480.cut_apart hp
  by_cases hs : s = s'
  · subst hs
    exact P913.descend_apart a b hl (fun h => hn (by rw [h])) hc hd
  · have h1 := P913.descend_subset a hc
    have h2 := P913.descend_subset b hd
    cases s <;> cases s' <;> first | exact absurd rfl hs | skip
    · exact Disjoint.mono h1 h2 h0
    · exact Disjoint.mono h1 h2 h0.symm

theorem flags_apart (x : PalmSample) {s s' : Bool} {a b : List ℕ} (hl : a.length = b.length) (hn : (s, a) ≠ (s', b)) :
    Disjoint (P1160.flags x (sideAddress s a)) (P1160.flags x (sideAddress s' b)) := by
  refine Finset.disjoint_left.2 fun t h1 h2 => ?_
  simp only [P1160.flags, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨c, hc, hc'⟩ := h1
  obtain ⟨d, hd, hd'⟩ := h2
  exact disjoint_left.1 (caller_apart hl hn hc hd) hc' hd'

theorem flag_cell {x : PalmSample} {A : S12.Address} {c} (hc : finiteCaller x A = some c) {t} (ht : t ∈ P1160.flags x A) (p) :
    ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t p ∈ c.disk.cell := by
  simp only [P1160.flags, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨d, hd, ht⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans hd)
  exact .inl (.inl (mem_iUnion₂.2 ⟨t, ((P873.good_caller hc).flags_iff t).2 ht, p, rfl⟩))

section one
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

theorem limArea_side (Φ : FanSpace T Z) (p : ℝ × (Bool → Z)) (s : Bool) (a : List ℕ) : limArea Φ p (sideAddress s a) =
    (p.1 * Φ.size (p.2 s) a) ^ 2 * (T.disk (Φ.node (p.2 s) a)).totalArea := by
  unfold limArea; rw [sideOf_side]

theorem limArea_nonneg (Φ : FanSpace T Z) (p : ℝ × (Bool → Z)) (A : S12.Address) : 0 ≤ limArea Φ p A :=
  mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

/-- The mass of the flags of the disk at A. -/
def flagMass (x : PalmSample) (A : S12.Address) : ℝ≥0∞ := (4 * ((ST4.size x.1 : ℕ+) : ℝ≥0∞))⁻¹ * (P1160.flags x A).card

theorem flagMass_eq (x : PalmSample) (A : S12.Address) :
    flagMass x A = ENNReal.ofReal ((diskSize A x : ℝ) / (2 * (x.1 + 1 : ℝ))) := by
  have e1 : ((ST4.size x.1 : ℕ+) : ℝ≥0∞) = ENNReal.ofReal (x.1 + 1 : ℝ) := by
    rw [show (x.1 + 1 : ℝ) = ((x.1 + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]; simp [ST4.size]
  have e2 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have e3 : (0 : ℝ) < x.1 + 1 := by positivity
  unfold flagMass
  rw [P1160.flags_card, e1, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast; field_simp; ring

theorem Ready.flagMass (h : Ready Φ x q e y) (A : S12.Address) : Tendsto (fun j => flagMass (x.primary.finite j y) A) atTop
    (𝓝 (ENNReal.ofReal (limArea Φ (q y).2 A / Real.exp (2 * x.height y)))) := by
  simp only [flagMass_eq]
  refine (ENNReal.continuous_ofReal.tendsto _).comp (((h.vol A).div h.unit (Real.exp_pos _).ne').congr' ?_)
  filter_upwards [h.unit.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  have hu : pairAreaUnit (x.primary.scale j) ≠ 0 := by intro h0; rw [h0, zero_mul] at hj; exact lt_irrefl _ hj
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hu]

theorem Ready.small (h : Ready Φ x q e y) {ε : ℝ} (hε : 0 < ε) : ∃ D : ℕ, ∀ s (a : List ℕ), D ≤ a.length →
    ∀ u ∈ P1701.shown Φ (q y).2 (e y) s a, ∀ v ∈ P1701.shown Φ (q y).2 (e y) s a, dist u v ≤ ε := by
  have h1 : ∀ s, ∃ δ > 0, ∀ u v : S07.ClosedDisk, dist u v < δ → dist (e y s u) (e y s v) < ε := fun s => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (e y s).continuous) ε hε
    exact ⟨δ, hδ, fun u v huv => h huv⟩
  choose δ hδ h2 using h1
  have h3 : ∀ s, ∃ B, ∀ a : List ℕ, B < a.length → diam (Φ.view ((q y).2.2 s) a '' closedBall 0 1) < δ s := fun s => by
    obtain ⟨B, hB⟩ := ((h.tame.mesh s (δ s) (hδ s)).image List.length).bddAbove
    exact ⟨B, fun a ha => by by_contra hn; exact absurd (hB ⟨a, not_lt.1 hn, rfl⟩) (not_le.2 ha)⟩
  choose B hB using h3
  refine ⟨max (B false) (B true) + 1, fun s a ha => ?_⟩
  have hD : B s < a.length := by cases s <;> omega
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have hM := P913.view_maps (h.good s) a []
  rw [P1637.ext_apply _ (hM hu), P1637.ext_apply _ (hM hv)]
  refine (h2 _ _ _ ?_).le
  exact (dist_le_diam_of_mem (isBounded_closedBall.subset hM.image_subset) (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)).trans_lt
    (hB _ _ hD)

/-- The part of the sphere's area which belongs to one cell. -/
def cellPart (Φ : FanSpace T Z) (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y) (s : Bool)
    (a : List ℕ) : Measure ST1.Sphere := (ENNReal.ofReal (Real.exp (2 * x.height y)))⁻¹ • P1701.cellArea Φ (q y).2 (e y) s a

theorem cellPart_univ (s : Bool) (a : List ℕ) : cellPart Φ x q e y s a univ =
    ENNReal.ofReal (limArea Φ (q y).2 (sideAddress s a) / Real.exp (2 * x.height y)) := by
  rw [cellPart, Measure.smul_apply, smul_eq_mul, P1701.cellArea_univ, limArea_side,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]

theorem Ready.parts (h : Ready Φ x q e y) (D : ℕ) : ((x.sphere y).1.1.1.2 : Measure ST1.Sphere) =
    Measure.sum fun i : Bool × P492.Addr D => cellPart Φ x q e y i.1 (P913.lst i.2) := by
  have h1 : ENNReal.ofReal (Real.exp (2 * x.height y)) • ((x.sphere y).1.1.1.2 : Measure ST1.Sphere) = P1701.areaSum Φ (q y).2 (e y) :=
    h.fits.area
  have h2 : ENNReal.ofReal (Real.exp (2 * x.height y)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [P1701.areaSum_split h.good (e y) D] at h1
  ext S hS
  have h3 := congrArg (fun μ => (ENNReal.ofReal (Real.exp (2 * x.height y)))⁻¹ * μ S) h1
  simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hS] at h3
  rw [← mul_assoc, ENNReal.inv_mul_cancel h2 ENNReal.ofReal_ne_top, one_mul] at h3
  rw [h3, Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  simp only [cellPart, Measure.smul_apply, smul_eq_mul]

theorem Ready.matched (h : Ready Φ x q e y) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0} (hη : 0 < η) :
    Matched (fun j => S09.placedArea (x.finiteMarked j y).1 (x.primary.placement y j)) ((x.sphere y).1.1.1.2 : Measure ST1.Sphere)
      ε η := by
  obtain ⟨D, hD⟩ := h.small hε
  have hν := h.parts D
  have hfin : ∑' i : Bool × P492.Addr D, cellPart Φ x q e y i.1 (P913.lst i.2) univ ≠ ⊤ := by
    rw [← Measure.sum_apply _ MeasurableSet.univ, ← hν]; exact measure_ne_top _ _
  obtain ⟨J, hJ⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hfin).eventually (gt_mem_nhds (ENNReal.coe_pos.2 hη))).exists
  refine ⟨_, J, fun i => cellPart Φ x q e y i.1 (P913.lst i.2), fun i => P1701.shown Φ (q y).2 (e y) i.1 (P913.lst i.2),
    fun S hS => ?_, fun i _ => ?_, fun i _ => hD _ _ (P913.lst_length _).ge, ?_⟩
  · rw [hν, Measure.sum_apply _ hS, ← ENNReal.sum_add_tsum_compl J]
    gcongr
    refine le_trans ?_ hJ.le
    exact ENNReal.tsum_le_tsum fun i => measure_mono (subset_univ _)
  · exact Measure.ae_smul_measure (P1701.cellArea_carried h.good _ _ _) _
  · have near : ∀ᶠ j in atTop, ∀ i ∈ J, ∃ c, finiteCaller (x.primary.finite j y) (sideAddress i.1 (P913.lst i.2)) = some c ∧
        ∀ p ∈ c.disk.cell, ∃ v ∈ P1701.shown Φ (q y).2 (e y) i.1 (P913.lst i.2), dist (x.primary.placement y j p) v < ε := by
      refine (Filter.eventually_all_finset J).2 fun i _ => ?_
      filter_upwards [h.placed.callers ε hε i.1 (P913.lst i.2)] with j ⟨c, hc, hn⟩
      refine ⟨c, hc, fun p hp => ?_⟩
      obtain ⟨w, hw, h1⟩ := hn.2.2.1 p hp
      exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h1⟩
    have mass : ∀ᶠ j in atTop, ∀ J' ∈ J.powerset, ∑ i ∈ J', cellPart Φ x q e y i.1 (P913.lst i.2) univ ≤
        ∑ i ∈ J', P1702.flagMass (x.primary.finite j y) (sideAddress i.1 (P913.lst i.2)) + η := by
      refine (Filter.eventually_all_finset _).2 fun J' _ => ?_
      have t1 := (tendsto_finsetSum J' fun i _ => h.flagMass (sideAddress i.1 (P913.lst i.2))).add_const (η : ℝ≥0∞)
      simp only [cellPart_univ]
      refine (t1.eventually (lt_mem_nhds (ENNReal.lt_add_right ?_ (by simpa using hη.ne')))).mono fun j hj => hj.le
      exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top
    filter_upwards [near, mass] with j h1 h2 J' hJ' S hS hK
    refine (h2 J' (Finset.mem_powerset.2 hJ')).trans ?_
    gcongr
    let z := x.primary.finite j y
    let L : Finset (ST1.Flag (ST4.size z.1)) := J'.biUnion fun i => P1160.flags z (sideAddress i.1 (P913.lst i.2))
    have hL : (∑ i ∈ J', P1702.flagMass z (sideAddress i.1 (P913.lst i.2))) = (4 * ((ST4.size z.1 : ℕ+) : ℝ≥0∞))⁻¹ * L.card := by
      rw [Finset.card_biUnion fun i _ k _ hik => flags_apart z (by rw [P913.lst_length, P913.lst_length]) ?_]
      · unfold P1702.flagMass; rw [← Finset.mul_sum]; push_cast; rfl
      · intro he
        obtain ⟨e1, e2⟩ := Prod.mk.inj he
        exact hik (Prod.ext e1 (P913.lst_injective e2))
    rw [hL]
    have h3 : S09.placedArea (x.finiteMarked j y).1 (x.primary.placement y j) S =
        ST1.area (ST1.representative z.2.1.1.1).1.val (x.primary.placement y j ⁻¹' S) :=
      Measure.map_apply (x.primary.placement y j).continuous.measurable hS
    rw [h3]
    refine area_many _ ((x.primary.placement y j).continuous.measurable hS) L fun t ht p => ?_
    obtain ⟨i, hi, ht⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨c, hc, hc'⟩ := h1 i (hJ' hi)
    exact hK i hi _ (hc' _ (flag_cell hc ht p))

/-- **The areas.** -/
theorem Ready.area (h : Ready Φ x q e y) :
    S09.FiniteWeakly (fun j => S09.placedArea (x.finiteMarked j y).1 (x.primary.placement y j))
      ((x.sphere y).1.1.1.2 : Measure ST1.Sphere) := by
  have : ∀ j, IsProbabilityMeasure (S09.placedArea (x.finiteMarked j y).1 (x.primary.placement y j)) :=
    fun j => P191.placed_probability _ _
  exact weakly_of_matched fun _ hε _ hη => h.matched hε hη

end one
end CriticalFK.P1702
#print axioms CriticalFK.P1702.Ready.area
