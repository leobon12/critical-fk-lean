import CriticalFK.P1990Rel
import CriticalFK.P1990Caller
import CriticalFK.P38Mobius
import CriticalFK.P1998Moves

/-! P1990, part 9: **the laws of a point on two mated rims.** m, m' are the lengths (`TwinRim`), p = m / |m| and p' = (m' moved by the similarity) / |m'| the laws of one point. On every window
well inside U they are proportional (`share_near`), p' sees the outside of V if p does (`share_far`), and off the balls p has no new null sets (`share_off`). A rim inside U: p = p'. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990
open I01 P701 P1622 P598 P1998 K13

section Affine
variable {z a : ℂ}

theorem aff_eq (ha : a ≠ 0) : affineSphere z a = ⇑(P38.affineSphere a z ha) := by
  funext w
  induction w using OnePoint.rec with
  | infty => rfl
  | coe w => change OnePoint.some (z + a * w) = OnePoint.some (a * w + z); rw [add_comm]

theorem aff_measurable (ha : a ≠ 0) : Measurable (affineSphere z a) := by rw [aff_eq ha]; exact (P38.affineSphere a z ha).continuous.measurable
theorem aff_injective (ha : a ≠ 0) : Function.Injective (affineSphere z a) := by rw [aff_eq ha]; exact (P38.affineSphere a z ha).injective
theorem aff_surjective (ha : a ≠ 0) : Function.Surjective (affineSphere z a) := by rw [aff_eq ha]; exact (P38.affineSphere a z ha).surjective

theorem aff_mem (ha : a ≠ 0) (V : Window) (w : Sph) : affineSphere z a w ∈ onSphere (seen z a V) ↔ w ∈ onSphere V := by
  have h : ∀ v : ℂ, a⁻¹ * (z + a * v - z) = v := fun v => by rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha]
  constructor
  · rintro ⟨v,hv,e⟩
    refine ⟨a⁻¹ * (v - z),hv,aff_injective ha (Eq.trans ?_ e)⟩
    change pt (z + a * (a⁻¹ * (v - z))) = pt v
    rw [mul_inv_cancel_left₀ ha]; congr 1; ring
  · rintro ⟨v,hv,rfl⟩
    refine ⟨z + a * v,?_,rfl⟩
    change a⁻¹ * (z + a * v - z) ∈ (V : Set ℂ)
    rw [h]; exact hv

theorem open_onSphere (V : Window) : IsOpen (onSphere V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen
theorem meas_onSphere (V : Window) : MeasurableSet (onSphere V) := (open_onSphere V).measurableSet

theorem inside_seen (ha : a ≠ 0) {V O : Window} (h : Inside V O) : Inside (seen z a V) (seen z a O) := by
  refine ⟨seen_compact ha h.1,fun w hw => h.2 ?_⟩
  have h1 : MapsTo (fun w : ℂ => a⁻¹ * (w - z)) (points (seen z a V)) (points V) := fun w hw => hw
  exact h1.closure (by fun_prop) hw

theorem inside_trans {V O U : Window} (h : Inside V O) (h' : Inside O U) : Inside V U := ⟨h.1,(h.2.trans subset_closure).trans h'.2⟩

/-- Off the balls about the points of S, as seen by x; the centres themselves are allowed. -/
def offBalls (z a : ℂ) (S : Finset ℂ) (ρ : ℝ) : Set Sph := {w | ∀ s ∈ S, w = pt (z + a * s) ∨ w ∉ (fun v : ℂ => pt (z + a * v)) '' Metric.closedBall s ρ}

theorem offBalls_measurable (z a : ℂ) (S : Finset ℂ) (ρ : ℝ) : MeasurableSet (offBalls z a S ρ) := by
  have : offBalls z a S ρ = ⋂ s ∈ S, ({pt (z + a * s)} ∪ ((fun v : ℂ => pt (z + a * v)) '' Metric.closedBall s ρ)ᶜ) := by
    ext w; simp only [offBalls, mem_ofPred_eq, mem_iInter, mem_union, mem_singleton_iff, mem_compl_iff]
  rw [this]
  refine S.measurableSet_biInter fun s _ => (measurableSet_singleton _).union (IsCompact.measurableSet ?_).compl
  exact (isCompact_closedBall s ρ).image (OnePoint.continuous_coe.comp (by fun_prop))

/-- Every point is off the balls if they are small. -/
theorem offBalls_eventually (ha : a ≠ 0) (S : Finset ℂ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (w : Sph) : ∀ᶠ j in atTop, w ∈ offBalls z a S (ρ j) := by
  refine (S.eventually_all (p := fun s j => w = pt (z + a * s) ∨ w ∉ (fun v : ℂ => pt (z + a * v)) '' Metric.closedBall s (ρ j))).2 fun s _ => ?_
  by_cases h : ∃ v, w = pt (z + a * v)
  · obtain ⟨v,rfl⟩ := h
    by_cases hv : v = s
    · exact Eventually.of_forall fun j => Or.inl (by rw [hv])
    · filter_upwards [hρ.eventually (gt_mem_nhds (dist_pos.2 hv))] with j hj
      refine Or.inr ?_
      rintro ⟨v',hv',e⟩
      have e1 : z + a * v' = z + a * v := OnePoint.coe_injective e
      have e2 : v' = v := mul_left_cancel₀ ha (add_left_cancel e1)
      rw [e2, Metric.mem_closedBall] at hv'; exact absurd hv' (not_le.2 hj)
  · exact Eventually.of_forall fun j => Or.inr fun ⟨v,_,e⟩ => h ⟨v,e.symm⟩

end Affine

section Shares
variable {t : ℝ} {z a : ℂ} {U V : Window} {S : Finset ℂ} {ρ : ℝ} {m m' : Measure Sph}

/-- The law of one point, uniform by the length m. -/
def share (m : Measure Sph) : Measure Sph := (m univ)⁻¹ • m

theorem share_prob [IsFiniteMeasure m] (h : m ≠ 0) : IsProbabilityMeasure (share m) :=
  ⟨by rw [share, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 h) (measure_ne_top _ _)]⟩

theorem share_zero [IsFiniteMeasure m] (N : Set Sph) : share m N = 0 ↔ m N = 0 := by
  rw [share, Measure.smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero]
  exact or_iff_right (measure_ne_top _ _)

variable [IsFiniteMeasure m] [IsFiniteMeasure m']

omit [IsFiniteMeasure m'] in
theorem moved_univ (ha : a ≠ 0) : m'.map (affineSphere z a) univ = m' univ := by rw [Measure.map_apply (aff_measurable ha) .univ, preimage_univ]

theorem share_near (h : TwinRim t z a U S ρ m m') (ha : a ≠ 0) (ht : 0 < t) (hV : Inside V U) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ (share m).restrict (onSphere (seen z a V)) = c • (share (m'.map (affineSphere z a))).restrict (onSphere (seen z a V)) := by
  have hs : onSphere (seen z a V) ⊆ onSphere (seen z a U) := image_mono (subset_closure.trans (inside_seen ha hV).2)
  have t0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have t1 : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 : m.restrict (onSphere (seen z a V)) = ENNReal.ofReal t • (m'.map (affineSphere z a)).restrict (onSphere (seen z a V)) := by
    have h2 := congrArg (fun μ : Measure Sph => ENNReal.ofReal t • μ.restrict (onSphere (seen z a V))) h.same
    simp only [Measure.restrict_smul, Measure.restrict_restrict (meas_onSphere _), inter_eq_self_of_subset_left hs, smul_smul, ENNReal.mul_inv_cancel t0 t1, one_smul] at h2
    exact h2.symm
  have u0 := Measure.measure_univ_ne_zero.2 h.pos
  have u0' := Measure.measure_univ_ne_zero.2 h.pos'
  have u1 := measure_ne_top m univ
  have u1' := measure_ne_top m' univ
  refine ⟨(m univ)⁻¹ * (ENNReal.ofReal t * m' univ),mul_ne_zero (ENNReal.inv_ne_zero.2 u1) (mul_ne_zero t0 u0'),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 u0) (ENNReal.mul_ne_top t1 u1'),?_⟩
  rw [share, share, moved_univ ha, Measure.restrict_smul, Measure.restrict_smul, h1, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel u0' u1', mul_one]

theorem share_far (h : TwinRim t z a U S ρ m m') (ha : a ≠ 0) (hV : Inside V U) (h0 : share m (onSphere (seen z a V))ᶜ ≠ 0) :
    share (m'.map (affineSphere z a)) (onSphere (seen z a V))ᶜ ≠ 0 := by
  rw [Ne, share_zero] at h0 ⊢
  intro h1
  refine h0 ?_
  have i := inside_seen (z := z) ha hV
  let K : Set Sph := pt '' closure (points (seen z a V))
  have hK : IsClosed K := (i.1.image OnePoint.continuous_coe).isClosed
  have hs : (onSphere (seen z a V))ᶜ ⊆ (onSphere (seen z a U) ∩ (onSphere (seen z a V))ᶜ) ∪ Kᶜ := fun w hw => by
    by_cases hk : w ∈ K
    · exact Or.inl ⟨image_mono i.2 hk,hw⟩
    · exact Or.inr hk
  have hc : Kᶜ ⊆ (onSphere (seen z a V))ᶜ := compl_subset_compl.2 (image_mono subset_closure)
  refine measure_mono_null hs (measure_union_null ?_ ?_)
  · have h2 := congrArg (fun μ : Measure Sph => μ (onSphere (seen z a V))ᶜ) h.same
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (meas_onSphere _).compl] at h2
    rw [measure_mono_null inter_subset_left h1] at h2
    rw [inter_comm]
    exact (mul_eq_zero.1 h2.symm).resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  · by_contra h2
    refine h.arcs _ hK.isOpen_compl h2 ?_
    rw [← Measure.map_apply (aff_measurable ha) hK.isOpen_compl.measurableSet]
    exact measure_mono_null hc h1

theorem share_off (h : TwinRim t z a U S ρ m m') (ha : a ≠ 0) : (share m).restrict (offBalls z a S ρ) ≪ share (m'.map (affineSphere z a)) := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [share_zero] at h0
  rw [Measure.restrict_apply hN, share_zero]
  have hc : IsClosed (⋃ s ∈ S, Metric.closedBall s ρ) := S.finite_toSet.isClosed_biUnion fun s _ => Metric.isClosed_closedBall
  let W : Window := ⟨(⋃ s ∈ S, Metric.closedBall s ρ)ᶜ,hc.isOpen_compl⟩
  have h1 := h.near W (fun s hs => disjoint_left.2 fun v hv hw => hw (mem_biUnion hs hv)) h0
  rw [Measure.restrict_apply hN] at h1
  have hs : N ∩ offBalls z a S ρ ⊆ (N ∩ onSphere (seen z a W)) ∪ ({pole} ∪ ⋃ s ∈ S, {pt (z + a * s)}) := by
    rintro w ⟨hw,hw'⟩
    by_cases hp : w = pole
    · exact Or.inr (Or.inl hp)
    obtain ⟨v,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    by_cases hv : ∃ s ∈ S, pt v = pt (z + a * s)
    · obtain ⟨s,hs,e⟩ := hv
      exact Or.inr (Or.inr (mem_biUnion hs e))
    · refine Or.inl ⟨hw,v,?_,rfl⟩
      change ¬ a⁻¹ * (v - z) ∈ ⋃ s ∈ S, Metric.closedBall s ρ
      intro hb
      obtain ⟨s,hs,hb⟩ := mem_iUnion₂.1 hb
      rcases hw' s hs with e | e
      · exact hv ⟨s,hs,e⟩
      · refine e ⟨_,hb,?_⟩
        change pt (z + a * (a⁻¹ * (v - z))) = pt v
        rw [mul_inv_cancel_left₀ ha]; congr 1; ring
  refine measure_mono_null hs (measure_union_null h1 (measure_union_null (h.atoms _) ?_))
  exact (measure_biUnion_null_iff S.countable_toSet).2 fun s _ => h.atoms _

omit [IsFiniteMeasure m] [IsFiniteMeasure m'] in
theorem share_inner (h : TwinRim t z a U S ρ m m') (ha : a ≠ 0) (ht : 0 < t) (h0 : m (onSphere (seen z a U))ᶜ = 0) (h0' : m' (affineSphere z a ⁻¹' onSphere (seen z a U))ᶜ = 0) :
    share m = share (m'.map (affineSphere z a)) := by
  have t0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have t1 : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 := h.same
  rw [← preimage_compl, ← Measure.map_apply (aff_measurable ha) (meas_onSphere _).compl] at h0'
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0'), Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)] at h1
  rw [h1, share, share, Measure.smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 t1)) (Or.inl (ENNReal.inv_ne_top.2 t0)), inv_inv]
  congr 1
  rw [mul_comm (ENNReal.ofReal t), mul_assoc, ENNReal.mul_inv_cancel t0 t1, mul_one]

end Shares
end CriticalFK.P1990
