import CriticalFK.P621PairDefs
import CriticalFK.P181Triple
import CriticalFK.P613Disk
import CriticalFK.P601Reroot
import CriticalFK.P38NearIdentity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! P760: the nested loops carried by the chart `v ↦ rootMap z (v / w)` of the disk, measurably in `(z, w)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT Matrix
open scoped ENNReal Classical
namespace CriticalFK.P760
open S04 S49 P88
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)

abbrev Chart := P601.InteriorMark × P601.UnitPoint

/-- Its matrix. -/
def chartMat (q : Chart) : P181.Mat :=
  !![P601.rootPhase q.1 / (q.2 : ℂ), (q.1 : ℂ);
    star (q.1 : ℂ) * (P601.rootPhase q.1 / (q.2 : ℂ)), 1]

theorem unit_ne (w : P601.UnitPoint) : (w : ℂ) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [w.2]; exact one_ne_zero)

theorem ratio_norm (q : Chart) : ‖P601.rootPhase q.1 / (q.2 : ℂ)‖ = 1 := by
  rw [norm_div, P601.rootPhase_norm, q.2.2, div_one]

theorem chartMat_det (q : Chart) : (chartMat q).det ≠ 0 := by
  have h1 : P601.rootPhase q.1 / (q.2 : ℂ) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [ratio_norm]; exact one_ne_zero)
  have h2 : 1 - star (q.1 : ℂ) * (q.1 : ℂ) ≠ 0 := by
    intro h
    have h3 : ‖star (q.1 : ℂ) * (q.1 : ℂ)‖ = 1 := by
      rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, norm_star] at h3
    nlinarith [q.1.2, norm_nonneg (q.1 : ℂ)]
  have h3 : (chartMat q).det =
      P601.rootPhase q.1 / (q.2 : ℂ) * (1 - star (q.1 : ℂ) * (q.1 : ℂ)) := by
    rw [chartMat, Matrix.det_fin_two_of]; ring
  rw [h3]
  exact mul_ne_zero h1 h2

theorem continuous_chartMat : Continuous chartMat := by
  have h0 : Continuous fun q : Chart => (q.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  have h1 : Continuous fun q : Chart => P601.rootPhase q.1 / (q.2 : ℂ) := by
    refine Continuous.div ?_ (continuous_subtype_val.comp continuous_snd) fun q => unit_ne q.2
    unfold P601.rootPhase
    refine (continuous_const.add h0).neg.div (continuous_const.add h0.star) fun q h => ?_
    apply P601.one_add_ne_zero q.1
    simpa using congrArg star h
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h0
  · exact h0.star.mul h1
  · exact continuous_const

/-- The chart of the closed disk as a homeomorphism of the sphere. -/
def chartHomeo (q : Chart) : ST3.Sphere ≃ₜ ST3.Sphere := P181.mobius (chartMat q) (chartMat_det q)

theorem chartHomeo_pt (q : Chart) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    chartHomeo q (pt v) = pt (rootMap q.1 (v / (q.2 : ℂ))) := by
  have hd : 1 + star (q.1 : ℂ) * (P601.rootPhase q.1 / (q.2 : ℂ)) * v ≠ 0 := by
    intro h
    have h1 : ‖star (q.1 : ℂ) * (P601.rootPhase q.1 / (q.2 : ℂ)) * v‖ = 1 := by
      rw [show star (q.1 : ℂ) * (P601.rootPhase q.1 / (q.2 : ℂ)) * v = -1 by linear_combination h]
      simp
    rw [norm_mul, norm_mul, ratio_norm, norm_star, mul_one] at h1
    nlinarith [q.1.2, norm_nonneg (q.1 : ℂ), norm_nonneg v]
  have he : (pt v : ST3.Sphere) = P181.toS ![v, 1] := by simp [P181.toS]; rfl
  have hn : (![v, 1] : P181.Vec) ≠ 0 := (P181.ne_zero_iff _).2 (Or.inr (by simp))
  change P181.act (chartMat q) (pt v) = _
  rw [he, P181.act_toS _ hn]
  have hm : chartMat q *ᵥ ![v, 1] =
      ![P601.rootPhase q.1 / (q.2 : ℂ) * v + q.1,
        star (q.1 : ℂ) * (P601.rootPhase q.1 / (q.2 : ℂ)) * v + 1] := by
    ext i; fin_cases i <;> simp [chartMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hm]
  have hd' : star (q.1 : ℂ) * (P601.rootPhase q.1 / (q.2 : ℂ)) * v + 1 ≠ 0 := by
    rwa [add_comm]
  unfold P181.toS
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (ite_eq_right hd').trans ?_
  change pt _ = pt _
  congr 1
  unfold S49.rootMap
  change _ = ((q.1 : ℂ) + P601.rootPhase q.1 * (v / q.2)) /
    (1 + star (q.1 : ℂ) * P601.rootPhase q.1 * (v / q.2))
  rw [inv_mul_eq_div]
  congr 1 <;> ring

/-- The same map as an automorphism of the disk. -/
theorem chart_aut (q : Chart) : ∃ g : DiskAut, ∀ v : ℂ, ‖v‖ ≤ 1 →
    autMap g v = rootMap q.1 (v / (q.2 : ℂ)) := by
  have hw : ‖((q.2 : ℂ))⁻¹‖ = 1 := by rw [norm_inv, q.2.2, inv_one]
  refine ⟨autM (P607.fromPoint q.1 q.1.2) (P625.rotation _ hw), fun v hv => ?_⟩
  rw [autM_map _ _ hv, P625.rotation_map, P607.fromPoint_map]
  congr 1
  rw [div_eq_inv_mul]

theorem chart_uniformization (q : Chart) :
    IsUniformization (chartHomeo q) (onSphere (P38.roundWindow 1)) (onSphere (P38.roundWindow 1)) := by
  obtain ⟨g, hg⟩ := chart_aut q
  have hp : ∀ v ∈ Metric.ball (0 : ℂ) 1, chartHomeo q (pt v) = pt (autMap g v) := fun v hv => by
    rw [chartHomeo_pt q (mem_ball_zero_iff.1 hv).le, hg v (mem_ball_zero_iff.1 hv).le]
  have hD : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; simp [mem_disk]
  have ho := P104.aut_onto g
  have hR := P38.isRegion_roundWindow (r := 1) one_pos
  refine ⟨hR, hR, ⟨?_, (chartHomeo q).injective.injOn, ?_⟩, (chartHomeo q).continuous.continuousOn, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨autMap g v, mem_ball_zero_iff.2 (autMap_lt g (mem_ball_zero_iff.1 hv)), (hp v hv).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨pt (autMap (autI g) v), ⟨_, mem_ball_zero_iff.2 (autMap_lt _ (mem_ball_zero_iff.1 hv)), rfl⟩, ?_⟩
    rw [hp _ (mem_ball_zero_iff.2 (autMap_lt _ (mem_ball_zero_iff.1 hv))),
      autMap_autI g (mem_ball_zero_iff.1 hv).le]
  · rintro z ⟨v, hv, he⟩ _
    obtain rfl : v = z := OnePoint.coe_injective he
    have hd : DifferentiableAt ℂ (autMap g) v :=
      ((conf_aut g).diff v (hD ▸ hv)).differentiableAt (by
        rw [hD]; exact Metric.isOpen_ball.mem_nhds hv)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu
    change value (chartHomeo q (pt u)) = _
    rw [hp u hu]; rfl

theorem mapCollection_dist {f g : ST3.Sphere ≃ₜ ST3.Sphere} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, dist (f x) (g x) ≤ δ) (Γ : LoopCollection) :
    dist (mapCollection f Γ) (mapCollection g Γ) ≤ δ := by
  have he : mapCollection g Γ = mapCollection (f.symm.trans g) (mapCollection f Γ) := by
    rw [← P38.mapCollection_trans]
    congr 1
    ext x; simp
  rw [he]
  refine P38.mapCollection_dist_le _ hδ (fun x => ?_) _
  simpa using h (f.symm x)

theorem continuous_carry (Γ : LoopCollection) :
    Continuous fun q : Chart => mapCollection (chartHomeo q) Γ := by
  rw [Metric.continuous_iff']
  intro q ε hε
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := q)
    (P := fun p (x : ST3.Sphere) => dist (chartHomeo p x) (chartHomeo q x) < ε / 2) (fun x _ => by
      have h1 : ContinuousAt (fun p : Chart × ST3.Sphere => chartHomeo p.1 p.2) (q, x) :=
        ContinuousAt.comp (f := fun p : Chart × ST3.Sphere => (chartMat p.1, p.2)) (x := (q, x))
          (P181.act_continuousAt (chartMat_det q) x)
          ((continuous_chartMat.comp continuous_fst).prodMk continuous_snd).continuousAt
      have h2 : ContinuousAt (fun p : Chart × ST3.Sphere => chartHomeo q p.2) (q, x) :=
        ((chartHomeo q).continuous.comp continuous_snd).continuousAt
      exact (h1.dist h2).eventually_lt continuousAt_const (by simpa using half_pos hε))
  filter_upwards [h] with p hp
  exact (mapCollection_dist (half_pos hε).le (fun x => (hp x (mem_univ x)).le) Γ).trans_lt
    (half_lt_self hε)

/-- The carried loops, jointly measurable in the chart and the collection. -/
def carry (p : Chart × LoopCollection) : LoopCollection := mapCollection (chartHomeo p.1) p.2

theorem measurable_carry : Measurable carry :=
  haveI := ST3.collection_secondCountable
  measurable_uncurry_of_continuous_of_measurable
    (u := fun q Γ => mapCollection (chartHomeo q) Γ) continuous_carry
    fun q => (ST3.mapCollection_continuous (chartHomeo q)).measurable

/-- The nested law does not see the chart. -/
theorem nest_carry (H : S43.NestedDisk) (q : Chart) :
    nest.map (fun Γ => carry (q, Γ)) = nest := by
  have hb := P38.roundWindow_boundedDisk (r := 1) one_pos
  have h0 : S43.IsNestedCLE4In (onSphere (P38.roundWindow 1)) nestP := P613.nest_spec H
  have h1 := H.2 _ _ hb hb (chartHomeo q) (chart_uniformization q) nestP h0
  exact congrArg (fun P : ProbabilityMeasure LoopCollection => (P : Measure LoopCollection))
    ((H.1 _ hb).unique h1 h0)

/-- The original loops, read through the chart. -/
theorem carry_loops (q : Chart) {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint)
    (hi : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk 1) :
    LoopsThrough (fun v => rootMap q.1 (v / (q.2 : ℂ))) IGBlueprint.D univ (carry (q, Γ)) Γ := by
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (chartHomeo q) Γ
  refine ⟨e.trans ⟨fun i => ⟨i, subset_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
    fun i => ⟨hs.1 i, hi i, ?_⟩⟩
  change (occurrenceLoop (e i)).trace = _
  rw [he, P38.loop_map_trace]
  apply image_congr
  intro x hx
  obtain ⟨v, hv, rfl⟩ := hi i hx
  exact chartHomeo_pt q (mem_ball_zero_iff.1 hv).le

end CriticalFK.P760
