import CriticalFK.P466GdMk
import CriticalFK.P466Param
import IGBlueprint.Lib.N37_3Uniq
import InteractingSLE.Spec.Sec7.CounterflowProbDilation

/-!
# The rest of the exploration is the exploration of the rest: one sample
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P466
open S44 S07 S05
open P110 (Mo Mi)
open P106 (Gen)
open IGBlueprint.Lib.N29_8Fin (Run runPath hcurve ck kp)

/-- **Capacity**: two generated paths, one a dilation of the other up to a change of time. -/
theorem time_linear {g g' : Geometry} (hg : Gen g) (hg' : Gen g') {ρ : ℝ} (hρ : 0 < ρ) {φ : ℝ≥0 → ℝ≥0} {t : ℝ≥0}
    (h : (fun r => (ρ : ℂ) * g.full r) '' Icc 0 t = g'.full '' Icc 0 (φ t)) : φ t = (ρ ^ 2).toNNReal * t := by
  set c : ℝ≥0 := ((ρ ^ 2)⁻¹).toNNReal with hc
  have h0 : 0 < (ρ ^ 2)⁻¹ := by positivity
  have hc0 : c ≠ 0 := (Real.toNNReal_pos.2 h0).ne'
  have hcv : (c : ℝ) = (ρ ^ 2)⁻¹ := Real.coe_toNNReal _ h0.le
  have hsq : (Real.sqrt (c : ℝ))⁻¹ = ρ := by rw [hcv, Real.sqrt_inv, inv_inv, Real.sqrt_sq hρ.le]
  have hd := hg.gen.dilate hc0
  have ht : (⊤ : ℝ≥0∞) / c = ⊤ := ENNReal.top_div_coe
  rw [ht, hsq] at hd
  have hr : ∀ r : ℝ≥0, c * ((ρ ^ 2).toNNReal * r) = r := fun r => by
    rw [← mul_assoc, hc, ← Real.toNNReal_mul h0.le, inv_mul_cancel₀ (by positivity), Real.toNNReal_one, one_mul]
  have e : (fun r => (ρ : ℂ) * g.full (c * r)) '' Icc 0 ((ρ ^ 2).toNNReal * t) = g'.full '' Icc 0 (φ t) := by
    rw [← h]
    ext z; constructor
    · rintro ⟨r, hr', rfl⟩
      refine ⟨c * r, ⟨zero_le, ?_⟩, rfl⟩
      calc c * r ≤ c * ((ρ ^ 2).toNNReal * t) := by gcongr; exact hr'.2
        _ = t := hr t
    · rintro ⟨r, hr', rfl⟩
      refine ⟨(ρ ^ 2).toNNReal * r, ⟨zero_le, by gcongr; exact hr'.2⟩, ?_⟩
      show (ρ : ℂ) * g.full (c * ((ρ ^ 2).toNNReal * r)) = _
      rw [hr]
  let A : Stage := ⟨⟨InteractingSLE.Sec7.Dilation.dilPath c g.driver, fun _ _ _ => 0, ⊤⟩, fun r => (ρ : ℂ) * g.full (c * r)⟩
  let B : Stage := ⟨⟨g'.driver, fun _ _ _ => 0, ⊤⟩, g'.full⟩
  have c1 : Continuous A.W := continuous_const.mul (hg.cont.comp (continuous_const.mul continuous_id))
  have z1 : A.W 0 = 0 := by
    show (Real.sqrt (c : ℝ))⁻¹ * g.driver (c * 0) = 0
    rw [mul_zero, hg.zero, mul_zero]
  have h1 := Lib.N37_3Ed.hull_eq_of_image (a := A) (b := B) (continuous_const.mul (hg.tame.1.comp (continuous_const.mul continuous_id)))
    (hd.2.2 _ ENNReal.coe_lt_top) (hg'.gen.2.2 _ ENNReal.coe_lt_top) e
  exact (Lib.N37_3Ed.time_eq_of_hull (a := A) (b := B) c1 hg'.cont z1 hg'.zero h1).symm

/-- The points of a run. -/
theorem run_points {I : Set ℝ} {Z : ℝ → ℂ} (h : Run I Z) : range (runPath I Z).η = insert 0 (Z '' I) ∧
    Tendsto (runPath I Z).η atTop (Bornology.cobounded ℂ) := by
  constructor
  · ext z; constructor
    · rintro ⟨u, rfl⟩
      rcases (zero_le (a := u)).eq_or_lt with e | e
      · rw [← e, Lib.N29_8Fin.run_zero]; exact mem_insert _ _
      · rw [Lib.N29_8Fin.run_eq e]; exact mem_insert_of_mem _ ⟨_, Lib.N29_8Fin.kp_mem h e, rfl⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, Lib.N29_8Fin.run_zero⟩
      · exact ⟨_, Lib.N29_8Fin.run_ck h ht⟩
  · refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun M => ?_)
    obtain ⟨s, hs, hM⟩ := h.far M
    filter_upwards [eventually_gt_atTop (ck I Z s).toNNReal, eventually_gt_atTop 0] with u hu h0
    rw [Lib.N29_8Fin.run_eq h0]
    refine (hM _ (Lib.N29_8Fin.kp_mem h h0) (not_lt.1 fun k => ?_)).le
    rw [Lib.N29_8Fin.kp_lt h h0 hs] at k
    exact absurd ((Real.toNNReal_lt_iff_lt_coe (Lib.N29_8Fin.ck_pos h hs).le).1 hu) (not_lt.2 k.le)

/-- What is needed from the field of the rest: `Sam`, and the trunk is a simple chord. -/
structure Sam' (c : ℝ) (x y : ℂ) (J : Fld dWin) (g : Geometry) : Prop extends Sam c x y J g where
  simple : (line (chordField c x y J)).Simple
  chord : halfChord (line (chordField c x y J))
  far : Tendsto (fun u => pt (trunkAt (chordField c x y J) u)) atTop (𝓝 pole)

/-- **The match.** -/
theorem continues_of {c : ℝ} {x y : ℂ} {J : Fld dWin} {s : ℝ≥0} (S : Sam c x y J (geo c x y J)) (h1 : ¬ InTour (geo c x y J) s)
    (h2 : ¬ StartsTour (geo c x y J) s)
    {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {κ : ℝ≥0 → ℝ≥0} (P : Par (chordField c x y J) W η κ) {T : ℝ≥0} (hT : κ T = (geo c x y J).clock s)
    {g₁ : Geometry} {ρ : ℝ} (L : Lft x y (geo c x y J) s g₁ ρ) :
    let p := restTip x y (geo c x y J) s; let q := restEnd x y (geo c x y J) s
    let J' := pullAdd dWin (restChart x y (geo c x y J) s) (fun _ => 0) J
    Sam' c p q J' (geo c p q J') →
    hcurve (runPath (Ioi (T : ℝ)) (fun r => zt (geo c x y J) s g₁ ρ (κ r.toNNReal - κ T))) = line (chordField c p q J') →
    (∀ V k, Loo p q (chordField c p q J') V k ↔
      Inner (restChart x y (geo c x y J) s) (targetComponent (geometricMarks x y) (geo c x y J) s) (Loo x y (chordField c x y J)) V k) →
    Continues c J x y (geo c x y J) s (restChart x y (geo c x y J) s) p q := by
  intro p q J' S' e hL
  set g := geo c x y J with hg
  have hr := rest_marks S.hd S.gen s
  have R := S.rest_lft L h1 h2
  have G := gd_of S L h1 h2 P hT (m := fun _ => 0) (fun _ _ => rfl)
  obtain ⟨k1, k2, k3, k4, k5⟩ := zt_spec S L h1 h2
  obtain ⟨r1, r2⟩ := run_points G.run
  have r3 : range (runPath (Ioi (T : ℝ)) (fun r => zt g s g₁ ρ (κ r.toNNReal - κ T))).η = range (zt g s g₁ ρ) := by
    rw [r1]
    ext z; constructor
    · rintro (rfl | ⟨t, -, rfl⟩)
      · exact ⟨0, k3⟩
      · exact mem_range_self _
    · rintro ⟨u, rfl⟩
      rcases (zero_le (a := u)).eq_or_lt with e0 | e0
      · rw [← e0, k3]; exact mem_insert _ _
      · obtain ⟨t, ht⟩ := P.onto (κ T + u)
        refine mem_insert_of_mem _ ⟨t, ?_, by simp only [Real.toNNReal_coe, ht, add_tsub_cancel_left]⟩
        have : κ T < κ t := by rw [ht]; exact lt_add_of_pos_right _ e0
        exact NNReal.coe_lt_coe.2 (P.mono.lt_iff_lt.1 this)
  have r4 : range (zt g s g₁ ρ) = range (trunkAt (chordField c p q J')) := by
    rw [← r3, ← trunk_trace S'.simple S'.chord, ← e]
    exact (ray_trace (Lib.N29_8Fin.run_valid G.run).1 r2).symm
  have hf : Tendsto (trunkAt (chordField c p q J')) atTop (Bornology.cobounded ℂ) := by
    have : Tendsto (trunkAt (chordField c p q J')) atTop (comap pt (𝓝 pole)) := tendsto_comap_iff.2 S'.far
    rwa [comap_pole] at this
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := same_range k1 k2 S'.cont S'.inj (by rw [k3, S'.zero]) hf r4
  have W1 : Walk (lft x y g s g₁ ρ) (Rest.tk g.clock s (lft x y g s g₁ ρ)) (Rest.ck g.clock s) (fun a b => ∃ j, g.excursion j = some (s + a, s + b))
      (Loo p q (chordField c p q J')) := by
    have : Loo p q (chordField c p q J') = Inner (restChart x y g s) (targetComponent (geometricMarks x y) g s) (Loo x y (chordField c x y J)) := by
      funext V k; exact propext (hL V k)
    rw [this]; exact R.walk
  have W2 := S'.toSam.walk
  have hK : ∀ U : ℝ≥0, Track (Rest.tk g.clock s (lft x y g s g₁ ρ)) (tr c p q J') ψ U := fun U => by
    refine ⟨p1.strictMonoOn _, ?_, fun u _ => ?_⟩
    · ext v; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨zero_le, p1.monotone hu.2⟩
      · intro hv
        obtain ⟨u, rfl⟩ := p3 v
        exact ⟨u, ⟨zero_le, p1.le_iff_le.1 hv.2⟩, rfl⟩
    · rw [tk_eq, ← p5 u]; rfl
  have hr0 := hr.1
  have key : ∀ t : ℝ≥0, parentTrace (geometricMarks p q) (geo c p q J') ((ρ ^ 2).toNNReal * t) = lft x y g s g₁ ρ t ∧
      (InTour g (s + t) ↔ InTour (geo c p q J') ((ρ ^ 2).toNNReal * t)) := fun t => by
    obtain ⟨φ, q1, q2, q3, q4⟩ := walk_match W1 W2 (hK (Rest.ck g.clock s t)) (s := t) le_rfl
    have him : φ '' Icc 0 t = Icc 0 (φ t) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨r, hr, rfl⟩; exact ⟨zero_le, q2.monotoneOn hr ⟨zero_le, le_rfl⟩ hr.2⟩
      · have := intermediate_value_Icc (zero_le : 0 ≤ t) q1
        rwa [q3] at this
    have e1 : ∀ r ≤ t, (geo c p q J').full (φ r) = ρ * g₁.full r := fun r hr' => by
      have h3 := (q4 r hr').1
      refine mo_inj_iff hr0 (S'.gen.tame.2 _) (L.im0 r) ?_
      exact (P112.trace_eq (d := geometricMarks p q) hr0 S'.gen.tame (φ r)).symm.trans h3
    have e2 : φ t = (ρ ^ 2).toNNReal * t := by
      refine time_linear L.gen S'.gen L.pos ?_
      rw [← him, image_image]
      exact image_congr fun r hr' => (e1 r hr'.2).symm
    obtain ⟨n1, n2⟩ := q4 t le_rfl
    rw [e2] at n1 n2
    refine ⟨n1, ?_⟩
    constructor
    · rintro ⟨j, a, b, hj, hI⟩
      have hs : s < a := R.after (E := fun a b => ∃ j, g.excursion j = some (a, b)) ⟨j, hj⟩
        (lt_of_le_of_ne le_self_add fun e0 => h1 ⟨j, a, b, hj, by rw [e0]; exact hI⟩ : s < s + t) hI.2.le
      obtain ⟨a, rfl⟩ := exists_add_of_le hs.le
      obtain ⟨b, rfl⟩ := exists_add_of_le (le_self_add.trans hI.2.le : s ≤ b)
      obtain ⟨a', b', ⟨j', hj'⟩, hI'⟩ := n2.1 ⟨a, b, ⟨j, hj⟩, lt_of_add_lt_add_left hI.1, lt_of_add_lt_add_left hI.2⟩
      exact ⟨j', a', b', hj', hI'⟩
    · rintro ⟨j, a, b, hj, hI⟩
      obtain ⟨a', b', ⟨j', hj'⟩, hI'⟩ := n2.2 ⟨a, b, ⟨j, hj⟩, hI⟩
      exact ⟨j', _, _, hj', by gcongr; exact hI'.1, by gcongr; exact hI'.2⟩
  refine ⟨hr0, hr.2.1, (ρ ^ 2).toNNReal, Real.toNNReal_pos.2 (by have := L.pos; positivity), fun t => ?_, fun t => (key t).2⟩
  rw [(key t).1]
  exact (L.disk t).symm

end CriticalFK.P466
