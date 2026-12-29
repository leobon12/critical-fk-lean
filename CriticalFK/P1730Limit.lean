import CriticalFK.P1702Pieces
import CriticalFK.P1702Pin
import CriticalFK.P491CircleMap
import CriticalFK.P471Approach

/-! P1730: the rim of a positive cell below a root, as a simple loop which is parametrized by the boundary labels of its disk. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1730
open I01 S48 P654 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- A positive address below the root is a birth. -/
theorem positive_fresh {b : List ℕ} {i : ℕ} (hp : Φ.positive z (b ++ [i]) = true) : Φ.Fresh z (b ++ [i]) := by
  have e : Φ.positive z (b ++ [i]) = decide (S07.positiveJump (Φ.path z b) (bySize (Φ.path z b) i)) := by simp [FanSpace.positive]
  rw [e, decide_eq_true_iff] at hp
  obtain ⟨j, h1, h2⟩ := hp
  refine ⟨?_, fun h => absurd h (by simp)⟩
  rw [P660.rim_snoc]
  unfold Rim.child
  rw [h1]
  change (if 0 < S07.sideJump (Φ.path z b) j.2 j.1 then Rim.whole (b ++ [i]) else _).birth = _
  rw [ite_eq_left h2]; rfl

/-- The closure map of a piece is injective on the unit circle. -/
theorem map_injective {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ} (hn : (T.piece ω n).isSome) (hr : RegularDisk (T.disk (T.shift n ω))) :
    InjOn (T.map ω n) (sphere 0 1) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨-, -, -, hl, -⟩ := P485.piece_geometry h hc
  obtain ⟨hc0, -, hc2, hinj⟩ := P491.piece_jordan h hc
  have key : ∀ w ∈ sphere (0 : ℂ) 1, ∃ t ∈ Ico (0 : ℝ) 1, (T.disk (T.shift n ω)).label (if forward c then t else -t) = w := by
    intro w hw
    obtain ⟨t, ht, e⟩ := P485.label_surj' one_pos hr.2.1 (mem_sphere_zero_iff_norm.1 hr.1) (forward c) w hw
    rcases ht.2.lt_or_eq with h1 | rfl
    · exact ⟨t, ⟨ht.1, h1⟩, e⟩
    · refine ⟨0, ⟨le_rfl, one_pos⟩, ?_⟩
      rw [← e]
      have k1 := P660.label_shift (T.disk (T.shift n ω)) 0 1
      have k2 := P660.label_shift (T.disk (T.shift n ω)) 0 (-1)
      simp only [Int.cast_one, Int.cast_neg, zero_add] at k1 k2
      cases forward c
      · simp only [Bool.false_eq_true, ite_false, neg_zero]; exact k2.symm
      · simp only [ite_true]; exact k1.symm
  intro w hw w' hw' he
  obtain ⟨t, ht, rfl⟩ := key w hw
  obtain ⟨t', ht', rfl⟩ := key w' hw'
  have e1 := hl t ⟨ht.1, ht.2.le⟩
  have e2 := hl t' ⟨ht'.1, ht'.2.le⟩
  have e3 : c.image (t * c.perimeter) = c.image (t' * c.perimeter) := e1.symm.trans (Eq.trans he e2)
  have mem : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → t * c.perimeter ∈ Ico 0 c.perimeter := fun ht =>
    ⟨mul_nonneg ht.1 hc0.le, by have := mul_lt_mul_of_pos_right ht.2 hc0; rwa [one_mul] at this⟩
  rw [mul_right_cancel₀ hc0.ne' (hinj (mem ht) (mem ht') e3)]

/-- The chart of a positive cell is injective on the unit circle. -/
theorem view_injective (h : Geo Φ z) (hr : ∀ a, RegularDisk (T.disk (Φ.node z a))) {b : List ℕ} {i : ℕ}
    (hp : Φ.positive z (b ++ [i]) = true) : InjOn (Φ.view z (b ++ [i])) (sphere 0 1) := by
  have e : Φ.view z (b ++ [i]) = Φ.view z b ∘ T.map (Φ.node z b) (num Φ z b i) := by
    rw [FanSpace.view, viewFrom_append]; rfl
  have hin : MapsTo (T.map (Φ.node z b) (num Φ z b i)) (sphere 0 1) (ball 0 1) := by
    have h0 := P1701.traces_one h b i ((positive_snoc h b i).1 hp)
    have h1 := (hr b).2.2.2.2.2 (P485.sp (P485.step_loops (h.step b)) (.inl ⟨num Φ z b i, (positive_snoc h b i).1 hp⟩))
    rw [h0.2.2.1] at h1
    exact fun w hw => (image_subset_image_iff OnePoint.coe_injective).1 h1 ⟨w, hw, rfl⟩
  rw [e]
  exact (viewFrom_chart Φ z h.chart [] b).inj.comp (map_injective (h.step b) (h.some b i) (h.kid b i)) hin

section ready
variable {Y : Type} [MeasurableSpace Y] {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- The point of the rim of the cell at `a` with the label `θ`, counted from the root of the disk. -/
def rimAt (Φ : FanSpace T Z) (e : S08.SphereClosureMap) (z : Z) (a : List ℕ) (θ : ℝ) : ST3.Sphere :=
  S08.closureExtension e (Φ.view z a ((Φ.rooted z a).label θ))

theorem extension_continuous (e : S08.SphereClosureMap) : ContinuousOn (S08.closureExtension e) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine e.continuous.congr fun w => ?_
  change e w = S08.closureExtension e w.val
  unfold S08.closureExtension
  rw [dite_eq_left w.2]

theorem extension_injective {e : S08.SphereClosureMap} (he : Function.Injective e) : InjOn (S08.closureExtension e) (closedBall 0 1) := by
  intro w hw w' hw' h
  unfold S08.closureExtension at h
  rw [dite_eq_left hw, dite_eq_left hw'] at h
  exact congrArg Subtype.val (he h)

/-- **The rim as a loop**: any simple loop with this trace is the closed curve of the labels, here run through backwards. -/
theorem rim_loop (h : P1702.Ready Φ x q e y) (s : Bool) {b : List ℕ} {i : ℕ} (hp : Φ.positive ((q y).2.2 s) (b ++ [i]) = true)
    {l : ST3.Loop} (hl : l.IsSimple)
    (ht : l.trace = S08.closureExtension (e y s) '' (Φ.view ((q y).2.2 s) (b ++ [i]) '' sphere 0 1)) :
    Continuous (rimAt Φ (e y s) ((q y).2.2 s) (b ++ [i])) ∧ ∃ ζ : ST3.ParametrizedLoop, ST3.loopOf ζ = l ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ζ (t : ST3.LoopCircle) = rimAt Φ (e y s) ((q y).2.2 s) (b ++ [i]) (1 - t) := by
  set z := (q y).2.2 s
  set a := b ++ [i]
  have hG : Geo Φ z := P1701.geo_of (h.good s)
  have hd := h.regular s a
  have he : Function.Injective (e y s) := by
    have hw := h.seen.2.2.2.1
    cases s
    · exact hw.1
    · exact hw.2.1
  have hC := viewFrom_chart Φ z hG.chart [] a
  have hlab : ∀ θ, (Φ.rooted z a).label θ = (T.disk (Φ.node z a)).label (-Φ.marks z a 0 + θ) := fun θ => by
    unfold FanSpace.rooted
    rw [ite_eq_left (positive_fresh hp), P1702.turn_label hd]
  have hmem : ∀ θ, (Φ.rooted z a).label θ ∈ sphere (0 : ℂ) 1 := fun θ => by
    rw [hlab]; exact mem_sphere_zero_iff_norm.2 (P660.label_norm hd _)
  have hroot : RegularDisk (Φ.rooted z a) := by
    unfold FanSpace.rooted
    rw [ite_eq_left (positive_fresh hp)]
    exact P495.rerootDisk_regular hd _
  have hcont : Continuous (rimAt Φ (e y s) z a) :=
    (extension_continuous _).comp_continuous (hC.cont.comp_continuous (P660.label_continuous hroot)
      fun θ => sphere_subset_closedBall (hmem θ)) fun θ => hC.closed (sphere_subset_closedBall (hmem θ))
  refine ⟨hcont, ?_⟩
  have hper : ∀ θ, rimAt Φ (e y s) z a (θ + 1) = rimAt Φ (e y s) z a θ := fun θ => by
    have := P660.label_shift (Φ.rooted z a) θ 1
    rw [Int.cast_one] at this
    unfold rimAt; rw [this]
  let f : ℝ → ST3.Sphere := fun t => rimAt Φ (e y s) z a (1 - t)
  have hends : f 0 = f 1 := by
    change rimAt Φ (e y s) z a (1 - 0) = rimAt Φ (e y s) z a (1 - 1)
    rw [sub_zero, sub_self, ← hper 0, zero_add]
  have hfc : Continuous f := hcont.comp (continuous_const.sub continuous_id)
  have hinj0 : ∀ θ ∈ Ico (0 : ℝ) 1, ∀ θ' ∈ Ico (0 : ℝ) 1, rimAt Φ (e y s) z a θ = rimAt Φ (e y s) z a θ' → θ = θ' := by
    intro θ hθ θ' hθ' hh
    have h1 := extension_injective he (hC.closed (sphere_subset_closedBall (hmem θ))) (hC.closed (sphere_subset_closedBall (hmem θ'))) hh
    have h2 := view_injective hG (h.regular s) hp (hmem θ) (hmem θ') h1
    exact P471.label_injective one_pos hroot.2.1 (mem_sphere_zero_iff_norm.1 hroot.1) hθ hθ' h2
  have hinj : InjOn f (Ico 0 1) := by
    have key : ∀ t ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ico (0 : ℝ) 1, f t = rimAt Φ (e y s) z a θ ∧ (t = 0 ∧ θ = 0 ∨ 0 < t ∧ θ = 1 - t) := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | h1
      · exact ⟨0, ⟨le_rfl, one_pos⟩, by change rimAt Φ (e y s) z a (1 - 0) = _; rw [sub_zero, ← hper 0, zero_add], .inl ⟨rfl, rfl⟩⟩
      · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith⟩, rfl, .inr ⟨h1, rfl⟩⟩
    intro t ht t' ht' hh
    obtain ⟨θ, h1, h2, h3⟩ := key t ht
    obtain ⟨θ', h1', h2', h3'⟩ := key t' ht'
    have h4 := hinj0 θ h1 θ' h1' (h2.symm.trans (hh.trans h2'))
    rcases h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h3' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> linarith [ht.2, ht'.2]
  let ζ : ST3.ParametrizedLoop := ⟨P491.circleMap f, P491.circleMap_continuous hends hfc.continuousOn⟩
  refine ⟨ζ, ?_, fun t ht => P491.circleMap_apply hends ht⟩
  refine P209.loop_eq_of_trace_eq ⟨ζ, rfl, P491.circleMap_injective hinj⟩ hl ?_
  rw [ST3.trace_loopOf, ht]
  change range (P491.circleMap f) = _
  rw [P491.circleMap_range hends]
  ext w; constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, ⟨_, hmem _, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨t, h1, h2⟩ := P660.label_onto hroot (mem_sphere_zero_iff_norm.1 hv)
    refine ⟨1 - t, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
    change S08.closureExtension (e y s) (Φ.view z a ((Φ.rooted z a).label (1 - (1 - t)))) = _
    rw [sub_sub_cancel, h2]

end ready
end CriticalFK.P1730
#print axioms CriticalFK.P1730.rim_loop
