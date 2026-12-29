import CriticalFK.P1817Dual
import CriticalFK.P705Bit
import CriticalFK.P263Tours

/-! P1817: the dual finite maps have the same limit, and the first mark changes its colour. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1817
open I01 ST3 S09 P539 P705

/-- All comparisons of one sequence of maps with a marked sphere, in one placement. -/
structure Seen (z : ℕ → PalmSample) (S : SphereMarked) (H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere) : Prop where
  pos : ∀ j, PositivePlacement (markOf (z j)).1 (H j)
  mesh : placedFlagMesh (fun j => (markOf (z j)).1) H
  area : FiniteWeakly (fun j => placedArea (markOf (z j)).1 (H j)) (S.1.1.1.2 : Measure ST1.Sphere)
  loops : FullLoopComparison (fun j => (markOf (z j)).1) S.1 H
  marks : ∀ k : Fin 3, Tendsto (fun j => H j ((z j).2.1.1.2.val k)) atTop (𝓝 (S.1.2 k))
  unif : TendstoUniformly (fun j w =>
      ST4.uniformization (ST1.representative (z j).2.1.1.1).1 (z j).2.1.1.2 ((H j).symm w))
      (S16.prescribedNormalization S.1.2) atTop
  central : ∃ η : ℕ → ParametrizedLoop, (∀ j, Runs (z j) (H j) (η j)) ∧ Tendsto (fun j => dLoop (loopOf (η j)) S.2.1) atTop (𝓝 0)

variable {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

theorem Seen.normal (h : Seen z S H) : Normalizes z S := ⟨H, h.pos, h.mesh, h.area, h.loops, h.marks, h.unif⟩

theorem Seen.near (h : Seen z S H) : CentralNear z S := by
  obtain ⟨η, h1, h2⟩ := h.central
  exact ⟨H, η, h1, h2, h.unif⟩

/-- The mirror of one sample. -/
def mir (z : PalmSample) := mirror z.2.1.1.1

/-- The placement of the dual map. -/
def place (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) : Source (markOf (dual z)).1 ≃ₜ ST3.Sphere :=
  (mir z).conf.symm.trans H

/-- The small change of the sphere which carries the loops to the loops of the dual map. -/
def shift' (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) : ST3.Sphere ≃ₜ ST3.Sphere :=
  H.symm.trans ((mir z).bend.trans (place z H))

theorem place_conf (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (p : Source (markOf z).1) :
    place z H ((mir z).conf p) = H p := congrArg H ((mir z).conf.symm_apply_apply p)

theorem shift_apply (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (p : Source (markOf z).1) :
    shift' z H (H p) = H ((mir z).conf.symm ((mir z).bend p)) :=
  congrArg (fun p => H ((mir z).conf.symm ((mir z).bend p))) (H.symm_apply_apply p)

theorem shift_near (hm : placedFlagMesh (fun j => (markOf (z j)).1) H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p, dist (H j ((mir (z j)).conf.symm ((mir (z j)).bend p))) (H j p) < ε := by
  filter_upwards [hm ε hε] with j hj p
  obtain ⟨t, a, b, h1, h2⟩ := (mir (z j)).same_flag p
  rw [h2, h1]
  exact hj t b a

theorem shift_dist (hm : placedFlagMesh (fun j => (markOf (z j)).1) H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ w, dist (shift' (z j) (H j) w) w < ε := by
  filter_upwards [shift_near hm hε] with j hj w
  obtain ⟨p, rfl⟩ := (H j).surjective w
  rw [shift_apply]; exact hj p

/-- A loop which is moved a little. -/
def bent (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (η : ParametrizedLoop) : ParametrizedLoop :=
  (⟨shift' z H, (shift' z H).continuous⟩ : C(ST3.Sphere, ST3.Sphere)).comp η

theorem bent_spec {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {η : ParametrizedLoop} {i : SourceLoop (markOf z).1}
    (h : Function.Injective η ∧ range η = H '' ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val
      (ST1.representative (markOf z).1.2.1).2 i) :
    Function.Injective (bent z H η) ∧ range (bent z H η) = place z H '' ST1.interfaceTrace
      (ST1.representative (markOf (dual z)).1.2.1).1.val (ST1.representative (markOf (dual z)).1.2.1).2 ((mir z).loops i) := by
  refine ⟨(shift' z H).injective.comp h.1, ?_⟩
  have h1 : range (bent z H η) = shift' z H '' range η := range_comp (shift' z H) η
  refine h1.trans ((congrArg (fun T => shift' z H '' T) h.2).trans ?_)
  refine Eq.trans ?_ (congrArg (fun T => place z H '' T) ((mir z).trace i))
  exact (image_image _ _ _).trans ((image_congr fun p _ => shift_apply z H p).trans
    (image_image (place z H) (mir z).bend (ST1.interfaceTrace (ST1.representative z.2.1.1.1).1.val (ST1.representative z.2.1.1.1).2 i)).symm)

/-- The loop of the map which belongs to a loop of the dual map. -/
def old (z : PalmSample) (i : SourceLoop (markOf (dual z)).1) : SourceLoop (markOf z).1 := (mir z).loops.symm i

theorem old_back (z : PalmSample) (i : SourceLoop (markOf (dual z)).1) : (mir z).loops (old z i) = i :=
  Equiv.apply_symm_apply (mir z).loops i

theorem old_bent {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {η : ParametrizedLoop} (i : SourceLoop (markOf (dual z)).1)
    (h : Function.Injective η ∧ range η = H '' ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val
      (ST1.representative (markOf z).1.2.1).2 (old z i)) :
    Function.Injective (bent z H η) ∧ range (bent z H η) = place z H '' ST1.interfaceTrace
      (ST1.representative (markOf (dual z)).1.2.1).1.val (ST1.representative (markOf (dual z)).1.2.1).2 i :=
  ⟨(bent_spec h).1, (bent_spec h).2.trans (congrArg (fun L => place z H '' ST1.interfaceTrace
    (ST1.representative (markOf (dual z)).1.2.1).1.val (ST1.representative (markOf (dual z)).1.2.1).2 L) (old_back z i))⟩

theorem old_blue (z : PalmSample) (i : SourceLoop (markOf (dual z)).1) :
    S03.bluePerimeter (ST1.representative (markOf (dual z)).1.2.1) i = S03.redPerimeter (ST1.representative (markOf z).1.2.1) (old z i) :=
  (congrArg (S03.bluePerimeter _) (old_back z i)).symm.trans ((mir z).blue (old z i))

theorem old_red (z : PalmSample) (i : SourceLoop (markOf (dual z)).1) :
    S03.redPerimeter (ST1.representative (markOf (dual z)).1.2.1) i = S03.bluePerimeter (ST1.representative (markOf z).1.2.1) (old z i) :=
  (congrArg (S03.redPerimeter _) (old_back z i)).symm.trans ((mir z).red (old z i))

theorem bent_near {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w, dist (shift' z H w) w < ε) (η : ParametrizedLoop) : dLoop (loopOf (bent z H η)) (loopOf η) ≤ ε :=
  P263.dLoop_le_of_near _ _ ε hε fun t => (h (η t)).le

theorem positive_dual {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} (h : PositivePlacement (markOf z).1 H) :
    PositivePlacement (markOf (dual z)).1 (place z H) := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨(mir z).conf.symm.trans f, (mir z).back.uniformization h1, ?_⟩
  exact h2.comp (ContinuousMap.Homotopic.refl ⟨(mir z).conf.symm, (mir z).conf.symm.continuous⟩)

theorem area_dual (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) :
    placedArea (markOf (dual z)).1 (place z H) = placedArea (markOf z).1 H := by
  have h1 : placedArea (markOf (dual z)).1 (place z H) = ((ST1.area (ST1.representative z.2.1.1.1).1.val).map (mir z).conf).map (place z H) :=
    congrArg (fun μ => Measure.map (place z H) μ) (mir z).area.symm
  refine h1.trans ((Measure.map_map (place z H).continuous.measurable (mir z).conf.continuous.measurable).trans ?_)
  exact congrArg (fun f => Measure.map f (ST1.area (ST1.representative z.2.1.1.1).1.val)) (funext (place_conf z H))

theorem loops_dual (hm : placedFlagMesh (fun j => (markOf (z j)).1) H) (h : FullLoopComparison (fun j => (markOf (z j)).1) S.1 H) :
    FullLoopComparison (fun j => (markOf (dual (z j))).1) S.1 fun j => place (z j) (H j) := by
  obtain ⟨η, h1, h2⟩ := h
  refine ⟨fun j i => bent (z j) (H j) (η j (old (z j) i)), fun j i => old_bent i (h1 j (old (z j) i)), fun ε hε => ?_⟩
  filter_upwards [h2 (ε / 3) (by positivity), shift_dist hm (show 0 < ε / 3 by positivity)] with j ⟨A, B, e, h3, h4, h5⟩ h6
  have near := bent_near (by positivity) h6
  let g : SourceLoop (markOf (P1817.dual (z j))).1 ≃ SourceLoop (markOf (z j)).1 := (mir (z j)).loops.symm
  refine ⟨old (z j) ⁻¹' A, B, (g.subtypeEquiv fun _ => Iff.rfl).trans e, fun i => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · obtain ⟨h7, h8, h9⟩ := h3 ⟨old (z j) i.val, i.property⟩
    refine ⟨?_, ?_, ?_⟩
    · refine (dLoop_properties.2.2.1 _ _ _).trans_lt ((add_lt_add_of_le_of_lt (near _) h7).trans ?_); linarith
    · refine lt_of_eq_of_lt (congrArg (fun b : ℕ => |(b : ℝ) / S03.B (markOf (z j)).1.1 - _|) (old_blue (z j) i.val)) (h9.trans ?_)
      linarith
    · refine lt_of_eq_of_lt (congrArg (fun b : ℕ => |(b : ℝ) / S03.B (markOf (z j)).1.1 - _|) (old_red (z j) i.val)) (h8.trans ?_)
      linarith
  · have h7 := (abs_le.1 (diameter_lipschitz (loopOf (bent (z j) (H j) (η j (old (z j) i)))) (loopOf (η j (old (z j) i))))).2
    have h8 := h4 _ hi
    have h9 := near (η j (old (z j) i))
    linarith
  · exact (h5 k hk).trans (by linarith)

theorem unif_dual (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (w : ST3.Sphere) :
    ST4.uniformization (ST1.representative (dual z).2.1.1.1).1 (dual z).2.1.1.2 ((place z H).symm w) =
      ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 (H.symm w) :=
  (mir z).uniform z.2.1.1.2 (H.symm w)

/-- **The dual maps have the same limit.** -/
theorem Seen.dual (h : Seen z S H) : Seen (fun j => dual (z j)) S fun j => place (z j) (H j) where
  pos j := positive_dual (h.pos j)
  mesh := by
    intro ε hε
    filter_upwards [h.mesh ε hε] with j hj t p q
    exact hj ((mir (z j)).Q.symm t) (turn p) (turn q)
  area := by
    have : (fun j => placedArea (markOf (P1817.dual (z j))).1 (place (z j) (H j))) = fun j => placedArea (markOf (z j)).1 (H j) :=
      funext fun j => area_dual (z j) (H j)
    rw [this]; exact h.area
  loops := loops_dual h.mesh h.loops
  marks k := (h.marks k).congr fun j => (place_conf (z j) (H j) _).symm
  unif := by
    have : (fun j w => ST4.uniformization (ST1.representative (P1817.dual (z j)).2.1.1.1).1 (P1817.dual (z j)).2.1.1.2 ((place (z j) (H j)).symm w)) =
        fun j w => ST4.uniformization (ST1.representative (z j).2.1.1.1).1 (z j).2.1.1.2 ((H j).symm w) :=
      funext fun j => funext fun w => unif_dual (z j) (H j) w
    rw [this]; exact h.unif
  central := by
    obtain ⟨η, h1, h2⟩ := h.central
    refine ⟨fun j => bent (z j) (H j) (η j), fun j => ?_, ?_⟩
    · have h3 := bent_spec (h1 j)
      refine ⟨h3.1, h3.2.trans ?_⟩
      exact congrArg (fun L => place (z j) (H j) '' ST1.interfaceTrace (ST1.representative (dualClass (z j).2.1.1.1)).1.val
        (ST1.representative (dualClass (z j).2.1.1.1)).2 L) (dual_loop (z j)).symm
    · rw [Metric.tendsto_nhds] at h2 ⊢
      intro ε hε
      filter_upwards [h2 (ε / 2) (half_pos hε), shift_dist h.mesh (half_pos hε)] with j h3 h4
      have h5 := bent_near (half_pos hε).le h4 (η j)
      have h6 : (0 : ℝ) ≤ dLoop (loopOf (bent (z j) (H j) (η j))) S.2.1 := (dist_nonneg : (0 : ℝ) ≤ dist (loopOf _) S.2.1)
      rw [Real.dist_eq, sub_zero] at h3 ⊢
      rw [abs_of_nonneg h6]
      have h7 := dLoop_properties.2.2.1 (loopOf (bent (z j) (H j) (η j))) (loopOf (η j)) S.2.1
      linarith [(abs_lt.1 h3).2]

end CriticalFK.P1817
