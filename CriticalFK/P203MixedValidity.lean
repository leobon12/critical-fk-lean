import CriticalFK.P203MixedDisk

/-! Both boundary phases used in the joint disk limit have the prescribed
wall parity. Validity is transferred along the measurable graph embedding,
so no measurability of an uncountable geometric predicate is presumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

theorem signedDiskSystem_valid_height {U : Window} (hU : Bornology.IsBounded (points U))
    (p : Bool) (m : ℤ) (hm : (m + 1) % 2 = if p then 0 else 1) {h : Fld U}
    (hh : ∀ s, ActiveNode U (integerHeight m) h s →
      RootLabelSteps (nodeState U (integerHeight m) h s).1
        (nodeState U (integerHeight m) h s).2
        (restrictField (nodeState U (integerHeight m) h s).1 h))
    (hg : NestingGeometry U (integerHeight m) h)
    (hj : ∀ s : ActiveIndex U (integerHeight m) h,
      (nestingLoopReader U (integerHeight m) h s).IsSimple ∧
      (nestingLoopReader U (integerHeight m) h s).trace =
        frontier (onSphere (nodeState U (integerHeight m) h s).1)) :
    ValidSystem p (signedDiskSystem U (integerHeight m) h) := by
  let c := integerHeight m
  change ValidSystem p (signedDiskSystem U c h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨s, hn, ha, rfl⟩ := (occurs_signedDiskSystem U c h W).1 hW
    refine ⟨nodeWall_valid hU s hn ha (hj ⟨s, hn, ha⟩).1 (hj ⟨s, hn, ha⟩).2,
      ?_, nodeWall_level_bounds U c h s hn⟩
    change (nodeWall U c h s).level % 2 = _
    rw [nodeWall_parity hh s hn ha]
    exact hm
  · intro n m W V hn hm he
    obtain ⟨s, hsn, hs, ha, rfl⟩ := (signedDiskSystem_slot U c h n W).1 hn
    obtain ⟨t, htm, ht, hb, rfl⟩ := (signedDiskSystem_slot U c h m V).1 hm
    have hst := nodeWall_loop_injective hg (fun s => (hj s).2)
      (a₁ := ⟨s, hs, ha⟩) (a₂ := ⟨t, ht, hb⟩) he
    exact hsn.symm.trans ((congrArg Encodable.encode (congrArg Subtype.val hst)).trans htm)
  · intro ε hε
    have hf := (hg.1 (ε / 2) (by positivity)).image
      (fun s : ActiveIndex U c h => Encodable.encode s.val)
    apply hf.subset
    rintro n ⟨W, hn, hd⟩
    obtain ⟨s, he, hs, ha, rfl⟩ := (signedDiskSystem_slot U c h n W).1 hn
    refine ⟨⟨s, hs, ha⟩, ?_, he⟩
    have ht := (hj ⟨s, hs, ha⟩).2
    rw [nodeWall_loop U c h s hs, ST3.Loop.diameter, ht] at hd
    change ε / 2 < _
    linarith
  · intro W V hW hV hne
    obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c h W).1 hW
    obtain ⟨t, ht, hb, rfl⟩ := (occurs_signedDiskSystem U c h V).1 hV
    have hst : (⟨s, hs, ha⟩ : ActiveIndex U c h) ≠ ⟨t, ht, hb⟩ := by
      intro he
      exact hne (congrArg (fun q : ActiveIndex U c h => (nodeWall U c h q).loop) he)
    rw [nodeWall_loop U c h s hs, nodeWall_loop U c h t ht,
      (hj ⟨s, hs, ha⟩).2, (hj ⟨t, ht, hb⟩).2]
    exact hg.2 hst


theorem ae_signedDiskSystem_valid_height (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (p : Bool) (m : ℤ)
    (hm : (m + 1) % 2 = if p then 0 else 1) :
    ∀ᵐ h ∂gffLaw U (fun _ => integerHeight m),
      ValidSystem p (signedDiskSystem U (integerHeight m) h) := by
  filter_upwards [ae_node_labelSteps hF.1 hU (integerHeight m),
    s43_ae_nestingGeometry hF hU (integerHeight m),
    s43_ae_node_jordanTrace hF hU (integerHeight m)] with h hh hg hj
  exact signedDiskSystem_valid_height hU.2 p m hm hh hg (fun s => (hj s).reader_spec)

theorem ae_signedDiskSystem_valid_phase (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (p e : Bool) :
    ∀ᵐ h ∂gffLaw U (fun _ => diskBoundary p e),
      ValidSystem p (signedDiskSystem U (diskBoundary p e) h) := by
  apply ae_signedDiskSystem_valid_height hF hU p
  cases p <;> cases e <;> norm_num

theorem signedDiskSample_embedding (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    MeasurableEmbedding (signedDiskSample U c) := by
  let : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
  let := P206.wall_standardBorel
  exact (measurable_signedDiskSample hF hU c).measurableEmbedding
    (fun x y h => congrArg Prod.fst h)

theorem mixedDiskSamples_valid (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    ∀ᵐ x ∂mixedDiskSamples p R, ValidSystem p x.2 := by
  have he (e : Bool) : ∀ᵐ x ∂(gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e)), ValidSystem p x.2 :=
    (signedDiskSample_embedding hF (fieldBall_boundedDisk R).2 _).ae_map_iff.2
      (ae_signedDiskSystem_valid_phase hF (fieldBall_boundedDisk R) p e)
  exact ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (he false) _, Measure.ae_smul_measure (he true) _⟩

theorem ae_signedDiskSystem_avoids_pole (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ W, Occurs (signedDiskSystem U c h) W →
      pole ∉ W.loop.trace := by
  filter_upwards [s43_ae_node_jordanTrace hF hU c] with h hj
  intro W hW
  obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c h W).1 hW
  have ht : (nestingLoopReader U c h s).trace =
      frontier (onSphere (nodeState U c h s).1) := (hj ⟨s, hs, ha⟩).reader_spec.2
  rw [nodeWall_loop U c h s hs, ht,
    frontier_onSphere_of_bounded (node_domain_bounded hU.2 c h s)]
  rintro ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem mixedDiskSamples_avoids_pole (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    ∀ᵐ x ∂mixedDiskSamples p R, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace := by
  have he (e : Bool) : ∀ᵐ x ∂(gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e)),
      ∀ W, Occurs x.2 W → pole ∉ W.loop.trace :=
    (signedDiskSample_embedding hF (fieldBall_boundedDisk R).2 _).ae_map_iff.2
      (ae_signedDiskSystem_avoids_pole hF (fieldBall_boundedDisk R) _)
  exact ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (he false) _, Measure.ae_smul_measure (he true) _⟩

theorem mixedDiskSamples_unmarked (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    (mixedDiskSamples p R).map (fun x => unmarked x.2) =
      (s43DiskLaw hF (fieldBall R) (fieldBall_boundedDisk R) :
        Measure ST3.LoopCollection) := by
  have hm : Measurable (fun x : Fld (fieldBall R) × WallSystem => unmarked x.2) :=
    measurable_unmarked.comp measurable_snd
  have he (e : Bool) :
      ((gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
        (signedDiskSample (fieldBall R) (diskBoundary p e))).map
        (fun x => unmarked x.2) =
      (s43DiskLaw hF (fieldBall R) (fieldBall_boundedDisk R) :
        Measure ST3.LoopCollection) :=
    signedDiskLaw_unmarked hF (fieldBall_boundedDisk R) _
  rw [mixedDiskSamples, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    he false, he true, ← add_smul]
  simp [ENNReal.inv_two_add_inv_two]

end CriticalFK.P203
