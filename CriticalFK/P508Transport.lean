import CriticalFK.P508Placement

noncomputable section
open Set MeasureTheory Topology
open scoped Classical
namespace CriticalFK.P508
open I01

def changeMarks {n : ℕ+} (M : ST1.PlanarMap n) (x y : ST1.MarkTriple M.val) :
    ST1.Sphere ≃ₜ ST1.Sphere := (placement M x).symm.trans (placement M y)

@[simp] theorem changeMarks_place {n : ℕ+} (M : ST1.PlanarMap n)
    (x y : ST1.MarkTriple M.val) (p : ST1.FlagSphere M.val) :
    changeMarks M x y (ST4.uniformization M x p) = ST4.uniformization M y p := by
  simp only [← placement_apply, changeMarks, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]

theorem flagLinePoint_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val) (w : FlagLine) (t : ℝ) :
    flagLinePoint ⟨c,y⟩ w t =
      changeMarks (ST1.representative c).1 x y (flagLinePoint ⟨c,x⟩ w t) := by
  simp only [flagLinePoint, changeMarks_place]

theorem polygonalPoint_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val)
    (p : ST1.FlagSphere (ST1.representative c).1.val) (w : PolygonalCode) (t : ℝ) :
    polygonalPoint ⟨c,y⟩ (ST4.uniformization _ y p) w t =
      changeMarks (ST1.representative c).1 x y
        (polygonalPoint ⟨c,x⟩ (ST4.uniformization _ x p) w t) := by
  unfold polygonalPoint
  split_ifs
  · exact (changeMarks_place _ _ _ _).symm
  · exact flagLinePoint_marks c x y _ _

theorem valid_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val) (w : PolygonalCode) :
    w.Valid ⟨c,x⟩ ↔ w.Valid ⟨c,y⟩ := by
  simp only [PolygonalCode.Valid, flagLinePoint_marks c x y,
    (changeMarks (ST1.representative c).1 x y).injective.eq_iff]

theorem originalDrawsAdvance_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val)
    (d : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative c)) (w : PolygonalCode) :
    originalDrawsAdvance ⟨c,x⟩ d T U w ↔ originalDrawsAdvance ⟨c,y⟩ d T U w := by
  let e := changeMarks (ST1.representative c).1 x y
  have hi := e.injective
  have hp (p) : ST4.uniformization (ST1.representative c).1 y p =
      e (ST4.uniformization (ST1.representative c).1 x p) :=
    (changeMarks_place _ _ _ _).symm
  have hr : range (fun t : unitInterval =>
      polygonalPoint ⟨c,y⟩ (ST4.uniformization _ y T.tip) w t) =
      e '' range (fun t : unitInterval =>
        polygonalPoint ⟨c,x⟩ (ST4.uniformization _ x T.tip) w t) := by
    rw [← range_comp]
    congr 1
    funext t
    exact polygonalPoint_marks c x y T.tip w t
  have him : ST4.uniformization (ST1.representative c).1 y '' advanceRegion d T =
      e '' (ST4.uniformization (ST1.representative c).1 x '' advanceRegion d T) := by
    rw [← image_comp]
    congr 1
    funext p
    exact hp p
  change (w.Valid ⟨c,x⟩ ∧ _ ∧ _ ∧ _) ↔ (w.Valid ⟨c,y⟩ ∧ _ ∧ _ ∧ _)
  rw [valid_marks c x y, hr, him, Set.image_subset_image_iff hi]
  rw [polygonalPoint_marks c x y, polygonalPoint_marks c x y, hp T.tip, hp U.tip]
  simp only [e, (changeMarks (ST1.representative c).1 x y).injective.eq_iff]

theorem originalAdvanceCode_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val)
    (d : F14.DiskCode) (T U : EmbeddedDisk (ST1.representative c)) :
    originalAdvanceCode ⟨c,x⟩ d T U = originalAdvanceCode ⟨c,y⟩ d T U := by
  have he : originalDrawsAdvance ⟨c,x⟩ d T U = originalDrawsAdvance ⟨c,y⟩ d T U := by
    funext w
    exact propext (originalDrawsAdvance_marks c x y d T U w)
  unfold originalAdvanceCode
  simp only [he]

theorem originalTrunkPoint_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val)
    (z : EmbeddedCode (ST1.representative c)) (t : ℝ) :
    originalTrunkPoint ⟨c,y⟩ z t = changeMarks (ST1.representative c).1 x y
      (originalTrunkPoint ⟨c,x⟩ z t) := by
  simp only [originalTrunkPoint, originalAdvanceCode_marks c y x,
    polygonalPoint_marks c x y]

theorem originalTrunkPoint_continuous_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val)
    (z : EmbeddedCode (ST1.representative c)) :
    Continuous (originalTrunkPoint ⟨c,x⟩ z) ↔
      Continuous (originalTrunkPoint ⟨c,y⟩ z) := by
  constructor
  · intro h
    simpa only [Function.comp_def, ← originalTrunkPoint_marks c x y] using
      (changeMarks (ST1.representative c).1 x y).continuous.comp h
  · intro h
    simpa only [Function.comp_def, ← originalTrunkPoint_marks c y x] using
      (changeMarks (ST1.representative c).1 y x).continuous.comp h

theorem originalTrunk_curve_marks {n : ℕ} (c : ST1.F (ST4.size n))
    (x y : ST1.MarkTriple (ST1.representative c).1.val)
    (z : EmbeddedCode (ST1.representative c)) (t : ℝ) :
    (originalTrunk ⟨c,y⟩ z).curve t = changeMarks (ST1.representative c).1 x y
      ((originalTrunk ⟨c,x⟩ z).curve t) := by
  have hc := originalTrunkPoint_continuous_marks c x y z
  simp only [originalTrunk]
  by_cases h : Continuous (originalTrunkPoint ⟨c,x⟩ z)
  · simp only [dite_eq_left h, dite_eq_left (hc.mp h), ContinuousMap.coe_mk,
      originalTrunkPoint_marks c x y]
  · simp only [dite_eq_right h, dite_eq_right (mt hc.mpr h), ContinuousMap.const_apply,
      originalTrunkPoint_marks c x y]

end CriticalFK.P508
