import CriticalFK.P1280Disk
import CriticalFK.P1205Plan
import CriticalFK.P1211Geo

/-! P1280: almost sure geometry at every counted wall of the sphere, and one measurable choice of the
heights: `Gap4_of : CriticalFK.P1205.Gap4`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1280
open S10 P202 P209 P38 P203 P1139 P1167 P1205

/-! ### The normalized lift reads the geometry -/

theorem lift_side {x : PalmSample} (hW : x.2.Valid) (hp : pole ∉ x.2.loop.trace) {n : ℕ}
    (hn : x.2.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {g : Fld (fieldBall n)}
    (hg : reduceField commonPeriod g = localField (fieldBall n) x.1.1)
    (hL : Level P1223.good (inner x.2) (innerDatum x.2) (restrictField (inner x.2) g)) :
    restrictField (inner x.2) (sphereLift x) = restrictField (inner x.2) g := by
  have hB := boundedDisk_inner hW hp
  have hle : inner x.2 ≤ fieldBall n := P1167.inner_le_ball hW hp hn
  have hloc : ∀ L : PlaneField, IsRealLift x.1.1 L →
      reduceField commonPeriod (restrictField (fieldBall n) L) = localField (fieldBall n) x.1.1 := by
    intro L hL
    obtain ⟨a, ha⟩ := P205.lift_eq hL
    rw [ha, Lib.N21_2.restrict_shift le_top]
    exact (Quot.sound ⟨a, rfl⟩ : reduceField commonPeriod _ = reduceField commonPeriod _).symm
  have hdiff : ∀ L : PlaneField, IsRealLift x.1.1 L → ∃ m : ℤ, restrictField (inner x.2) L =
      fieldHeightEquiv (inner x.2) (m * commonPeriod) (restrictField (inner x.2) g) := by
    intro L hL
    obtain ⟨m, hm⟩ := Lib.N21_2Fin.reduce_eq_iff.1 (hg.trans (hloc L hL).symm)
    refine ⟨m, ?_⟩
    rw [← P1167.restrict_height hle, ← P202.restrict_restrict (le_top : fieldBall n ≤ ⊤) hle]
    exact congrArg _ hm
  obtain ⟨m, hm⟩ := hdiff _ (Lib.N21_2Fin.reduce_rep commonPeriod_pos x.1.1)
  have hr : ReadsAt ⊤ x.2 x.1.1.rep (-m) := by
    refine ⟨le_top, ?_⟩
    rw [hm]
    convert hL.shift (m * commonPeriod) using 1
    push_cast; ring
  have ht : ReadsAt ⊤ x.2 x.1.1.rep (turns ⊤ x.2 x.1.1.rep) :=
    (Nat.find_spec (turns_ex ⊤ x.2 x.1.1.rep)).resolve_right fun h =>
      h (Encodable.encode (-m)) (by rw [dec_encode]; exact hr)
  have hk : turns ⊤ x.2 x.1.1.rep = -m := by
    have h1 := ht.2.1.unique hB hr.2.1
    have h2 : ((turns ⊤ x.2 x.1.1.rep : ℤ) : ℝ) * commonPeriod = ((-m : ℤ) : ℝ) * commonPeriod := by
      linarith
    exact_mod_cast mul_right_cancel₀ commonPeriod_pos.ne' h2
  unfold sphereLift P1205.normal
  rw [hk, P1167.restrict_height le_top, hm, fieldHeightEquiv_add]
  apply Lib.N25_2.fld_ext
  intro φ
  rw [fieldHeightEquiv_apply]
  push_cast
  ring

/-! ### The heights -/

/-- The first rational point of a window. -/
theorem first_ex (V : Window) : ∃ k, S10.rationalPoint k ∈ points V ∨ ∀ j, S10.rationalPoint j ∉ points V := by
  by_cases h : ∃ k, S10.rationalPoint k ∈ points V
  · exact h.imp fun k hk => Or.inl hk
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

def first (V : Window) : ℕ := Nat.find (first_ex V)

theorem measurable_first : Measurable first := by
  have h (k : ℕ) : MeasurableSet {V : Window | S10.rationalPoint k ∈ points V} :=
    (measurable_id.prodMk measurable_const) P201.meas_mem2
  refine measurable_find first_ex fun k => (h k).union ?_
  change MeasurableSet {V : Window | ∀ j, S10.rationalPoint j ∉ points V}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => (h j).compl

theorem first_mem {V : Window} (hV : (points V).Nonempty) : S10.rationalPoint (first V) ∈ points V := by
  obtain ⟨k, hk⟩ := P202.denseRange_rationalPoint.exists_mem_open V.isOpen hV
  exact (Nat.find_spec (first_ex V)).resolve_right fun h => h k hk

/-- The value of the layer at the first rational point of the bounded side of slot `n`. -/
def heights (x : PalmSample) (n : ℕ) : ℝ :=
  layerMean (inner x.2) (lay x) (S10.rationalPoint (first (inner (selectedWall x.1.2 n))))

theorem measurable_heights (hF : S43.U6_1a) :
    @Measurable PalmSample (ℕ → ℝ) Prod.instMeasurableSpace inferInstance heights := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun x : PalmSample => selectedWall x.1.2 n :=
    (P203.measurable_selectedWall n).comp measurable_fst.snd
  have h2 : Measurable fun x : PalmSample =>
      S10.rationalPoint (first (inner (selectedWall x.1.2 n))) :=
    (measurable_of_countable S10.rationalPoint).comp
      (measurable_first.comp (measurable_inner.comp h1))
  exact P201.meas_lm (measurable_inner.comp measurable_snd) (measurable_lay hF) h2

/-! ### The facts at one wall -/

theorem palmFacts {p : Bool} {x : PalmSample} (hS : ValidSystem p x.1.2)
    (hp : ∀ W, Occurs x.1.2 W → pole ∉ W.loop.trace) (hW : Occurs x.1.2 x.2)
    (H : SideGeo x.1.2 x.2 (inner x.2) (innerDatum x.2) (restrictField (inner x.2) (sphereLift x))) :
    PalmFacts x (heights x) := by
  have hWv := valid_of hS hW
  have hpt : pole ∉ x.2.side (innerSide x.2) := innerSide_noPole _
  -- the layer at the cell of a direct child
  have hval : ∀ n X, x.1.2 n = some X → DirectChild x.1.2 x.2 (innerSide x.2) X →
      (heights x n = innerDatum x.2 + 2 * heightGap ∨ heights x n = innerDatum x.2 - 2 * heightGap) ∧
      ∀ z ∈ points (inner X), layerMean (inner x.2) (lay x) z = heights x n := by
    intro n X hn hX
    obtain ⟨v, hv, hc⟩ := H.label X hX
    have hsel : selectedWall x.1.2 n = X := by unfold selectedWall; rw [hn]; rfl
    have hne : (points (inner X)).Nonempty := by
      obtain ⟨y, z, hz, -⟩ := (isConnected_onSphere
        (boundedDisk_inner (valid_of hS hX.1) (hp X hX.1))).nonempty
      exact ⟨z, hz⟩
    have he : heights x n = v := by
      unfold heights; rw [hsel]; exact hc _ (first_mem hne)
    rw [he]
    exact ⟨hv, hc⟩
  have hmem : ∀ {n X u}, P1065.ChildAt x.1.2 x.2 (innerSide x.2) n X u → ∀ {z : ℂ},
      pt z ∈ X.side u → z ∈ points (inner X) := by
    intro n X u h z hz
    have hX : Occurs x.1.2 X := ⟨n, h.1⟩
    rw [points_inner (valid_of hS hX), ← eq_innerSide (hp X hX) fun h' => hpt (h.2.2 h')]
    exact hz
  have hcells : points (inner x.2) \ (lay x).trace =
      points (P1065.childWindow x.1.2 x.2 (innerSide x.2)) := by
    rw [P1211.points_child hS]
    ext z
    refine (H.cells z).trans ⟨?_, ?_⟩
    · rintro ⟨X, hX, hz⟩
      obtain ⟨n, hn⟩ := hX.1
      refine ⟨n, X, innerSide X, ⟨hn, hX, fun y hy => ?_⟩, ?_⟩
      · cases y using OnePoint.rec with
        | infty => exact (innerSide_noPole X hy).elim
        | coe w =>
          have hw : w ∈ points (inner X) := by rw [points_inner (valid_of hS hX.1)]; exact hy
          have h1 := ((H.cells w).2 ⟨X, hX, hw⟩).1
          rwa [points_inner hWv] at h1
      · rwa [points_inner (valid_of hS hX.1)] at hz
    · rintro ⟨n, X, u, h, hz⟩
      exact ⟨X, h.2.1, hmem h hz⟩
  have hnull : volume (points (inner x.2) \
      points (P1065.childWindow x.1.2 x.2 (innerSide x.2))) = 0 := by
    rw [← hcells]
    refine measure_mono_null (fun z hz => ?_) H.null
    refine ⟨?_, hz.1⟩
    by_contra h
    exact hz.2 ⟨hz.1, h⟩
  refine ⟨H.level, hcells, hnull, fun n X hn hX => (hval n X hn hX).1, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz hzi
  have hzc : z ∈ points (P1065.childWindow x.1.2 x.2 (innerSide x.2)) := by
    by_contra h; exact hz ⟨hzi, h⟩
  rw [P1211.points_child hS] at hzc
  have hex : ∃ n X u, P1065.ChildAt x.1.2 x.2 (innerSide x.2) n X u ∧ pt z ∈ X.side u := hzc
  unfold P1065.childValue
  rw [dite_eq_left hex]
  obtain ⟨X, u, h, hzX⟩ := Nat.find_spec hex
  exact (hval _ X h.1 h.2.1).2 z (hmem h hzX)

/-- **Gap4 of P1205.** -/
theorem Gap4_of : CriticalFK.P1205.Gap4 := by
  intro hF Q hg hl
  refine ⟨heights, measurable_heights hF, (P208.ae_wallCampbell_iff _ _).2 ?_⟩
  filter_upwards [hg.valid, hg.avoids_pole, sphere_geo hF hg hl] with x hv hp hx W hW
  obtain ⟨n, hn⟩ := exists_ball (hp W hW)
  obtain ⟨g, hr, H⟩ := hx n W ⟨hW, hn n le_rfl⟩
  have he := lift_side (x := (x, W)) (valid_of hv hW) (hp W hW) (hn n le_rfl) hr H.level
  exact palmFacts (x := (x, W)) hv hp hW (by rw [he]; exact H)

end CriticalFK.P1280

#print axioms CriticalFK.P1280.Gap4_of
