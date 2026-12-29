import CriticalFK.P472Child

/-! P472, part 30: **the seam as equal labels.** On the part of the side which a loop has made, the state and the outside of the loop have the
same points at the same lengths. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 P112 S04
open P106 (Gen)
open P114 (sg tch tgt pp Aff lab)

/-- The point of the circle at the coordinate `y` of the side `i`. -/
def up (τ : ℂ) (A B : ℝ) (i : Bool) (y : ℝ) : ℂ := pp τ (A * (sg i * y) + B)

theorem tail_mem {τ : ℂ} (hτ : ‖τ‖ = 1) {A B : ℝ} (hA : 0 < A) (i : Bool) (y : ℝ) {w : ℂ} (hw : w ∈ sarc τ (A * (sg i * y) + B) i) :
    (w = τ ∧ i = true) ∨ ∃ y' ≥ y, w = up τ A B i y' := by
  have hA0 := hA.ne'
  cases i
  · obtain ⟨x, hx, rfl⟩ := hw
    refine Or.inr ⟨(x - B) / A, ?_, ?_⟩
    · have : A * y + B ≤ x := by simpa [sg] using hx
      show y ≤ (x - B) / A
      rw [le_div_iff₀ hA]; linarith
    · unfold up; congr 1; simp [sg]; field_simp; ring
  · have hw' : w ∈ P114.arc τ (A * (sg true * y) + B) := hw
    rw [P114.arc_eq hτ] at hw'
    rcases hw' with rfl | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨(B - x) / A, ?_, ?_⟩
      · have : x < A * (-y) + B := by simpa [sg] using hx
        show y ≤ (B - x) / A
        rw [le_div_iff₀ hA]; linarith
      · unfold up; congr 1; simp [sg]; field_simp; ring

theorem tail_of {τ : ℂ} (hτ : ‖τ‖ = 1) {A B : ℝ} (hA : 0 < A) (i : Bool) {y y' : ℝ} (h : y < y') :
    up τ A B i y' ∈ sarc τ (A * (sg i * y) + B) i := by
  cases i
  · exact ⟨_, by simp only [sg, mem_Ici]; simp; nlinarith, rfl⟩
  · show _ ∈ P114.arc τ (A * (sg true * y) + B)
    rw [P114.arc_eq hτ]
    exact Or.inr ⟨_, by simp only [sg, mem_Iio]; simp; nlinarith, rfl⟩

theorem tail_anti {τ : ℂ} (hτ : ‖τ‖ = 1) {A B : ℝ} (hA : 0 < A) (i : Bool) {y y' : ℝ} (h : y ≤ y') :
    sarc τ (A * (sg i * y') + B) i ⊆ sarc τ (A * (sg i * y) + B) i := by
  rcases h.eq_or_lt with rfl | h
  · exact Subset.rfl
  intro w hw
  rcases tail_mem hτ hA i y' hw with ⟨rfl, rfl⟩ | ⟨z, hz, rfl⟩
  · show w ∈ P114.arc w _
    rw [P114.arc_eq hτ]; exact Or.inl rfl
  · exact tail_of hτ hA i (h.trans_le hz)

variable {h : IGBlueprint.HField} {d : MarkedD} {g : Geometry}

theorem meas_trace (hd : Marks d) (hg : Gen g) {a β : ℝ≥0} (H : Hang d g a β) {t : ℝ≥0} (ht : a ≤ t) : MeasurableSet (parentTrace d g '' Ioo t β) :=
  measurableSet_Ioo.image_of_continuousOn_injOn (trace_cont hd hg).continuousOn
    (H.once.mono (show Ioo t β ⊆ Ico a β from fun s hs => ⟨ht.trans hs.1.le, hs.2⟩))

/-- **The seam as equal labels**, inside. -/
theorem Full4.label_in (E : Full4 h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hp : x.positive = true) :
    x.perimeter ≤ sideValue (splitAt 2 d g x.time) x.side ∧ ∀ q ∈ Ioo 0 x.perimeter,
      (stateAt 2 d g x.time).point x.side (sideValue (splitAt 2 d g x.time) x.side - x.perimeter + q) = (pinchChild 2 d g x).image q := by
  have hd := E.env.smp.marks
  have hg := E.env.smp.crit.gen
  obtain ⟨a, L⟩ := E.env.loop_disk hx hp
  have K := L.hang
  obtain ⟨A, B, hA⟩ := P114.exists_aff hd hg x.time
  have Hs := E.env.good_cut hx
  obtain ⟨-, hm, HC⟩ := fine_boundary4 Hs
  have D := E.env.child n x hx
  have ht := (P114.tgt_spec hd hg.tame hg.full0 x.time)
  have hτ := ht.1
  set τ := tgt d g x.time with hτd
  set i := x.side with hi
  set l := x.perimeter with hl
  set β := x.time with hβ
  set ν : Measure ℂ := (stateAt 2 d g β).boundary with hν
  set νc : Measure ℂ := (x.disk.1.2.2 : Measure ℂ) with hνc
  set m := P114.mass (stateAt 2 d g β) with hmd
  set S := sideValue (splitAt 2 d g β) i with hS
  have hSe : S = (ν (sarc τ B i)).toReal := state_side hd hg Hs hA i
  have hSm : S ≤ m := P114.side_le i
  have hfin : IsFiniteMeasure ν := P91.CircleLength.finite HC
  have hνS : ν (sarc τ B i) = ENNReal.ofReal S := by rw [hSe, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hB0 : A * (sg i * 0) + B = B := by ring
  -- the seam
  have seam : ∀ t ∈ Ico a β, ν (tch d g β ⁻¹' (parentTrace d g '' Ioo t β) ∩ sarc τ B i) = νc (x.chart ⁻¹' (parentTrace d g '' Ioo t β)) := fun t ht =>
    E.seam hx hp L.last hA (meas_trace hd hg K ht.1) (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨mem_ball_zero_iff.2 (K.ball s ⟨ht.1.trans hs.1.le, hs.2.le⟩), ?_⟩
      rintro ⟨r, hr, e⟩
      exact K.new s ⟨ht.1.trans_lt hs.1, hs.2⟩ r hr.2 e)
  have circ : ∀ᵐ z ∂νc, z ∈ boundaryCircle := by rw [ae_iff]; exact D.circle.1
  -- a point of the loop is null
  have null : ∀ p : ℂ, νc (x.chart ⁻¹' {p}) = 0 := fun p => by
    by_cases hq : ∃ z, ‖z‖ = 1 ∧ x.chart z = p
    · obtain ⟨z, hz, e⟩ := hq
      refine measure_mono_null (t := {z} ∪ boundaryCircleᶜ) (fun w hw => ?_) (measure_union_null (D.circle.2.2.1 z) D.circle.1)
      by_cases hwc : w ∈ boundaryCircle
      · exact Or.inl (L.inj (mem_closedBall_zero_iff.2 (le_of_eq hwc)) (mem_closedBall_zero_iff.2 hz.le) ((show x.chart w = p from hw).trans e.symm))
      · exact Or.inr hwc
    · refine measure_mono_null (fun w hw => ?_) D.circle.1
      intro hwc; exact hq ⟨w, hwc, hw⟩
  have total : νc (x.chart ⁻¹' (parentTrace d g '' Ioo a β)) = ENNReal.ofReal l := by
    rw [← P91.circle_mass D.circle]
    refine le_antisymm ?_ ?_
    · exact measure_mono_ae (circ.mono fun z hz _ => hz)
    · refine (measure_mono (t := x.chart ⁻¹' (parentTrace d g '' Ioo a β) ∪ x.chart ⁻¹' {parentTrace d g β}) fun z hz => ?_).trans
        ((measure_union_le _ _).trans (by rw [null, add_zero]))
      have h1 : x.chart z ∈ parentTrace d g '' Icc a β := L.rim ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
      obtain ⟨s, hs, e⟩ := h1
      rcases hs.1.eq_or_lt with h2 | h2
      · right; show x.chart z = _; rw [← e, ← h2, K.closed]
      rcases hs.2.eq_or_lt with h3 | h3
      · right; show x.chart z = _; rw [← e, h3]
      · left; exact ⟨s, ⟨h2, h3⟩, e⟩
  have hlS : l ≤ S := by
    have h1 : ENNReal.ofReal l ≤ ENNReal.ofReal S := by
      rw [← total, ← seam a ⟨le_rfl, K.lt⟩, ← hνS]; exact measure_mono inter_subset_right
    exact (ENNReal.ofReal_le_ofReal_iff (hSe ▸ ENNReal.toReal_nonneg)).1 h1
  refine ⟨hlS, fun q hq => ?_⟩
  -- the point of the state
  set k := S - l + q with hk
  have hk0 : 0 < k := by linarith [hq.1]
  have hkS : k < S := by linarith [hq.2]
  have hpt : ∃ x₀, (stateAt 2 d g β).prime i k = pp τ x₀ ∧ ν (sarc τ x₀ i) = ENNReal.ofReal k := by
    rw [P114.prime_eq]
    unfold P114.lab
    cases i
    · obtain ⟨x₀, h1, h2⟩ := P114.exists_high hm HC hτ hk0 (hkS.trans_le hSm)
      exact ⟨x₀, by simpa using h1, h2⟩
    · obtain ⟨x₀, h1, h2⟩ := P114.exists_low hm HC hτ hk0 (hkS.trans_le hSm)
      exact ⟨x₀, by simpa using h1, h2⟩
  obtain ⟨x₀, hx0, hx1⟩ := hpt
  obtain ⟨y, rfl⟩ : ∃ y, x₀ = A * (sg i * y) + B := ⟨sg i * ((x₀ - B) / A), by rw [P114.sg_sq, mul_div_cancel₀ _ hA.pos.ne']; ring⟩
  have hy : 0 < y := by
    by_contra c
    have h1 := measure_mono (μ := ν) (tail_anti (B := B) hτ hA.pos i (not_lt.1 c))
    rw [hB0, hνS, hx1] at h1
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hk0.le).1 h1) (not_le.2 hkS)
  have ms : ∀ b, MeasurableSet (sarc τ b i) := fun b => sarc_meas hτ b i
  have hsub : sarc τ (A * (sg i * y) + B) i ⊆ sarc τ B i := by have := tail_anti (B := B) hτ hA.pos i hy.le; rwa [hB0] at this
  have hD : ν (sarc τ B i \ sarc τ (A * (sg i * y) + B) i) = ENNReal.ofReal (l - q) := by
    rw [measure_sdiff hsub (ms _).nullMeasurableSet (measure_ne_top _ _), hνS, hx1, ← ENNReal.ofReal_sub _ hk0.le]
    congr 1; rw [hk]; ring
  have htar : ∀ s ∈ Icc a β, tch d g β τ ≠ parentTrace d g s := fun s hs e => by
    have h1 := K.ball s hs
    rw [← e, ht.2] at h1
    exact h1.ne hd.2.1
  -- the point is on the loop
  have hE : ∃ t ∈ Ioo a β, ps d g β A B i y = parentTrace d g t := by
    by_contra c
    push Not at c
    have h1 : tch d g β ⁻¹' (parentTrace d g '' Ioo a β) ∩ sarc τ B i ⊆ sarc τ B i \ sarc τ (A * (sg i * y) + B) i := by
      rintro w ⟨⟨s, hs, e⟩, hw⟩
      refine ⟨hw, fun hw' => ?_⟩
      rcases tail_mem hτ hA.pos i y hw' with ⟨rfl, -⟩ | ⟨y', hy', rfl⟩
      · exact htar s (Ioo_subset_Icc_self hs) e.symm
      · obtain ⟨r, hr, e'⟩ := K.down hd hg hA hy hs e.symm hy'
        exact c r ⟨hs.1.trans_le hr.1, hr.2⟩ e'.symm
    have h2 := measure_mono (μ := ν) h1
    rw [seam a ⟨le_rfl, K.lt⟩, total, hD] at h2
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith [hq.2])).1 h2
    linarith [hq.1]
  obtain ⟨t, ht', e⟩ := hE
  have hle : νc (x.chart ⁻¹' (parentTrace d g '' Ioo t β)) ≤ ENNReal.ofReal (l - q) := by
    rw [← seam t ⟨ht'.1.le, ht'.2⟩, ← hD]
    refine measure_mono ?_
    rintro w ⟨⟨s, hs, e'⟩, hw⟩
    refine ⟨hw, fun hw' => ?_⟩
    have hs' : s ∈ Ioo a β := ⟨ht'.1.trans hs.1, hs.2⟩
    rcases tail_mem hτ hA.pos i y hw' with ⟨rfl, -⟩ | ⟨y', hy', rfl⟩
    · exact htar s (Ioo_subset_Icc_self hs') e'.symm
    · exact absurd (K.earlier hd hg hA hy ht' e hy' hs' e'.symm) (not_le.2 hs.1)
  have hge : ENNReal.ofReal (l - q) ≤ νc (x.chart ⁻¹' (parentTrace d g '' Ioo t β)) := by
    obtain ⟨t', h1, h2⟩ := exists_between ht'.1
    -- the seam for the closed interval, through its two parts
    have hY : MeasurableSet (parentTrace d g '' Ico t β) :=
      measurableSet_Ico.image_of_continuousOn_injOn (trace_cont hd hg).continuousOn (K.once.mono (show Ico t β ⊆ Ico a β from fun s hs => ⟨ht'.1.le.trans hs.1, hs.2⟩))
    have h3 := E.seam hx hp L.last hA hY (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨mem_ball_zero_iff.2 (K.ball s ⟨ht'.1.le.trans hs.1, hs.2.le⟩), ?_⟩
      rintro ⟨r, hr, e⟩
      exact K.new s ⟨ht'.1.trans_le hs.1, hs.2⟩ r hr.2 e)
    have h4 : νc (x.chart ⁻¹' (parentTrace d g '' Ico t β)) ≤ νc (x.chart ⁻¹' (parentTrace d g '' Ioo t β)) := by
      refine (measure_mono (t := x.chart ⁻¹' (parentTrace d g '' Ioo t β) ∪ x.chart ⁻¹' {parentTrace d g t}) ?_).trans
        ((measure_union_le _ _).trans (by rw [null, add_zero]))
      rintro z ⟨s, hs, e⟩
      rcases hs.1.eq_or_lt with h5 | h5
      · right; show x.chart z = _; rw [← e, ← h5]
      · left; exact ⟨s, ⟨h5, hs.2⟩, e⟩
    refine le_trans ?_ h4
    rw [← h3, ← hD]
    refine (measure_mono (t := (tch d g β ⁻¹' (parentTrace d g '' Ico t β) ∩ sarc τ B i) ∪ {up τ A B i 0}) fun w hw => ?_).trans
      ((measure_union_le _ _).trans (by rw [HC.2.2.1, add_zero]))
    have hw1 := hw.1
    rw [← hB0] at hw1
    rcases tail_mem hτ hA.pos i 0 hw1 with ⟨rfl, hi1⟩ | ⟨y', hy', rfl⟩
    · refine absurd ?_ hw.2
      rw [hi1]
      show _ ∈ P114.arc _ _
      rw [P114.arc_eq hτ]; exact Or.inl rfl
    · rcases hy'.eq_or_lt with h5 | h5
      · exact Or.inr (by rw [← h5]; rfl)
      · have h6 : y' ≤ y := by by_contra c; exact hw.2 (tail_of hτ hA.pos i (not_le.1 c))
        obtain ⟨r, hr, e'⟩ := K.down hd hg hA h5 ht' e h6
        exact Or.inl ⟨⟨r, hr, e'⟩, hw.1⟩
  rw [L.label t ht' q hq.2.le (le_antisymm hle hge), ← e]
  show tch d g β ((stateAt 2 d g β).prime i k) = _
  rw [hx0]; rfl

/-- The images of a disk of a cut are continuous in the label. -/
theorem Env.image_cont (E : Env h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : Continuous (pinchChild 2 d g x).image := by
  have hd := E.smp.marks
  have hg := E.smp.crit.gen
  have hf := E.smp.crit.fair
  have D := E.child n x hx
  have hch : Cht (bornRegion d g (rationalPoint n)) x.chart := by
    rw [(P100.raw_iff.1 hx).2.2]; exact (P100.raw_iff.1 hx).1.chart hd hf
  obtain ⟨-, -, k1, -⟩ := P112.pinch_run hd hg.tame hg.full0 hx
  have h1 := P91.label_cont D.per D.circle k1
  have h2 : Continuous fun q : ℝ => (if x.side != x.positive then q else -q) / x.perimeter := by
    cases (x.side != x.positive) <;> simp <;> fun_prop
  exact continuousOn_univ.1 (hch.cont.comp (h1.comp h2).continuousOn fun q _ => mem_closedBall_zero_iff.2 (le_of_eq (P91.label_mem _ k1 _)))

/-- **The seam as equal labels.** -/
theorem Full4.label (E : Full4 h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hp : x.positive = true) :
    x.perimeter ≤ sideValue (splitAt 2 d g x.time) x.side ∧ ∀ q ∈ Icc 0 x.perimeter,
      (stateAt 2 d g x.time).point x.side (sideValue (splitAt 2 d g x.time) x.side - x.perimeter + q) = (pinchChild 2 d g x).image q := by
  obtain ⟨h1, h2⟩ := E.label_in hx hp
  refine ⟨h1, ?_⟩
  have hd := E.env.smp.marks
  have hg := E.env.smp.crit.gen
  obtain ⟨-, hm, HC⟩ := fine_boundary4 (E.env.good_cut hx)
  have h3 : Continuous ((stateAt 2 d g x.time).point x.side) :=
    continuousOn_univ.1 ((P114.tch_cht hd hg.tame hg.full0 x.time).cont.comp (P114.prime_cont hd hg hm HC x.side).continuousOn fun q _ =>
      mem_closedBall_zero_iff.2 (P114.prime_norm hd hg x.time x.side q).le)
  have h4 : EqOn (fun q => (stateAt 2 d g x.time).point x.side (sideValue (splitAt 2 d g x.time) x.side - x.perimeter + q)) (pinchChild 2 d g x).image
      (closure (Ioo 0 x.perimeter)) := EqOn.closure (fun q hq => h2 q hq) (h3.comp (continuous_const.add continuous_id)) (E.env.image_cont hx)
  rw [closure_Ioo (E.env.child n x hx).per.ne] at h4
  exact h4

end CriticalFK.P472
