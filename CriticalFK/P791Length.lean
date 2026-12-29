import CriticalFK.P612SlabOverlap
import CriticalFK.P612CircleRotation
import CriticalFK.P625Collar
import CriticalFK.P91Circle

/-! P791: the length on the circle is read in every collar, and a circle measure whose labels are
matched (in the reverse direction) with those of a good circle length is itself a good circle length. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real
namespace CriticalFK.P791
open S49 S04 MoT.S03A2

/-- Locality of a nonzero critical boundary measure for a smaller window. -/
theorem critical_window {U W : Window} (hWU : W ≤ U) {I J : Set ℝ}
    (hI : FlatEdge W I) (hJ : IsOpen J) (hIJ : I ⊆ J) {h : Fld U}
    (hn : boundaryCritical U J h ≠ 0) :
    boundaryCritical W I (restrictField W h) = (boundaryCritical U J h).restrict I := by
  have H := P471.critical_spec_of_ne_zero hn
  have hev := P471.vague_eventually_ne_zero hJ H hn
  have he : ∀ᶠ n in atTop, boundaryBelow (P291.sq n) I (restrictField W h) =
      (boundaryBelow (P291.sq n) J h).restrict I := by
    filter_upwards [hev] with n hn
    have hg : edgeLen (P291.sq n) J h ≠ 0 := by
      intro he
      apply hn
      simp only [boundaryBelow, he, smul_zero]
    have hl := P612.edgeLen_limit_of_ne_zero (P291.sq n) J h hg
    have hr := (S03A4.edge_restrict (W := W) hWU hI hIJ hl).2
    simp only [boundaryBelow, hr, Measure.restrict_smul]
  apply P291.crit_eq hI.1
  have hr := Vg.restrict H hI.1 hIJ
  refine ⟨hr.1, hr.2.1, fun f hf hs hi => ?_⟩
  apply (hr.2.2 f hf hs hi).congr'
  filter_upwards [he] with n hn
  rw [hn, integral_restrict_tsupport hi]

theorem ringWin_le {r : ℝ} (hr : 0 ≤ r) : ringWin r ≤ pWin := by
  intro z hz
  change z ∈ points (ringWin r) at hz
  change z ∈ points (ringWin 0)
  rw [P615.points_ringWin] at hz ⊢
  exact ⟨hr.trans_lt hz.1, hz.2⟩

/-- The circle length is unchanged when the disk is cut down to a collar. -/
theorem circleLen_collar {h : PField} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hp : 0 < perim 2 h) :
    circleLen 2 (chg 2 (ringWin r) id h) = circleLen 2 h := by
  have hle : S49.slab r ≤ S49.slab 0 := by
    intro z hz
    have hh : z ∈ points (S49.slab r) := hz
    have h2 := (P625.conf_angle r).maps hh
    change z ∈ points (S49.slab 0)
    rw [P625.points_slab] at hh ⊢
    exact ⟨hh.1, Real.exp_pos _, hh.2.2⟩
  have hid : Conf id (ringWin r) pWin :=
    ⟨differentiableOn_id, injOn_id _, fun z hz => ringWin_le hr hz⟩
  have hf : chg 2 (S49.slab r) P603.E (chg 2 (ringWin r) id h) =
      restrictField (S49.slab r) (P603.slabF 2 h) := by
    rw [chg_comp 2 hid (P625.conf_angle r), P603.slabF, P612.restrict_chg 2 hle P603.conf_E]
    rfl
  have hn := P612.criticalAngles_ne_zero hp
  have hm := critical_window (J := P603.Jc) hle (P625.flat_slab hr1)
    (show IsOpen P603.Jc from isOpen_Ioo) Subset.rfl hn
  have hs := (P471.critical_spec_of_ne_zero hn).1
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hs)] at hm
  rw [P612.circleLen_angles]
  simp only [circleLen, boundaryInitial, ite_true]
  change _ • (boundaryCritical (S49.slab r) P603.Jc
    (chg 2 (S49.slab r) P603.E (chg 2 (ringWin r) id h))).map (fun x : ℝ => P603.E x) = _
  rw [hf, hm]
  rfl

theorem one_circle : (1 : ℂ) ∈ boundaryCircle := norm_one

/-- Reverse matching of the length labels transports `CircleLength`. -/
theorem circleLength_of_labels {μ ν : Measure ℂ} {s : ℝ} {a b : ℂ → ℂ} (hs : 0 < s)
    (H : CircleLength μ s) (hν : ν boundaryCircleᶜ = 0) (hm : ν univ = ENNReal.ofReal s)
    (ha : InjOn a boundaryCircle) (hb : InjOn b boundaryCircle)
    (he : a '' boundaryCircle = b '' boundaryCircle)
    (hl : ∀ t : ℝ, b (boundaryLabel μ 1 t) = a (boundaryLabel ν 1 (-t))) :
    CircleLength ν s := by
  have h1 := one_circle
  have hfin : IsFiniteMeasure ν := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  have hinj : ∀ t₁ ∈ Ico (0 : ℝ) 1, ∀ t₂ ∈ Ico (0 : ℝ) 1,
      boundaryLabel ν 1 t₁ = boundaryLabel ν 1 t₂ → t₁ = t₂ := by
    intro t₁ h₁ t₂ h₂ ht
    have hh : boundaryLabel μ 1 (-t₁) = boundaryLabel μ 1 (-t₂) := by
      apply hb (P91.label_mem μ h1 _) (P91.label_mem μ h1 _)
      rw [hl, hl, neg_neg, neg_neg, ht]
    rw [← P91.label_fract μ 1 (-t₁), ← P91.label_fract μ 1 (-t₂)] at hh
    have hc := congrArg (fun z => P91.cdf μ s 1 (turn 1 z)) hh
    simp only [P91.turn_label hs H h1 ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩] at hc
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 hc
    have h3 : (n : ℝ) < 1 := by rw [← hn]; linarith [h₁.1, h₂.2]
    have h4 : (-1 : ℝ) < n := by rw [← hn]; linarith [h₁.2, h₂.1]
    have h5 : n = 0 := by
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    rw [h5] at hn
    push_cast at hn
    linarith
  have hsurj : ∀ z ∈ boundaryCircle, ∃ t, boundaryLabel ν 1 t = z := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := he ▸ mem_image_of_mem a hz
    refine ⟨-P91.cdf μ s 1 (turn 1 w), ?_⟩
    apply ha (P91.label_mem ν h1 _) hz
    rw [← hl, P91.label_cdf_turn hs H h1 hw, hwz]
  have hcirc : ν boundaryCircle = ENNReal.ofReal s := by
    rw [← hm]
    exact measure_eq_measure_of_null_sdiff (subset_univ _)
      (by simpa [← compl_eq_univ_sdiff] using hν)
  have hmono : ∀ {u v : ℝ}, u ≤ v → ν (initialArc 1 u) ≤ ν (initialArc 1 v) :=
    fun h => measure_mono (P91.arc_mono 1 h)
  have hprod : ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal t * ν univ = ENNReal.ofReal (t * s) := by
    intro t ht
    rw [hm, ENNReal.ofReal_mul ht]
  refine ⟨hν, hm, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ boundaryCircle
    swap
    · exact measure_mono_null (singleton_subset_iff.2 hz) hν
    by_contra h0
    have hθ := P91.turn_mem 1 z
    have hjump : ∀ u, turn 1 z < u →
        ν (initialArc 1 (turn 1 z)) + ν {z} ≤ ν (initialArc 1 u) := by
      intro u hu
      rw [← measure_union (disjoint_singleton_right.2 fun hh => lt_irrefl _ hh.2)
        (measurableSet_singleton z)]
      exact measure_mono (union_subset (P91.arc_mono 1 hu.le)
        (singleton_subset_iff.2 ⟨hz, hu⟩))
    have hq : ∀ t ∈ Ico (0 : ℝ) 1, ν (initialArc 1 (turn 1 z)) < ENNReal.ofReal (t * s) →
        ENNReal.ofReal (t * s) ≤ ν (initialArc 1 (turn 1 z)) + ν {z} →
        boundaryLabel ν 1 t = circleFrom 1 (turn 1 z) := by
      intro t ht hlo hhi
      unfold boundaryLabel
      rw [Int.fract_eq_self.2 ht, hprod t ht.1]
      congr 1
      have hS : {u : ℝ | u ∈ Icc 0 1 ∧ ENNReal.ofReal (t * s) ≤ ν (initialArc 1 u)} =
          Ioc (turn 1 z) 1 := by
        ext u
        constructor
        · rintro ⟨hu, hh⟩
          refine ⟨?_, hu.2⟩
          by_contra hc
          exact absurd (hh.trans (hmono (not_lt.1 hc))) (not_le.2 hlo)
        · intro hu
          exact ⟨⟨hθ.1.trans hu.1.le, hu.2⟩, hhi.trans (hjump u hu.1)⟩
      rw [hS, csInf_Ioc hθ.2]
    set A := (ν (initialArc 1 (turn 1 z))).toReal with hA
    set m := (ν {z}).toReal with hmdef
    have hA' : ν (initialArc 1 (turn 1 z)) = ENNReal.ofReal A :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hm' : ν {z} = ENNReal.ofReal m := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
    have hm0 : 0 < m := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have hle : A + m ≤ s := by
      have h := hjump 1 hθ.2
      rw [P91.arc_one, hcirc, hA', hm', ← ENNReal.ofReal_add hA0 hm0.le] at h
      exact (ENNReal.ofReal_le_ofReal_iff hs.le).1 h
    have key : ∀ c : ℝ, 0 < c → c < 1 →
        (A + c * m) / s ∈ Ico (0 : ℝ) 1 ∧
        boundaryLabel ν 1 ((A + c * m) / s) = circleFrom 1 (turn 1 z) := by
      intro c hc hc1
      have hcm : 0 < c * m := mul_pos hc hm0
      have hcm' : c * m < m := by nlinarith
      have hmem : (A + c * m) / s ∈ Ico (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one hs).2 (by linarith)⟩
      refine ⟨hmem, hq _ hmem ?_ ?_⟩
      · rw [div_mul_cancel₀ _ hs.ne', hA']
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      · rw [div_mul_cancel₀ _ hs.ne', hA', hm', ← ENNReal.ofReal_add hA0 hm0.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨k1, k2⟩ := key (1 / 3) (by norm_num) (by norm_num)
    obtain ⟨k3, k4⟩ := key (1 / 2) (by norm_num) (by norm_num)
    have hh := hinj _ k1 _ k3 (k2.trans k4.symm)
    rw [div_left_inj' hs.ne'] at hh
    linarith
  · rintro O hO ⟨z, hzO, hz⟩
    by_contra h0
    have h0 : ν O = 0 := by simpa using h0
    have hθ := P91.turn_mem 1 z
    set θ := turn 1 z with hθdef
    have hpre : circleFrom 1 ⁻¹' O ∈ 𝓝 θ :=
      (hO.preimage (P91.continuous_circleFrom 1)).mem_nhds
        (show circleFrom 1 θ ∈ O by rwa [hθdef, P91.circleFrom_turn h1 hz])
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
    obtain ⟨β, hβ, hβ'⟩ := exists_between (lt_min (lt_add_of_pos_right θ hε) hθ.2)
    have hβε := hβ'.trans_le (min_le_left _ _)
    have hβ1 := hβ'.trans_le (min_le_right _ _)
    have hflat : ν (initialArc 1 β) ≤ ν (initialArc 1 θ) := by
      have hsub : initialArc 1 β ⊆ initialArc 1 θ ∪ O := by
        intro w hw
        by_cases hwθ : turn 1 w < θ
        · exact Or.inl ⟨hw.1, hwθ⟩
        · refine Or.inr ?_
          have := hball (show turn 1 w ∈ Metric.ball θ ε by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [not_lt.1 hwθ, hw.2])
          change circleFrom 1 (turn 1 w) ∈ O at this
          rwa [P91.circleFrom_turn h1 hw.1] at this
      calc ν (initialArc 1 β) ≤ ν (initialArc 1 θ ∪ O) := measure_mono hsub
        _ ≤ ν (initialArc 1 θ) + ν O := measure_union_le _ _
        _ = _ := by rw [h0, add_zero]
    obtain ⟨θ', hl', hr'⟩ := exists_between hβ
    have hθ' : θ' ∈ Ico (0 : ℝ) 1 := ⟨hθ.1.trans hl'.le, hr'.trans hβ1⟩
    obtain ⟨t, ht⟩ := hsurj _ (P91.circleFrom_mem h1 θ')
    unfold boundaryLabel at ht
    set S := {u : ℝ | u ∈ Icc 0 1 ∧
      ENNReal.ofReal (Int.fract t) * ν univ ≤ ν (initialArc 1 u)} with hS
    have h1S : (1 : ℝ) ∈ S := by
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [P91.arc_one, hcirc, hprod _ (Int.fract_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [(Int.fract_lt_one t).le])
    have hbdd : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
    have hq0 : 0 ≤ sInf S := le_csInf ⟨1, h1S⟩ fun u hu => hu.1.1
    have hq1 : sInf S ≤ 1 := csInf_le hbdd h1S
    have hqe : sInf S = θ' := by
      rcases lt_or_eq_of_le hq1 with hlt | heq
      · exact P91.circleFrom_inj h1 ⟨hq0, hlt⟩ hθ' ht
      · exfalso
        rw [heq, P91.circleFrom_one, ← P91.circleFrom_zero 1] at ht
        have := P91.circleFrom_inj h1 ⟨le_rfl, one_pos⟩ hθ' (by simpa only [P91.circleFrom_zero] using ht)
        linarith [hθ.1]
    obtain ⟨u, huS, huβ⟩ := exists_lt_of_csInf_lt ⟨1, h1S⟩ (hqe.trans_lt hr')
    have hθS : θ ∈ S :=
      ⟨⟨hθ.1, hθ.2.le⟩, huS.2.trans ((hmono huβ.le).trans hflat)⟩
    linarith [csInf_le hbdd hθS]

end CriticalFK.P791

#print axioms CriticalFK.P791.circleLen_collar
#print axioms CriticalFK.P791.circleLength_of_labels
