import CriticalFK.P472Fine

/-! P472, part 2: the boundary measure of a critical disk in a later chart, without exceptional points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P472
open S04 P291
open P88 (moved act autM autI GoodLen)
open P104 (LM)
open P114 (lift)

/-- A critical surface whose length may be read in almost every chart. -/
structure Good4 (k : HField) : Prop where
  len : ∃ s, 0 < s ∧ GoodLen 2 s k
  cg : ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k) ∧ ∀ x, cr (moved 2 g k) {x} = 0

/-! ### Generic automorphisms -/

/-- The rotation by a unit. -/
def rot (u : ℂ) (hu : ‖u‖ = 1) : DiskAut := ⟨(0, u), by simp, hu⟩

theorem rot_map (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) : autMap (rot u hu) z = u * z := by
  rw [P88.autMap_def]; simp [rot]

theorem meas_hits (a y : ℂ) : MeasurableSet {g : DiskAut | autMap g a = y} :=
  measurableSet_eq_fun (Measurable.comp (g := fun q : DiskAut × ℂ => autMap q.1 q.2) (f := fun g : DiskAut => (g, a))
    P88.measurable_autMap2 (measurable_id.prodMk measurable_const)) measurable_const

theorem generic {a y : ℂ} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1) : ∀ᵐ g ∂automorphismLaw, autMap g a ≠ y := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  let E : Metric.sphere (0 : ℂ) 1 → Set DiskAut := fun w => {g | autMap g a = w}
  have h1 : Set.Countable {w | 0 < automorphismLaw (E w)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun w => meas_hits a w) fun w w' hne => Set.disjoint_left.2 fun g g1 g2 =>
      hne (Subtype.ext ((show autMap g a = w from g1).symm.trans g2))
  have h2 : ¬ (Set.univ : Set (Metric.sphere (0 : ℂ) 1)).Countable := fun h => by
    have h3 : (Metric.sphere (0 : ℂ) 1).Countable := Set.countable_coe_iff.1 (Set.countable_univ_iff.1 h)
    refine Cardinal.not_countable_real (Set.MapsTo.countable_of_injOn (f := fun x : ℝ => S04.cayley x)
      (t := Metric.sphere (0 : ℂ) 1) (fun x _ => ?_) (fun x _ x' _ h => P91.cayley_inj h) h3)
    exact mem_sphere_zero_iff_norm.2 (P91.cayley_mem x)
  obtain ⟨w, hw⟩ : ∃ w, automorphismLaw (E w) = 0 := by
    by_contra hne
    push Not at hne
    exact h2 (h1.mono fun w _ => pos_iff_ne_zero.2 (hne w))
  have hw1 : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have hu : ‖(w : ℂ) / y‖ = 1 := by rw [norm_div, hw1, hy, div_one]
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have h5 := (P88.null_left (rot _ hu) (E w)).2 hw
  rw [ae_iff]
  refine measure_mono_null (fun g hg => ?_) h5
  have hg : autMap g a = y := not_not.1 hg
  show autMap (autM (rot _ hu) g) a = w
  rw [P88.autM_map _ _ ha.le, rot_map, hg, div_mul_cancel₀ _ hy0]

/-! ### The transport -/

theorem len_ne {k : HField} {s : ℝ} (hs : 0 < s) (H : GoodLen 2 s k) : cr k ≠ 0 := fun h0 => by
  have := H.1
  rw [half_eq, h0, smul_zero] at this
  exact (ENNReal.ofReal_pos.2 hs).ne this

theorem Good4.ne {k : HField} (H : Good4 k) : cr k ≠ 0 := by
  obtain ⟨s, hs, h⟩ := H.len; exact len_ne hs h

theorem LM_point {k : HField} (H : ∀ x, cr k {x} = 0) (z : ℂ) : LM 2 k {z} = 0 := by
  unfold LM
  rw [Measure.map_apply P91.measurable_bd (measurableSet_singleton z)]
  have : P91.bd ⁻¹' {z} ⊆ {0} ∪ {(uncayley z).re} := fun x hx => by
    by_cases h0 : x = 0
    · exact Or.inl h0
    · have hx : P91.bd x = z := hx
      rw [P91.bd_ne h0] at hx
      refine Or.inr ?_
      show x = _
      rw [← hx, P88.uncayley_cayley (by rw [Complex.ofReal_im]), Complex.ofReal_re]
  exact measure_mono_null this (measure_union_null (half_zero k) (by rw [half_eq, Measure.smul_apply, H, smul_zero]))

theorem LM_fin {k : HField} (H : ∀ x, cr k {x} = 0) {F : Set ℂ} (hF : F.Finite) : LM 2 k F = 0 := by
  rw [← biUnion_of_singleton F]; exact (measure_biUnion_null_iff hF.countable).2 fun z _ => LM_point H z

theorem LM_two (k : HField) : LM 2 k {1, -1} = 0 := by
  rw [LM_apply]
  have : {x : ℝ | S04.cayley x ∈ ({1, -1} : Set ℂ)} ⊆ {0} := by
    rintro x (hx | hx)
    · exact absurd hx (cayley_real_one x)
    · refine P91.cayley_inj ?_
      rw [show S04.cayley x = -1 from hx]; norm_num [S04.cayley]
  rw [measure_mono_null this (cr_off k), mul_zero]

theorem Good4.atom {k : HField} (H : Good4 k) (x : ℝ) : cr k {x} = 0 := by
  obtain ⟨s, hs, h⟩ := H.len
  have h1 := h.2.1 x
  rw [half_eq, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
  refine h1.resolve_left fun h0 => (ENNReal.ofReal_pos.2 hs).ne ?_
  rw [← h.1, half_eq, h0, zero_smul]; rfl

theorem conf_turn (g : DiskAut) {φ : ℂ → ℂ} (h : Conf φ dWin dWin) : Conf (fun z => autMap g (φ z)) dWin dWin := (P88.conf_aut g).comp h

theorem chg_turn {kA : HField} (g : DiskAut) {φ : ℂ → ℂ} (h : Conf φ dWin dWin) :
    chg 2 hWin (lift φ) kA = chg 2 hWin (lift fun z => autMap (autI g) (φ z)) (moved 2 g kA) := by
  unfold P88.moved
  rw [chg_comp 2 (P88.conf_act _) (P114.conf_lift (conf_turn (autI g) h))]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) kA
  have h2 := P88.mem_disk.1 (h.maps (P88.conf_cayley.maps hz))
  have h3 := P88.mem_disk.1 ((conf_turn (autI g) h).maps (P88.conf_cayley.maps hz))
  show uncayley (φ (S04.cayley z)) = uncayley (autMap g (S04.cayley (uncayley (autMap (autI g) (φ (S04.cayley z))))))
  rw [P88.cayley_uncayley (P88.ne_one_of h3), P88.autMap_autI g h2.le]

theorem conf_le {φ : ℂ → ℂ} (h : Conf φ dWin dWin) (hc : ContinuousOn φ (Metric.closedBall 0 1)) {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖φ x‖ ≤ 1 := by
  have e : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have h2 : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (P88.mem_disk.1 (h.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz)))).le
  have h3 := h2.closure_of_continuousOn (by rw [e]; exact hc)
  rw [e, Metric.isClosed_closedBall.closure_eq] at h3
  exact mem_closedBall_zero_iff.1 (h3 (mem_closedBall_zero_iff.2 hx))

/-- The transport through one good chart. -/
theorem transport_gen {kA kB : HField} {g : DiskAut} (HA : CG (U := hWin) {0}ᶜ (moved 2 g kA)) {φ : ℂ → ℂ} (h : Conf φ dWin dWin)
    (hc : ContinuousOn φ (Metric.closedBall 0 1)) (hk : kB = chg 2 hWin (lift φ) kA) (hB : cr kB ≠ 0) {O : Set ℂ} (hO : IsOpen O)
    (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1) {S : Set ℂ} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O ∧ φ x ≠ autMap g 1 ∧ φ x ≠ autMap g (-1) ∧ x ≠ -1 ∧ x ≠ 1) :
    LM 2 kB S = LM 2 (moved 2 g kA) (autMap (autI g) '' (φ '' S)) := by
  have hb : ∀ x, ‖x‖ ≤ 1 → ‖φ x‖ ≤ 1 := fun x hx => by
    exact conf_le h hc hx
  have hc' : ContinuousOn (fun z => autMap (autI g) (φ z)) (Metric.closedBall 0 1) :=
    (P88.autMap_cont _).comp hc fun x hx => mem_closedBall_zero_iff.2 (hb x (mem_closedBall_zero_iff.1 hx))
  have hk' := hk.trans (chg_turn g h)
  -- an open set of the plane which cuts the disk in the image of `O`
  obtain ⟨O', hO', he⟩ : ∃ O' : Set ℂ, IsOpen O' ∧ ∀ w, ‖w‖ ≤ 1 → (w ∈ O' ↔ autMap g w ∈ O) := by
    obtain ⟨V, hV, e⟩ := (continuousOn_iff'.1 (P88.autMap_cont g)) O hO
    exact ⟨V, hV, fun w hw => ⟨fun h => ((Set.ext_iff.1 e w).2 ⟨h, mem_closedBall_zero_iff.2 hw⟩).1,
      fun h => ((Set.ext_iff.1 e w).1 ⟨h, mem_closedBall_zero_iff.2 hw⟩).1⟩⟩
  have hi : ∀ x, ‖x‖ ≤ 1 → autMap g (autMap (autI g) (φ x)) = φ x := fun x hx => P88.autMap_autI g (hb x hx)
  have := transport_cg (φ := fun z => autMap (autI g) (φ z)) HA (conf_turn (autI g) h) hc' hk' hB hO' (fun x hx hxO => by
      rw [he _ (P88.autMap_le _ (hb x hx.le)), hi x hx.le] at hxO
      exact P88.autMap_circle _ (hOφ x hx hxO)) hS fun x hx => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 x hx
    refine ⟨a1, (he _ (P88.autMap_le _ (hb x a1.le))).2 (by rw [hi x a1.le]; exact a2), fun h0 => a3 ?_, fun h0 => a4 ?_, a5, a6⟩
    · rw [← hi x a1.le, h0]
    · rw [← hi x a1.le, h0]
  rw [this, image_image]

theorem conf_id : Conf (fun z : ℂ => z) dWin dWin := ⟨differentiableOn_id, injOn_id _, fun _ h => h⟩

theorem lift_id (k : HField) : chg 2 hWin (lift fun z => z) k = k := by
  refine (S03S2.chg_congr' 2 (g := id) (fun z hz => ?_) k).trans (chg_id 2 k)
  show uncayley (S04.cayley z) = z
  exact P88.uncayley_cayley (le_of_lt hz)

/-- The boundary measure of a good surface in a generic chart. -/
theorem aut_transport {k : HField} (H : cr k ≠ 0) {g : DiskAut} (HA : CG (U := hWin) {0}ᶜ (moved 2 g k)) {T : Set ℂ}
    (hT : T ⊆ {x | ‖x‖ = 1} \ {1, -1, autMap g 1, autMap g (-1)}) : LM 2 k T = LM 2 (moved 2 g k) (autMap (autI g) '' T) := by
  let Y : Set ℂ := {x | ‖x‖ = 1} \ {1, -1, autMap g 1, autMap g (-1)}
  have hY : MeasurableSet Y := (measurableSet_eq_fun measurable_norm measurable_const).diff (Set.toFinite _).measurableSet
  have key : ∀ S : Set ℂ, MeasurableSet S → S ⊆ Y → LM 2 k S = LM 2 (moved 2 g k) (autMap (autI g) '' S) := fun S hS hSY => by
    have := transport_gen (kB := k) HA conf_id continuousOn_id (lift_id k).symm H isOpen_univ (fun x hx _ => hx) hS fun x hx => by
      obtain ⟨a1, a2⟩ := hSY hx
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at a2
      exact ⟨a1, mem_univ _, a2.2.2.1, a2.2.2.2, a2.2.1, a2.1⟩
    rwa [image_id'] at this
  have hinv : ∀ S ⊆ Y, ∀ w, w ∈ autMap (autI g) '' S ↔ ‖w‖ = 1 ∧ autMap g w ∈ S := fun S hS w => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := (hS hx).1
      exact ⟨P88.autMap_circle _ this, by rw [P88.autMap_autI g (le_of_eq this)]; exact hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, P88.autI_autMap g h1.le⟩
  refine le_antisymm ?_ ?_
  · let W := toMeasurable (LM 2 (moved 2 g k)) (autMap (autI g) '' T)
    have hW : MeasurableSet (autMap g ⁻¹' W) := (P88.measurable_autMap g) (measurableSet_toMeasurable _ _)
    let S : Set ℂ := (autMap (autI g) ⁻¹' W) ∩ Y
    have hS : MeasurableSet S := ((P88.measurable_autMap _) (measurableSet_toMeasurable _ _)).inter hY
    calc LM 2 k T ≤ LM 2 k S := measure_mono fun x hx => ⟨subset_toMeasurable _ _ (mem_image_of_mem _ hx), hT hx⟩
      _ = LM 2 (moved 2 g k) (autMap (autI g) '' S) := key S hS inter_subset_right
      _ ≤ LM 2 (moved 2 g k) W := measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)
      _ = _ := measure_toMeasurable _
  · let S : Set ℂ := toMeasurable (LM 2 k) T ∩ Y
    have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).inter hY
    calc LM 2 (moved 2 g k) (autMap (autI g) '' T) ≤ LM 2 (moved 2 g k) (autMap (autI g) '' S) :=
          measure_mono (image_mono fun x hx => ⟨subset_toMeasurable _ _ hx, hT hx⟩)
      _ = LM 2 k S := (key S hS inter_subset_right).symm
      _ ≤ LM 2 k (toMeasurable (LM 2 k) T) := measure_mono inter_subset_left
      _ = _ := measure_toMeasurable _

theorem finite_pre {φ : ℂ → ℂ} (F : Set ℂ) (S : Set ℂ) : φ '' S ⊆ φ '' (S \ φ ⁻¹' F) ∪ F := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases h : φ x ∈ F
  · exact Or.inr h
  · exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩

/-- **The boundary measure in a later chart**, for a critical surface. -/
theorem transport {kA kB : HField} (HA : Good4 kA) {φ : ℂ → ℂ} (h : Conf φ dWin dWin) (hc : ContinuousOn φ (Metric.closedBall 0 1))
    (hk : kB = chg 2 hWin (lift φ) kA) (hB : cr kB ≠ 0) {O : Set ℂ} (hO : IsOpen O) (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1)
    {S : Set ℂ} (hS : MeasurableSet S) (h1 : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O) : LM 2 kB S = LM 2 kA (φ '' S) := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  let C : Set ℂ := Metric.closedBall 0 1
  have mfib : ∀ F : Set ℂ, F.Finite → MeasurableSet (C ∩ φ ⁻¹' F) := fun F hF =>
    (hc.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hF.isClosed).measurableSet
  have hSC : ∀ F : Set ℂ, S \ φ ⁻¹' F = S \ (C ∩ φ ⁻¹' F) := fun F => by
    ext x
    exact ⟨fun hx => ⟨hx.1, fun h0 => hx.2 h0.2⟩, fun hx => ⟨hx.1, fun h0 => hx.2 ⟨mem_closedBall_zero_iff.2 (h1 x hx.1).1.le, h0⟩⟩⟩
  have m0 : MeasurableSet (S \ {1, -1}) := hS.diff (Set.toFinite _).measurableSet
  -- the fibre over one point
  have fib : ∀ y, LM 2 kB ((S \ {1, -1}) ∩ (C ∩ φ ⁻¹' {y})) = 0 := fun y => by
    by_cases hy : ‖y‖ = 1
    · obtain ⟨g, ⟨g1, g2⟩, g3, g4⟩ := (HA.cg.and ((generic (a := 1) norm_one hy).and (generic (a := -1) (by simp) hy))).exists
      rw [transport_gen g1 h hc hk hB hO hOφ (m0.inter (mfib _ (finite_singleton y))) fun x hx => by
        obtain ⟨⟨a1, a2⟩, -, a3⟩ := hx
        have a3 : φ x = y := a3
        obtain ⟨b1, b2⟩ := h1 x a1
        exact ⟨b1, b2, by rw [a3]; exact g3.symm, by rw [a3]; exact g4.symm, fun h0 => a2 (Or.inr h0), fun h0 => a2 (Or.inl h0)⟩]
      refine measure_mono_null ?_ (LM_point g2 (autMap (autI g) y))
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [show φ x = y from hx.2.2]; rfl
    · have : (S \ {1, -1}) ∩ (C ∩ φ ⁻¹' {y}) = ∅ := eq_empty_of_forall_notMem fun x hx => hy (by
        rw [← show φ x = y from hx.2.2]; exact hOφ x (h1 x hx.1.1).1 (h1 x hx.1.1).2)
      rw [this, measure_empty]
  obtain ⟨g, g1, g2⟩ := HA.cg.exists
  let F : Set ℂ := {1, -1, autMap g 1, autMap g (-1)}
  have hF : F.Finite := Set.toFinite _
  let S1 : Set ℂ := (S \ {1, -1}) \ (C ∩ φ ⁻¹' F)
  have mS1 : MeasurableSet S1 := m0.diff (mfib F hF)
  have e1 : LM 2 kB S1 = LM 2 (moved 2 g kA) (autMap (autI g) '' (φ '' S1)) :=
    transport_gen g1 h hc hk hB hO hOφ mS1 fun x hx => by
      obtain ⟨⟨a1, a2⟩, a3⟩ := hx
      obtain ⟨b1, b2⟩ := h1 x a1
      have a4 : φ x ∉ F := fun h0 => a3 ⟨mem_closedBall_zero_iff.2 b1.le, h0⟩
      simp only [F, mem_insert_iff, mem_singleton_iff, not_or] at a4
      exact ⟨b1, b2, a4.2.2.1, a4.2.2.2, fun h0 => a2 (Or.inr h0), fun h0 => a2 (Or.inl h0)⟩
  have e2 : LM 2 kA (φ '' S1) = LM 2 (moved 2 g kA) (autMap (autI g) '' (φ '' S1)) := by
    refine aut_transport HA.ne g1 ?_
    rintro _ ⟨x, ⟨⟨a1, a2⟩, a3⟩, rfl⟩
    obtain ⟨b1, b2⟩ := h1 x a1
    exact ⟨hOφ x b1 b2, fun h0 => a3 ⟨mem_closedBall_zero_iff.2 b1.le, h0⟩⟩
  have e3 : LM 2 kB S = LM 2 kB S1 := by
    refine le_antisymm ?_ (measure_mono fun x hx => hx.1.1)
    have hz : LM 2 kB ({1, -1} ∪ ⋃ y ∈ F, (S \ {1, -1}) ∩ (C ∩ φ ⁻¹' {y})) = 0 :=
      measure_union_null (LM_two kB) ((measure_biUnion_null_iff hF.countable).2 fun y _ => fib y)
    refine (measure_mono (t := S1 ∪ ({1, -1} ∪ ⋃ y ∈ F, (S \ {1, -1}) ∩ (C ∩ φ ⁻¹' {y}))) fun x hx => ?_).trans
      ((measure_union_le _ _).trans (by rw [hz, add_zero]))
    by_cases a : x ∈ ({1, -1} : Set ℂ)
    · exact Or.inr (Or.inl a)
    · by_cases b : x ∈ C ∩ φ ⁻¹' F
      · exact Or.inr (Or.inr (mem_biUnion (show φ x ∈ F from b.2) ⟨⟨hx, a⟩, b.1, rfl⟩))
      · exact Or.inl ⟨⟨hx, a⟩, b⟩
  have e4 : LM 2 kA (φ '' S) = LM 2 kA (φ '' S1) := by
    refine le_antisymm ?_ (measure_mono (image_mono fun x hx => hx.1.1))
    have hz : LM 2 kA ({φ 1, φ (-1)} ∪ F) = 0 := LM_fin HA.atom ((Set.toFinite _).union hF)
    refine (measure_mono (t := φ '' S1 ∪ ({φ 1, φ (-1)} ∪ F)) ?_).trans ((measure_union_le _ _).trans (by rw [hz, add_zero]))
    rintro _ ⟨x, hx, rfl⟩
    by_cases a : x ∈ ({1, -1} : Set ℂ)
    · rcases a with rfl | a
      · exact Or.inr (Or.inl (Or.inl rfl))
      · rw [show x = -1 from a]; exact Or.inr (Or.inl (Or.inr rfl))
    · by_cases b : x ∈ C ∩ φ ⁻¹' F
      · exact Or.inr (Or.inr b.2)
      · exact Or.inl ⟨x, ⟨⟨hx, a⟩, b⟩, rfl⟩
  rw [e3, e4, e1, e2]

end CriticalFK.P472
