import CriticalFK.P436Arcs

/-! P436, part 3: `MoT.S12E1` parts H, I, J for `S41.Weldable2`: the map of the three arcs. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)
open CriticalFK.S41 (Weldable2 bank PairRem)
open scoped ENNReal Classical

namespace CriticalFK.P436

variable {x y : Weld} {s : Side} {p p' q : Piece}

/-- The length on the ray, by times and by distances. -/
theorem ray_len (hx : Weldable2 x) {v b : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ s.sign * b)
    (e : (rayCurve s).run v = realPt b) : len (N x (some s)) (G x (some s)) v = x.ray (raySet s (Ioc 0 |b|)) := by
  have hs : ∀ a : ℝ, |s.sign * a| = |a| := fun a => by rw [abs_mul, Lib.N14_1.abs_sign, one_mul]
  have hss : ∀ a : ℝ, s.sign * (s.sign * a) = a := fun a => by cases s <;> simp [Side.sign]
  have hle : x.ray (raySet s (Ioc 0 |b|)) ≤ x.ray (raySet s (Ioo 0 |b|)) := by
    refine (measure_mono (t := raySet s (Ioo 0 |b|) ∪ {b}) ?_).trans
      ((measure_union_le _ _).trans (by rw [ray_atom hx, add_zero]))
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with h | h
    · refine Or.inr ?_
      show s.sign * r = b
      rw [h, S12G.abs_side hb, hss]
    · exact Or.inl ⟨r, ⟨hr.1, h⟩, rfl⟩
  rw [len, N_ray]
  refine Eq.trans (congrArg _ ?_) (le_antisymm (measure_mono (image_mono Ioo_subset_Ioc_self)) hle)
  ext a; constructor
  · rintro ⟨u, hu, e'⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le.trans hv.2⟩
    obtain ⟨a', ha', e''⟩ : (rayCurve s).run u ∈ s.physicalRay :=
      ray_open s ▸ mem_image_of_mem _ ⟨hu.1, hu.2.trans_le hv.2⟩
    obtain rfl : a' = a := Lib.N4_5D.realPt_inj (e''.trans e')
    have h0 : 0 < s.sign * a' := ha'
    have h1 := ray_height s hu' hv hu.2
    simp only [Function.comp_apply, ← e'', e] at h1
    exact ⟨s.sign * a', ⟨h0, S12G.abs_side h0.le ▸ S12G.height_iff.1 h1⟩, hss a'⟩
  · rintro ⟨r, hr, rfl⟩
    have h0 : 0 < s.sign * (s.sign * r) := by rw [hss]; exact hr.1
    obtain ⟨u, hu, e'⟩ : realPt (s.sign * r) ∈ (rayCurve s).run '' Ioo 0 1 := by
      rw [ray_open]; exact ⟨_, h0, rfl⟩
    refine ⟨u, ⟨hu.1, ((ray_height s).lt_iff_lt (Ioo_subset_Icc_self hu) hv).1 ?_⟩, e'⟩
    simp only [Function.comp_apply, e, e']
    exact S12G.height_iff.2 (by rw [hs, abs_of_pos hr.1]; exact hr.2)

variable (hx : Weldable2 x) (hy : Weldable2 y) (hl : ∀ s, ∃ J P Q, Lists 2 x y s J P Q)
include hx hy hl

theorem sh_zero (i : Option Side) : sh x y i 0 = 0 :=
  shift_zero (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)

theorem sh_one (i : Option Side) : sh x y i 1 = 1 :=
  shift_one (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)

/-- **The three maps agree wherever two arcs meet.** -/
theorem agree (i j : Option Side) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : (G x i).run u = (G x j).run v) : (G y i).run (sh x y i u) = (G y j).run (sh x y j v) := by
  rcases i with _ | s <;> rcases j with _ | s'
  · rw [hx.simple hu hv e]
  · exact contact_transfer hx hy hl hu hv e
  · exact (contact_transfer hx hy hl hv hu e.symm).symm
  · rcases eq_or_ne s s' with rfl | hne
    · rw [ray_simple s hu hv e]
    · rcases rays_meet hne hu hv e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sh_zero hx hy hl, sh_zero hx hy hl]
        exact (ray_zero s).trans (ray_zero s').symm
      · rw [sh_one hx hy hl, sh_one hx hy hl]
        exact (ray_one s).trans (ray_one s').symm

theorem glue_run (i : Option Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    glue x y ((G x i).run u) = (G y i).run (sh x y i u) := by
  have h : ∃ j : Option Side, ∃ v ∈ Icc (0 : ℝ) 1, (G x j).run v = (G x i).run u := ⟨i, u, hu, rfl⟩
  unfold glue
  rw [dite_eq_left h]
  exact agree hx hy hl _ _ h.choose_spec.choose_spec.1 hu h.choose_spec.choose_spec.2

theorem glue_cont_arc (i : Option Side) : ContinuousOn (glue x y) (G x i).trace := by
  -- the arc is a compact image of the times
  let f : Icc (0 : ℝ) 1 → (G x i).trace := fun u => ⟨(G x i).run u, u, u.2, rfl⟩
  have hf : Continuous f := ((cont_run _).comp continuous_subtype_val).subtype_mk _
  have hq : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf fun ⟨_, u, hu, e⟩ => ⟨⟨u, hu⟩, Subtype.ext e⟩
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  have h1 : Continuous fun u : Icc (0 : ℝ) 1 => (G y i).run (sh x y i u) :=
    (cont_run _).comp (continuousOn_iff_continuous_domRestrict.1
      (shift_cont (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)))
  exact h1.congr fun u => (glue_run hx hy hl i u.2).symm

theorem glue_cont : ContinuousOn (glue x y) (arcs x) := by
  have hc : ∀ i, IsClosed (G x i).trace := fun i => Lib.N9_8.isClosed_trace _
  have e : arcs x = (G x none).trace ∪ ((G x (some .left)).trace ∪ (G x (some .right)).trace) := by
    rw [arcs_eq]; ext z; simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨_ | _ | _, h⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    · rintro (h | h | h)
      exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  rw [e]
  exact (glue_cont_arc hx hy hl _).union_of_isClosed
    ((glue_cont_arc hx hy hl _).union_of_isClosed (glue_cont_arc hx hy hl _) (hc _) (hc _)) (hc _)
    ((hc _).union (hc _))

theorem glue_maps : MapsTo (glue x y) (arcs x) (arcs y) := by
  intro z hz
  rw [arcs_eq] at hz ⊢
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
  rw [glue_run hx hy hl i hu]
  exact mem_iUnion.2 ⟨i, _, sh_mem hx hy hl i hu, rfl⟩

theorem glue_inv {z : Sph} (hz : z ∈ arcs x) : glue y x (glue x y z) = z := by
  have hl' : ∀ s, ∃ J P Q, Lists 2 y x s J P Q := fun s => by
    obtain ⟨J, P, Q, h⟩ := hl s; exact ⟨J, Q, P, h.symm⟩
  rw [arcs_eq] at hz
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
  rw [glue_run hx hy hl i hu, glue_run hy hx hl' i (sh_mem hx hy hl i hu)]
  exact congrArg _ (shift_shift (arc_all hy i) (arc_all hx i) (total_eq hx hy hl i).symm hu)

theorem glue_bij : BijOn (glue x y) (arcs x) (arcs y) := by
  have hl' : ∀ s, ∃ J P Q, Lists 2 y x s J P Q := fun s => by
    obtain ⟨J, P, Q, h⟩ := hl s; exact ⟨J, Q, P, h.symm⟩
  exact ⟨glue_maps hx hy hl, fun a ha b hb e => by
    rw [← glue_inv hx hy hl ha, ← glue_inv hx hy hl hb, e],
    fun z hz => ⟨glue y x z, glue_maps hy hx hl' hz, glue_inv hy hx hl' hz⟩⟩

/-- The measures of the open arcs correspond. -/
theorem glue_measure (i : Option Side) : ((N x i).restrict ((G x i).run '' Ioo 0 1)).map (glue x y) =
      (N y i).restrict ((G y i).run '' Ioo 0 1) ∧
    AEMeasurable (glue x y) ((N x i).restrict ((G x i).run '' Ioo 0 1)) := by
  have hX := arc_all hx i
  have hY := arc_all hy i
  have hT := total_eq hx hy hl i
  have hm : AEMeasurable (glue x y) ((N x i).restrict ((G x i).run '' Ioo 0 1)) :=
    ((glue_cont_arc hx hy hl i).aemeasurable (Lib.N9_8.isClosed_trace _).measurableSet).mono_measure
      (Measure.restrict_mono (image_mono Ioo_subset_Icc_self) le_rfl)
  refine ⟨?_, hm⟩
  rw [← time_run hX, ← time_run hY, ← time_map hX hY hT] at *
  rw [AEMeasurable.map_map_of_aemeasurable hm (cont_run _).measurable.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (cont_run _).measurable.aemeasurable (shift_aem hX hY hT)]
  refine Measure.map_congr ?_
  filter_upwards [time_ae hX] with u hu
  exact glue_run hx hy hl i (Ioo_subset_Icc_self hu)

/-- A real point: its time, the time of its image, and the image. -/
theorem rho_spec {a : ℝ} (ha : 0 ≤ s.sign * a) : ∃ u ∈ Icc (0 : ℝ) 1, (rayCurve s).run u = realPt a ∧
    glue x y (realPt a) = realPt (rho x y a) ∧ (rayCurve s).run (sh x y (some s) u) = realPt (rho x y a) ∧
    0 ≤ s.sign * rho x y a := by
  obtain ⟨u, hu, e⟩ := ray_time (S12G.ray_shore ha)
  have h1 := glue_run hx hy hl (some s) hu
  rw [show (G x (some s)).run u = realPt a from e] at h1
  have hu' := sh_mem hx hy hl (some s) hu
  have h2 : (rayCurve s).run (sh x y (some s) u) ∈ shore s := ray_mem_shore s hu'
  rcases shore_cases h2 with h | ⟨b, hb, h⟩
  · exfalso
    have h3 : sh x y (some s) u = 1 := ray_simple s hu' ⟨zero_le_one, le_rfl⟩ (h.trans (ray_one s).symm)
    rw [← sh_one hx hy hl (some s)] at h3
    have h4 := (sh_mono hx hy hl (some s)).injOn hu ⟨zero_le_one, le_rfl⟩ h3
    rw [h4, ray_one] at e
    exact OnePoint.coe_ne_infty _ e.symm
  · have h3 : glue x y (realPt a) = realPt b := h1.trans h
    have h4 : rho x y a = b := by unfold rho; rw [h3]; simp [realPt, value, pt]
    rw [h4]
    exact ⟨u, hu, e, h3, h, hb⟩

theorem rho_glue (a : ℝ) : glue x y (realPt a) = realPt (rho x y a) := by
  rcases le_total 0 a with h | h
  · obtain ⟨-, -, -, h1, -⟩ := rho_spec (s := .right) hx hy hl (a := a) (by simpa [Side.sign] using h)
    exact h1
  · obtain ⟨-, -, -, h1, -⟩ := rho_spec (s := .left) hx hy hl (a := a) (by simpa [Side.sign] using h)
    exact h1

theorem glue_zero : glue x y (pt 0) = pt 0 := by
  have h := glue_run hx hy hl (some .left) (u := 0) ⟨le_rfl, zero_le_one⟩
  rw [sh_zero hx hy hl] at h
  rwa [show (G x (some .left)).run 0 = pt 0 from ray_zero _, show (G y (some .left)).run 0 = pt 0 from ray_zero _] at h

theorem glue_top : glue x y pole = pole := by
  have h := glue_run hx hy hl (some .left) (u := 1) ⟨zero_le_one, le_rfl⟩
  rw [sh_one hx hy hl] at h
  rwa [show (G x (some .left)).run 1 = pole from ray_one _, show (G y (some .left)).run 1 = pole from ray_one _] at h

theorem rho_zero : rho x y 0 = 0 := by
  have hz : realPt 0 = pt 0 := by simp [realPt]
  have h := rho_glue hx hy hl 0
  rw [hz, glue_zero hx hy hl, ← hz] at h
  exact (Lib.N4_5D.realPt_inj h).symm

theorem rho_abs {a b : ℝ} (ha : 0 ≤ s.sign * a) (hb : 0 ≤ s.sign * b) (h : s.sign * a < s.sign * b) :
    s.sign * rho x y a < s.sign * rho x y b := by
  obtain ⟨u, hu, e, -, e', hr⟩ := rho_spec hx hy hl ha
  obtain ⟨v, hv, f, -, f', hr'⟩ := rho_spec hx hy hl hb
  rw [← S12G.height_side ha hb, ← e, ← f] at h
  have h1 := ((ray_height s).lt_iff_lt hu hv).1 h
  have h2 := sh_mono hx hy hl (some s) hu hv h1
  have h3 := ray_height s (sh_mem hx hy hl (some s) hu) (sh_mem hx hy hl (some s) hv) h2
  simp only [Function.comp_apply, e', f'] at h3
  exact (S12G.height_side hr hr').1 h3

theorem rho_mono : StrictMono (rho x y) := by
  have h0 := rho_zero hx hy hl
  have hr : ∀ {a b : ℝ}, 0 ≤ a → a < b → rho x y a < rho x y b := fun {a b} ha hab => by
    have := rho_abs (s := .right) hx hy hl (a := a) (b := b) (by simpa [Side.sign] using ha)
      (by simpa [Side.sign] using ha.trans hab.le) (by simpa [Side.sign] using hab)
    simpa [Side.sign] using this
  have hl' : ∀ {a b : ℝ}, b ≤ 0 → a < b → rho x y a < rho x y b := fun {a b} hb hab => by
    have := rho_abs (s := .left) hx hy hl (a := b) (b := a) (by simpa [Side.sign] using hb)
      (by simpa [Side.sign] using hab.le.trans hb) (by simpa [Side.sign] using hab)
    simpa [Side.sign] using this
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hr ha hab
  rcases le_or_gt b 0 with hb | hb
  · exact hl' hb hab
  · calc rho x y a < rho x y 0 := hl' le_rfl ha
      _ < rho x y b := hr le_rfl hb

theorem rho_onto : Function.Surjective (rho x y) := by
  intro b
  obtain ⟨s, hb⟩ : ∃ s : Side, 0 ≤ s.sign * b := by
    rcases le_total 0 b with h | h
    · exact ⟨.right, by simpa [Side.sign] using h⟩
    · exact ⟨.left, by simpa [Side.sign] using h⟩
  obtain ⟨v, hv, e⟩ := ray_time (S12G.ray_shore hb)
  obtain ⟨u, hu, rfl⟩ : v ∈ sh x y (some s) '' Icc 0 1 := by
    have := shift_onto (arc_all hx (some s)) (arc_all hy (some s)) (total_eq hx hy hl (some s))
    exact this.symm ▸ hv
  rcases shore_cases (ray_mem_shore s hu) with h | ⟨a, ha, h⟩
  · have h1 : u = 1 := ray_simple s hu ⟨zero_le_one, le_rfl⟩ (h.trans (ray_one s).symm)
    rw [h1, sh_one hx hy hl, ray_one] at e
    exact absurd e.symm (OnePoint.coe_ne_infty _)
  · refine ⟨a, ?_⟩
    have h1 := glue_run hx hy hl (some s) hu
    rw [show (G x (some s)).run u = realPt a from h, rho_glue hx hy hl] at h1
    exact Lib.N4_5D.realPt_inj (h1.trans e)

theorem rho_ray (s : Side) {a : ℝ} (ha : 0 ≤ a) :
    y.ray (raySet s (Ioc 0 |rho x y (s.sign * a)|)) = x.ray (raySet s (Ioc 0 a)) := by
  have h0 : 0 ≤ s.sign * (s.sign * a) := by
    rw [show s.sign * (s.sign * a) = a by cases s <;> simp [Side.sign]]; exact ha
  obtain ⟨u, hu, e, -, e', hr⟩ := rho_spec hx hy hl h0
  rw [← ray_len hy (sh_mem hx hy hl (some s) hu) hr e']
  have h1 := (shift_spec (arc_all hx (some s)) (arc_all hy (some s)) (total_eq hx hy hl (some s)) hu).2
  refine h1.trans ((ray_len hx hu h0 e).trans ?_)
  rw [abs_mul, Lib.N14_1.abs_sign, one_mul, abs_of_nonneg ha]

/-- The measures on the real line correspond. -/
theorem rho_map : x.ray.map (rho x y) = y.ray := by
  have hc : Continuous (rho x y) := (rho_mono hx hy hl).monotone.continuous_of_surjective (rho_onto hx hy hl)
  have hray : ∀ s : Side, MeasurableSet s.ray := fun s => (Lib.N3_2.ray_open s).measurableSet
  -- a set of reals, cut into its parts on the two rays
  have cut : ∀ {x : Weld}, Weldable2 x → ∀ {A : Set ℝ}, MeasurableSet A →
      x.ray A = x.ray (A ∩ Side.left.ray) + x.ray (A ∩ Side.right.ray) := by
    intro x hx A hA
    have hd : Disjoint (A ∩ Side.left.ray) (A ∩ Side.right.ray) := by
      refine disjoint_left.2 fun a h h' => ?_
      have h1 : 0 < Side.left.sign * a := h.2
      have h2 : 0 < Side.right.sign * a := h'.2
      simp only [Side.sign] at h1 h2; linarith
    rw [← measure_union hd (hA.inter (hray _))]
    refine le_antisymm ?_ (measure_mono (union_subset inter_subset_left inter_subset_left))
    refine (measure_mono (t := (A ∩ Side.left.ray ∪ A ∩ Side.right.ray) ∪ {0}) fun a ha => ?_).trans
      ((measure_union_le _ _).trans (by rw [ray_atom hx, add_zero]))
    rcases lt_trichotomy a 0 with h | h | h
    · exact Or.inl (Or.inl ⟨ha, show 0 < Side.left.sign * a by simpa [Side.sign] using h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨ha, show 0 < Side.right.sign * a by simpa [Side.sign] using h⟩)
  have part : ∀ (s : Side) {B : Set ℝ}, MeasurableSet B →
      x.ray (rho x y ⁻¹' B ∩ s.ray) = y.ray (B ∩ s.ray) := by
    intro s B hB
    have hB' : MeasurableSet (realPt '' B) := emb_real.measurableSet_image' hB
    have inj : Function.Injective realPt := emb_real.injective
    have pre : ∀ A : Set ℝ, realPt ⁻¹' (realPt '' A ∩ s.physicalRay) = A ∩ s.ray := fun A => by
      rw [Side.physicalRay, ← image_inter inj, preimage_image_eq _ inj]
    have ho : ∀ z : Weld, (G z (some s)).run '' Ioo 0 1 = s.physicalRay := fun _ => ray_open s
    obtain ⟨h1, h2⟩ := glue_measure hx hy hl (some s)
    have h3 := congrArg (fun m : Measure Sph => m (realPt '' B)) h1
    rw [Measure.map_apply_of_aemeasurable h2 hB', Measure.restrict_apply hB', ho y, N_ray, pre] at h3
    rw [← h3, ho x, Measure.restrict_apply₀' ?_, N_ray]
    · congr 1
      ext a
      constructor
      · rintro ⟨ha, hs⟩
        exact ⟨⟨_, ha, (rho_glue hx hy hl a).symm⟩, a, hs, rfl⟩
      · rintro ⟨⟨b, hb, e⟩, a', hs, e'⟩
        obtain rfl : a' = a := inj e'
        rw [rho_glue hx hy hl] at e
        exact ⟨show rho x y a' ∈ B from inj e ▸ hb, hs⟩
    · exact (emb_real.measurableSet_image' (hray s)).nullMeasurableSet
  ext B hB
  rw [Measure.map_apply hc.measurable hB, cut hx (hc.measurable hB), cut hy hB, part _ hB, part _ hB]

/-- On the whole boundary of a piece the map of the arcs is the change of charts. -/
theorem glue_piece {J : Set ℕ} {P Q : ℕ → Piece} (h : Lists 2 x y s J P Q) {m : ℕ} (hm : m ∈ J) (r : ℝ) :
    glue x y ((P m).F (realPt r)) = (Q m).F (realPt r) := by
  have hp := h.left m hm
  have hq := h.right m hm
  have bank : ∀ t : Side, ∀ r > 0, glue x y ((P m).F (realPt (t.sign * r))) = (Q m).F (realPt (t.sign * r)) := by
    intro t r hr
    obtain ⟨p0, -, p2, -, -, pi, pf⟩ := (hp.2 t).2
    obtain ⟨-, -, -, -, -, -, qf⟩ := (hq.2 t).2
    rw [wall_eq] at pf qf
    have hu : (P m).u t r ∈ Ioo ((P m).a t) ((P m).b t) := pi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
    rw [pf r hr, qf r hr, glue_run hx hy hl _ ⟨p0.trans hu.1.le, hu.2.le.trans p2⟩, sh_bank hx hy hl h hm t hr]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have := bank .left (-r) (neg_pos.2 hr)
    simpa [Side.sign] using this
  · have hz : realPt 0 = pt 0 := by simp [realPt]
    rw [hz, (piece_in hp).1.2.1, (piece_in hq).1.2.1]
    have h1 := (sh_marks hx hy hl h hm s.opp).1
    rw [arc_opp] at h1
    rw [← h1]
    exact glue_run hx hy hl none ((contact_a hp).1 _)
  · have := bank .right r hr
    simpa [Side.sign] using this

/-- The measures on the chords correspond. -/
theorem glue_seam : x.seam.map (localCoord (glue x y)) = y.seam := by
  have hr : ∀ {x : Weld}, Weldable2 x →
      (N x none).restrict ((G x none).run '' Ioo 0 1) = x.seam.map pt := fun {x} hx => by
    refine Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 ?_)
    have := N_chord x (x.c.openTrace)ᶜ
    exact this.trans hx.seam_on
  obtain ⟨h1, h2⟩ := glue_measure hx hy hl none
  rw [hr hx] at h1 h2
  rw [hr hy] at h1
  have hv : Measurable value := Lib.N1_1.measurable_value
  have hp : Measurable pt := emb_pt.measurable
  have e := congrArg (Measure.map value) h1
  rw [AEMeasurable.map_map_of_aemeasurable hv.aemeasurable h2,
    AEMeasurable.map_map_of_aemeasurable (hv.comp_aemeasurable h2) hp.aemeasurable, Measure.map_map hv hp] at e
  exact e.trans Measure.map_id

end CriticalFK.P436
