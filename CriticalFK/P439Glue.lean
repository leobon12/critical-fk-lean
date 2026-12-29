import CriticalFK.P439Arcs

/-! P439, part 5: the map of the three arcs. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 hiding Lists agree arc_all arc_chord arc_ray bank_part bank_total bank_wall chord_cover chord_gap contact_lt contact_null contact_one contact_order contact_sum contact_transfer exists_lists exists_pocket glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero good match_lists piece_order piece_overlap piece_pocket pocket_piece ray_atom ray_cover ray_len ray_part_pos rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero same_times sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero side_unique sum_eq total_eq
open CriticalFK.P436 hiding agree contact_transfer exists_lists glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero match_lists ray_len rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero sum_eq total_eq
open IGBlueprint.Lib.N5_3Fin (shore contacts height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)
open CriticalFK.S41 (Weldable2 bank PairRem)
open scoped ENNReal Classical

namespace CriticalFK.P439

variable {x y : Weld} {s : Side} {p p' q : Piece}

variable (hx : Weldable2 x) (hy : Weldable2 y) (hl : ∀ s, ∃ J P Q, Lists x y s J P Q)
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
  have hl' : ∀ s, ∃ J P Q, Lists y x s J P Q := fun s => by
    obtain ⟨J, P, Q, h⟩ := hl s; exact ⟨J, Q, P, h.symm⟩
  rw [arcs_eq] at hz
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
  rw [glue_run hx hy hl i hu, glue_run hy hx hl' i (sh_mem hx hy hl i hu)]
  exact congrArg _ (shift_shift (arc_all hy i) (arc_all hx i) (total_eq hx hy hl i).symm hu)

theorem glue_bij : BijOn (glue x y) (arcs x) (arcs y) := by
  have hl' : ∀ s, ∃ J P Q, Lists y x s J P Q := fun s => by
    obtain ⟨J, P, Q, h⟩ := hl s; exact ⟨J, Q, P, h.symm⟩
  exact ⟨glue_maps hx hy hl, fun a ha b hb e => by
    rw [← glue_inv hx hy hl ha, ← glue_inv hx hy hl hb, e],
    fun z hz => ⟨glue y x z, glue_maps hy hx hl' hz, glue_inv hy hx hl' hz⟩⟩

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
  rw [← P436.ray_len hy (sh_mem hx hy hl (some s) hu) hr e']
  have h1 := (shift_spec (arc_all hx (some s)) (arc_all hy (some s)) (total_eq hx hy hl (some s)) hu).2
  refine h1.trans ((P436.ray_len hx hu h0 e).trans ?_)
  rw [abs_mul, Lib.N14_1.abs_sign, one_mul, abs_of_nonneg ha]

/-- On the bank of a piece the map of the arcs goes to the point at the same length. -/
theorem glue_piece {J : Set ℕ} {P Q : ℕ → Piece} (h : Lists x y s J P Q) {m : ℕ} (hm : m ∈ J) (t : Side) {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r')
    (e : bank 2 (chg 2 hWin (localCoord (P m).F) x.h) t (Ioo 0 r) = bank 2 (chg 2 hWin (localCoord (Q m).F) y.h) t (Ioo 0 r')) :
    glue x y ((P m).F (realPt (t.sign * r))) = (Q m).F (realPt (t.sign * r')) := by
  have hp := h.left m hm
  have hq := h.right m hm
  obtain ⟨p0, -, p2, -, -, pi, pf⟩ := (hp.2 t).2
  obtain ⟨-, -, -, -, -, -, qf⟩ := (hq.2 t).2
  rw [wall_eq] at pf qf
  have hu : (P m).u t r ∈ Ioo ((P m).a t) ((P m).b t) := pi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
  rw [pf r hr, qf r' hr', glue_run hx hy hl _ ⟨p0.trans hu.1.le, hu.2.le.trans p2⟩, sh_bank hx hy hl h hm t hr hr' e]

/-- The two ends of a piece go to the two ends. -/
theorem glue_end {J : Set ℕ} {P Q : ℕ → Piece} (h : Lists x y s J P Q) {m : ℕ} (hm : m ∈ J) :
    glue x y ((P m).F (pt 0)) = (Q m).F (pt 0) ∧ glue x y ((P m).F pole) = (Q m).F pole := by
  have hp := h.left m hm
  have hq := h.right m hm
  have h1 := sh_marks hx hy hl h hm s.opp
  rw [arc_opp] at h1
  rw [(piece_in hp).1.2.1, (piece_in hq).1.2.1, (piece_in hp).1.2.2, (piece_in hq).1.2.2, ← h1.1, ← h1.2]
  exact ⟨glue_run hx hy hl none ((contact_a hp).1 _), glue_run hx hy hl none ((contact_b hp).1 _)⟩

end CriticalFK.P439
