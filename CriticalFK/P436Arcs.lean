import CriticalFK.P436Pieces

/-! P436, part 2: `MoT.S12E1` parts F, G for `S41.Weldable2`: contacts are at equal lengths. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)
open CriticalFK.S41 (Weldable2 bank PairRem)
open scoped ENNReal Classical

namespace CriticalFK.P436

variable {x y : Weld} {s : Side} {p p' q : Piece}

theorem arc_chord (hx : Weldable2 x) : Arc (N x none) (G x none) where
  simple := hx.simple
  atom z := by
    rw [N_chord]
    refine measure_mono_null (t := {value z}) ?_ (hx.seam_atom _)
    rintro w hw; rw [← show pt w = z from hw]; rfl
  pos t u h0 h1 h2 := by rw [N_chord]; exact hx.seam_pos t u h0 h1 h2
  fin u hu := by rw [N_chord]; exact hx.seam_fin u hu

theorem ray_atom (hx : Weldable2 x) (a : ℝ) : x.ray {a} = 0 := hx.ray_diffuse.1 a

theorem arc_ray (hx : Weldable2 x) (s : Side) : Arc (N x (some s)) (G x (some s)) where
  simple := ray_simple s
  atom z := by
    rw [N_ray]
    refine measure_mono_null (t := {(value z).re}) ?_ (ray_atom hx _)
    rintro w hw; rw [← show realPt w = z from hw]; simp [realPt, value, pt]
  pos t u h0 h1 h2 := by rw [N_ray]; exact ray_part_pos hx s h0 h1 h2
  fin u hu := by
    rw [N_ray]
    obtain ⟨Y, my, hY⟩ := ray_run s
    rcases le_or_gt u 0 with h0 | h0
    · show x.ray (realPt ⁻¹' ((rayCurve s).run '' Ioo 0 u)) < ⊤
      rw [Ioo_eq_empty (not_lt.2 h0)]; simp
    · refine (measure_mono ?_).trans_lt (hx.ray_fin s (Y u))
      rintro a ⟨v, hv, e⟩
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu⟩
      refine ⟨Y v, ⟨(hY v hv').1, (my hv' ⟨h0, hu⟩ hv.2).le⟩, ?_⟩
      exact Lib.N4_5D.realPt_inj ((hY v hv').2.symm.trans e)

theorem arc_all (hx : Weldable2 x) (i : Option Side) : Arc (N x i) (G x i) := by
  cases i
  exacts [arc_chord hx, arc_ray hx _]

/-- The bank of a piece is the restriction of the measure of the wall. -/
theorem bank_wall (hx : Weldable2 x) (hp : PieceOf x s p) (t : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0)
    (hm : MeasurableSet B) : bank 2 (chg 2 hWin (localCoord p.F) x.h) t B =
      N x (arcOf s t) ((G x (arcOf s t)).run '' (p.u t '' B)) := by
  obtain ⟨-, -, -, -, -, -, hf⟩ := (hp.2 t).2
  rw [wall_eq] at hf
  have e : p.F '' (realPt '' raySet t B) = (G x (arcOf s t)).run '' (p.u t '' B) := by
    rw [raySet, image_image, image_image, image_image]
    exact image_congr fun r hr => hf r (hB hr)
  rcases side_cases s t with rfl | rfl
  · rw [hx.outer _ p hp B hB hm, arc_self, N_ray, ← arc_self, ← e]; rfl
  · rw [hx.inner s p hp B hB hm, arc_opp, N_chord, ← arc_opp s, ← e]; rfl

theorem bank_part (hx : Weldable2 x) (hp : PieceOf x s p) (t : Side) {r : ℝ} (hr : 0 < r) :
    bank 2 (chg 2 hWin (localCoord p.F) x.h) t (Ioo 0 r) =
      N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo (p.a t) (p.u t r)) := by
  rw [bank_wall hx hp t Ioo_subset_Ioi_self measurableSet_Ioo]
  obtain ⟨-, -, -, -, hm, hi, -⟩ := (hp.2 t).2
  congr 2
  ext v; constructor
  · rintro ⟨r', hr', rfl⟩
    have : p.u t r' ∈ Ioo (p.a t) (p.b t) := hi ▸ mem_image_of_mem _ (show r' ∈ Ioi (0 : ℝ) from hr'.1)
    exact ⟨this.1, hm hr'.1 hr hr'.2⟩
  · intro hv
    have h1 : p.u t r ∈ Ioo (p.a t) (p.b t) := hi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
    obtain ⟨r', hr', rfl⟩ : v ∈ p.u t '' Ioi 0 := hi ▸ ⟨hv.1, hv.2.trans h1.2⟩
    exact ⟨r', ⟨hr', (hm.lt_iff_lt hr' hr).1 hv.2⟩, rfl⟩

theorem bank_total (hx : Weldable2 x) (hp : PieceOf x s p) (t : Side) :
    bank 2 (chg 2 hWin (localCoord p.F) x.h) t (Ioi 0) =
      N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo (p.a t) (p.b t)) := by
  rw [bank_wall hx hp t Subset.rfl measurableSet_Ioi, (hp.2 t).2.2.2.2.2.2.1]

theorem contact_one (hx : Weldable2 x) (s : Side) : Contact x s fun _ => 1 :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, (show x.c.run 1 = pole from hx.chord.2.1).trans (ray_one s).symm⟩

theorem contact_order (hx : Weldable2 x) {w w' : Side → ℝ} (h : Contact x s w) (h' : Contact x s w') (t : Side) :
    w t < w' t ↔ w s.opp < w' s.opp := by
  rcases side_cases s t with rfl | rfl
  · exact (contact_lt hx (h.1 _) (h'.1 _) (h.1 _) (h'.1 _) h.2 h'.2).symm
  · rfl

/-- The contacts have measure zero, for both measures. -/
theorem contact_null (hx : Weldable2 x) (s : Side) :
    N x none (shore s) = 0 ∧ N x (some s) x.c.trace = 0 := by
  refine ⟨?_, by rw [N_ray]; exact hx.contact_ray⟩
  rw [N_chord]
  refine measure_mono_null (fun z hz => ?_) hx.contact_seam
  rcases shore_cases hz with h | ⟨a, -, h⟩
  · exact absurd h (OnePoint.coe_ne_infty z)
  · show z.im = 0
    rw [OnePoint.coe_injective h, Complex.ofReal_im]

theorem same_times (hx : Weldable2 x) (hp : PieceOf x s p) (hq : PieceOf x s q) (h : p.U = q.U) :
    p.a = q.a ∧ p.b = q.b := by
  obtain ⟨-, -, -, -, -, h1⟩ := determined
    (goodWalls_chord (c := fun _ => x.c) hx.simple (fun s => hx.order s) _) hp hq h
    (fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e)
  exact h1

/-- **Formula (eq:contact).** At a contact the length on the chord and the length on the ray are the sums of the
lengths of the pieces before it. -/
theorem contact_sum (hx : Weldable2 x) {J : Set ℕ} {P : ℕ → Piece} (hP : ∀ m ∈ J, PieceOf x s (P m))
    (hall : ∀ p', PieceOf x s p' → ∃ m ∈ J, (P m).U = p'.U) (hinj : InjOn (fun m => (P m).U) J)
    {w : Side → ℝ} (hw : Contact x s w) (t : Side) :
    len (N x (arcOf s t)) (G x (arcOf s t)) (w t) = ∑' i : {i : J // (P i).a s.opp < w s.opp},
      N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo ((P i).a t) ((P i).b t)) := by
  have hle : ∀ {w w' : Side → ℝ}, Contact x s w → Contact x s w' → ∀ t, (w t ≤ w' t ↔ w s.opp ≤ w' s.opp) :=
    fun h h' t => by rw [← not_lt, ← not_lt, contact_order hx h' h t]
  have hPi : ∀ i : J, PieceOf x s (P i) := fun i => hP i i.2
  have hgap : ∀ {w : Side → ℝ}, Contact x s w → ∀ i : J, w s.opp ≤ (P i).a s.opp ∨ (P i).b s.opp ≤ w s.opp := by
    intro w hw i
    by_contra! h
    exact chord_gap hx (hPi i) h (hw.2 ▸ ray_mem_shore s (hw.1 s))
  have h := len_sum (K := N x (arcOf s t)) (arc_all hx (arcOf s t)).simple (ι := J) (a := fun i => (P i).a t)
    (b := fun i => (P i).b t) (t := w t) (fun i => (mem_times (hPi i)).1) (fun i => (mem_times (hPi i)).2.2)
    (fun i j hij => ?_) (hw.1 t) (fun i hi => ?_) ?_
  · rw [h]
    exact (Equiv.subtypeEquivRight fun i : J => contact_order hx (contact_a (hPi i)) hw t).tsum_eq
      (fun i : {i : J // (P i).a s.opp < w s.opp} =>
        N x (arcOf s t) ((G x (arcOf s t)).run '' Ioo ((P i).a t) ((P i).b t)))
  · -- different pieces have disjoint intervals
    refine disjoint_left.2 fun u hu hu' => ?_
    rcases hgap (contact_a (hPi i)) j with h1 | h1
    · rcases hgap (contact_b (hPi i)) j with h2 | h2
      · have h3 := (hle (contact_b (hPi i)) (contact_a (hPi j)) t).2 h2
        exact absurd (hu.2.trans_le h3) hu'.1.not_gt
      · -- both contain a time close to the first mark of `j`
        have h4 : (P i).U = (P j).U := by
          obtain ⟨v, hv⟩ := nonempty_Ioo.2 (mem_times (t := s.opp) (hPi j)).2.1
          exact piece_overlap hx (hPi i) (hPi j) ⟨h1.trans_lt hv.1, hv.2.trans_le h2⟩ hv
        exact hij (Subtype.ext (hinj i.2 j.2 h4))
    · have h3 := (hle (contact_b (hPi j)) (contact_a (hPi i)) t).2 h1
      exact absurd (hu'.2.trans_le h3) hu.1.not_gt
  · rcases hgap hw i with h1 | h1
    · exact absurd hi.1 (not_lt.2 ((hle hw (contact_a (hPi i)) t).2 h1))
    · exact absurd hi.2 (not_lt.2 ((hle (contact_b (hPi i)) hw t).2 h1))
  · -- the rest are contacts
    have hsub : ∀ {u}, u ∈ {u ∈ Ioo 0 (w t) | ∀ i : J, u ∉ Ioo ((P i).a t) ((P i).b t)} →
        u ∈ Icc (0 : ℝ) 1 ∧ ¬ ∃ p', PieceOf x s p' ∧ u ∈ Ioo (p'.a t) (p'.b t) := by
      rintro u ⟨hu, hn⟩
      refine ⟨⟨hu.1.le, hu.2.le.trans (hw.1 t).2⟩, ?_⟩
      rintro ⟨p', hp', hu'⟩
      obtain ⟨m, hm, e⟩ := hall p' hp'
      obtain ⟨e1, e2⟩ := same_times hx (hP m hm) hp' e
      exact hn ⟨m, hm⟩ (by rw [e1, e2]; exact hu')
    rcases side_cases s t with rfl | rfl
    · rw [arc_self]
      refine measure_mono_null ?_ (contact_null hx t).2
      rintro _ ⟨u, hu, rfl⟩
      by_contra hc
      exact (hsub hu).2 (ray_cover hx (hsub hu).1 hc)
    · rw [arc_opp]
      refine measure_mono_null ?_ (contact_null hx s).1
      rintro _ ⟨u, hu, rfl⟩
      by_contra hc
      exact (hsub hu).2 (chord_cover hx (hsub hu).1 hc)

variable {J : Set ℕ} {P Q : ℕ → Piece}

theorem exists_lists (hx : Weldable2 x) (hy : Weldable2 y) (h : x.sides 2 = y.sides 2) (s : Side) :
    ∃ J P Q, Lists 2 x y s J P Q := by
  obtain ⟨J, P, Q, h1, h2, h3, h4, h5, h6⟩ := match_lists hx hy h s
  exact ⟨J, P, Q, fun m hm => (h1 m hm).1, fun m hm => (h1 m hm).2.1, fun m hm => (h1 m hm).2.2, h2, h3, h4, h5, h6⟩

/-- Contacts with the same pieces before them are at the same lengths, on both walls. -/
theorem sum_eq (hx : Weldable2 x) (hy : Weldable2 y) (h : Lists 2 x y s J P Q) {w w' : Side → ℝ}
    (hw : Contact x s w) (hw' : Contact y s w')
    (he : ∀ m ∈ J, (P m).a s.opp < w s.opp ↔ (Q m).a s.opp < w' s.opp) (t : Side) :
    len (N x (arcOf s t)) (G x (arcOf s t)) (w t) = len (N y (arcOf s t)) (G y (arcOf s t)) (w' t) := by
  rw [contact_sum hx h.left h.allL h.injL hw t, contact_sum hy h.right h.allR h.injR hw' t]
  rw [← (Equiv.subtypeEquivRight fun i : J => he i i.2).tsum_eq
    (fun i : {i : J // (Q i).a s.opp < w' s.opp} =>
      N y (arcOf s t) ((G y (arcOf s t)).run '' Ioo ((Q i).a t) ((Q i).b t)))]
  refine tsum_congr fun i => ?_
  rw [← bank_total hx (h.left _ i.1.2) t, h.field _ i.1.2, bank_total hy (h.right _ i.1.2) t]
  rfl

theorem total_eq (hx : Weldable2 x) (hy : Weldable2 y) (h : ∀ s, ∃ J P Q, Lists 2 x y s J P Q)
    (i : Option Side) : len (N x i) (G x i) 1 = len (N y i) (G y i) 1 := by
  have key : ∀ s t, len (N x (arcOf s t)) (G x (arcOf s t)) 1 = len (N y (arcOf s t)) (G y (arcOf s t)) 1 := by
    intro s t
    obtain ⟨J, P, Q, hl⟩ := h s
    refine sum_eq hx hy hl (contact_one hx s) (contact_one hy s) (fun m hm => ?_) t
    exact iff_of_true ((mem_times (hl.left m hm)).2.1.trans_le (mem_times (hl.left m hm)).2.2)
      ((mem_times (hl.right m hm)).2.1.trans_le (mem_times (hl.right m hm)).2.2)
  cases i with
  | none => have := key .left .right; rwa [show Side.right = Side.left.opp from rfl, arc_opp] at this
  | some s => have := key s s; rwa [arc_self] at this

variable (hx : Weldable2 x) (hy : Weldable2 y) (hl : ∀ s, ∃ J P Q, Lists 2 x y s J P Q)
include hx hy hl

theorem sh_eq (i : Option Side) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : len (N x i) (G x i) t = len (N y i) (G y i) t') : sh x y i t = t' :=
  shift_eq (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i) ht ht' e

theorem sh_mono (i : Option Side) : StrictMonoOn (sh x y i) (Icc 0 1) :=
  shift_mono (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i)

theorem sh_mem (i : Option Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sh x y i t ∈ Icc (0 : ℝ) 1 :=
  (shift_spec (arc_all hx i) (arc_all hy i) (total_eq hx hy hl i) ht).1

/-- The marks of the pieces correspond. -/
theorem sh_marks (h : Lists 2 x y s J P Q) {m : ℕ} (hm : m ∈ J) (t : Side) :
    sh x y (arcOf s t) ((P m).a t) = (Q m).a t ∧ sh x y (arcOf s t) ((P m).b t) = (Q m).b t := by
  have hp := h.left m hm
  have hq := h.right m hm
  have ha := sum_eq hx hy h (contact_a hp) (contact_a hq) (fun m' hm' => h.ord m' hm' m hm) t
  refine ⟨sh_eq hx hy hl _ ((contact_a hp).1 t) ((contact_a hq).1 t) ha,
    sh_eq hx hy hl _ ((contact_b hp).1 t) ((contact_b hq).1 t) ?_⟩
  have h1 := mem_times (t := t) hp
  have h2 := mem_times (t := t) hq
  rw [len_add (arc_all hx _) h1.1 h1.2.1.le h1.2.2, len_add (arc_all hy _) h2.1 h2.2.1.le h2.2.2, ha,
    ← bank_total hx hp t, h.field m hm, bank_total hy hq t]

/-- The points of the banks correspond. -/
theorem sh_bank (h : Lists 2 x y s J P Q) {m : ℕ} (hm : m ∈ J) (t : Side) {r : ℝ} (hr : 0 < r) :
    sh x y (arcOf s t) ((P m).u t r) = (Q m).u t r := by
  have hp := h.left m hm
  have hq := h.right m hm
  have ha := sum_eq hx hy h (contact_a hp) (contact_a hq) (fun m' hm' => h.ord m' hm' m hm) t
  have mem : ∀ {x : Weld} {p : Piece}, PieceOf x s p → p.u t r ∈ Ioo (p.a t) (p.b t) := fun hp =>
    (hp.2 t).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
  have h1 := mem_times (t := t) hp
  have h2 := mem_times (t := t) hq
  have m1 := mem hp
  have m2 := mem hq
  refine sh_eq hx hy hl _ ⟨h1.1.trans m1.1.le, m1.2.le.trans h1.2.2⟩ ⟨h2.1.trans m2.1.le, m2.2.le.trans h2.2.2⟩ ?_
  rw [len_add (arc_all hx _) h1.1 m1.1.le (m1.2.le.trans h1.2.2),
    len_add (arc_all hy _) h2.1 m2.1.le (m2.2.le.trans h2.2.2), ha,
    ← bank_part hx hp t hr, h.field m hm, bank_part hy hq t hr]

/-- **The length preserving maps agree at the intersections** of the chord with a ray. -/
theorem contact_transfer {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : x.c.run t = (rayCurve s).run v) :
    y.c.run (sh x y none t) = (rayCurve s).run (sh x y (some s) v) := by
  obtain ⟨J, P, Q, h⟩ := hl s
  have hmono := sh_mono hx hy hl none
  have ht' := sh_mem hx hy hl none ht
  have hmark : ∀ m ∈ J, sh x y none ((P m).a s.opp) = (Q m).a s.opp ∧
      sh x y none ((P m).b s.opp) = (Q m).b s.opp := fun m hm => by
    have := sh_marks hx hy hl h hm s.opp; rwa [arc_opp] at this
  have hshore : y.c.run (sh x y none t) ∈ shore s := by
    by_contra hn
    obtain ⟨q', hq', hu⟩ := chord_cover hy ht' hn
    obtain ⟨m, hm, hU⟩ := h.allR q' hq'
    obtain ⟨e1, e2⟩ := same_times hy (h.right m hm) hq' hU
    rw [← e1, ← e2, ← (hmark m hm).1, ← (hmark m hm).2] at hu
    have hp := h.left m hm
    refine chord_gap hx hp ⟨(hmono.lt_iff_lt ((contact_a hp).1 _) ht).1 hu.1,
      (hmono.lt_iff_lt ht ((contact_b hp).1 _)).1 hu.2⟩ (e ▸ ray_mem_shore s hv)
  obtain ⟨v', hv', e'⟩ := ray_time hshore
  -- the two contacts, as times on both walls
  have hso : s.opp ≠ s := by cases s <;> simp [Side.opp]
  let w : Side → ℝ := fun r => if r = s then v else t
  let w' : Side → ℝ := fun r => if r = s then v' else sh x y none t
  have w1 : w s = v := ite_eq_left rfl
  have w2 : w s.opp = t := ite_eq_right hso
  have w1' : w' s = v' := ite_eq_left rfl
  have w2' : w' s.opp = sh x y none t := ite_eq_right hso
  have hw : Contact x s w := ⟨fun r => by
    rcases side_cases s r with rfl | rfl
    exacts [w1 ▸ hv, w2 ▸ ht], by rw [w1, w2, e]⟩
  have hw' : Contact y s w' := ⟨fun r => by
    rcases side_cases s r with rfl | rfl
    exacts [w1' ▸ hv', w2' ▸ ht'], by rw [w1', w2', e']⟩
  have h3 := sum_eq hx hy h hw hw' (fun m hm => by
    rw [w2, w2', ← (hmark m hm).1]
    exact (hmono.lt_iff_lt ((contact_a (h.left m hm)).1 _) ht).symm) s
  rw [arc_self, w1, w1'] at h3
  rw [← e', sh_eq hx hy hl (some s) hv hv' h3]

end CriticalFK.P436
