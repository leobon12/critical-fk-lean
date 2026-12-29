import CriticalFK.P144Access
import CriticalFK.P144Cover

/-! The folded hulls and the equivalence relation they generate: two points are related
exactly when they are equal, in one hull, or in two hulls folded together. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07 Lam

variable {v : CornerPath} {R : ℕ → ℝ} (hv : CornerRegular v) (h : RadiusBounds v R)

theorem excursion (hv : CornerRegular v) (a : Side) : Exc (contourHeight v a) (contourEnd v a) where
  pos := by linarith [P142.one_lt_end (a := a) hv]
  cont := P142.height_continuousOn hv
  zero := P142.height_zero
  last := P142.height_end hv
  nonneg u hu := by
    rcases hu.1.eq_or_lt with e | e
    · rw [← e, P142.height_zero]
    · rcases hu.2.eq_or_lt with e' | e'
      · rw [e', P142.height_end hv]
      · exact (P142.height_pos hv ⟨e, e'⟩).le

theorem direct_iff {u w : Occurrence v} : DirectLink v u w ↔
    u.val.1 = w.val.1 ∧ Lk (contourHeight v u.val.1) u.val.2 w.val.2 := by
  obtain ⟨⟨a, x⟩, hu⟩ := u
  obtain ⟨⟨b, y⟩, hw⟩ := w
  constructor
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    change a = b at h1
    subst h1
    exact ⟨rfl, h2, h3⟩

theorem hull_eq (u : Occurrence v) :
    classHull v u = hull (contourHeight v u.val.1) (contourEnd v u.val.1) u.val.2 := by
  unfold classHull hull
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := direct_iff.mp hw
    refine ⟨w.val.2, ⟨by rw [h1]; exact w.2, h2⟩, ?_⟩
    rw [h1]; rfl
  · rintro ⟨x, ⟨hx, hl⟩, rfl⟩
    exact ⟨⟨(u.val.1, x), hx⟩, direct_iff.mpr ⟨rfl, hl⟩, rfl⟩

theorem hull_congr {u w : Occurrence v} (hd : DirectLink v u w) : classHull v u = classHull v w := by
  unfold classHull
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, hz⟩; exact ⟨x, direct_trans (direct_symm hd) hx, hz⟩
  · rintro ⟨x, hx, hz⟩; exact ⟨x, direct_trans hd hx, hz⟩

theorem hull_norm {u : Occurrence v} {z : ℂ} (hz : z ∈ classHull v u) : ‖z‖ ≤ 1 := by
  rw [hull_eq] at hz; simpa using hull_subset _ hz

/-- Folded hull on the auxiliary sphere. -/
def fh (u : Occurrence v) : Set AuxiliarySphere :=
  (model hv h).sideMap u.val.1 '' classHull v u

theorem fh_congr {u w : Occurrence v} (hd : DirectLink v u w) : fh hv h u = fh hv h w := by
  rw [fh, fh, hull_congr hd, hd.1]

theorem occ_mem (u : Occurrence v) : (model hv h).occurrence u ∈ fh hv h u :=
  ⟨pt (contourEnd v u.val.1) u.val.2, subset_convexHull ℝ _ ⟨u, direct_refl u, rfl⟩, rfl⟩

theorem occ_eq {u w : Occurrence v} (he : (model hv h).occurrence u = (model hv h).occurrence w) :
    u = w ∨ Fold v u w := place_eq hv h (OnePoint.coe_injective he)

/-- A circle point in a hull is a label of that class. -/
theorem circle_label {u : Occurrence v} {z : ℂ} (hz : z ∈ classHull v u) (hn : ‖z‖ = 1) :
    ∃ w, DirectLink v u w ∧ z = pt (contourEnd v u.val.1) w.val.2 ∧
      (model hv h).sideMap u.val.1 z = (model hv h).occurrence w := by
  have hE := excursion hv u.val.1
  obtain ⟨x, hx, rfl⟩ := pt_surj hE.pos hn
  rw [hull_eq] at hz
  exact ⟨⟨(u.val.1, x), hx⟩, direct_iff.mpr ⟨rfl, lk_of_mem_hull hE u.2 hx hz⟩, rfl, rfl⟩

/-- Two folded hulls which meet are equal or meet in a folded label. -/
theorem fh_meet {u w : Occurrence v} {x : AuxiliarySphere} (h1 : x ∈ fh hv h u)
    (h2 : x ∈ fh hv h w) : DirectLink v u w ∨ ∃ p q, DirectLink v u p ∧ Fold v p q ∧
      DirectLink v q w ∧ (model hv h).occurrence p = x := by
  obtain ⟨z, hz, rfl⟩ := h1
  obtain ⟨z', hz', he⟩ := h2
  have inner : u.val.1 = w.val.1 ∧ z = z' → DirectLink v u w := by
    rintro ⟨ha, rfl⟩
    have hE := excursion hv u.val.1
    rw [hull_eq] at hz hz'
    rw [← ha] at hz'
    exact direct_iff.mpr ⟨ha, hull_disjoint hE u.2 (by rw [ha]; exact w.2) hz hz'⟩
  rcases (hull_norm hz).lt_or_eq with n1 | n1
  · exact .inl (inner (inner_unique hv h n1 (hull_norm hz') he.symm))
  rcases (hull_norm hz').lt_or_eq with n2 | n2
  · have := inner_unique hv h n2 (hull_norm hz) he
    exact .inl (inner ⟨this.1.symm, this.2.symm⟩)
  obtain ⟨p, hp, _, hpe⟩ := circle_label hv h hz n1
  obtain ⟨q, hq, _, hqe⟩ := circle_label hv h hz' n2
  rcases occ_eq hv h (hpe.symm.trans (he.symm.trans hqe)) with e | e
  · subst e
    exact .inl (direct_trans hp (direct_symm hq))
  · exact .inr ⟨p, q, hp, e, direct_symm hq, hpe.symm⟩

theorem occ_in {u w : Occurrence v} (hw : (model hv h).occurrence w ∈ fh hv h u) :
    ∃ p, DirectLink v u p ∧ (p = w ∨ Fold v p w) := by
  rcases fh_meet hv h hw (occ_mem hv h w) with e | ⟨p, q, hp, _, _, he⟩
  · exact ⟨w, e, .inl rfl⟩
  · exact ⟨p, hp, occ_eq hv h he⟩

def FoldE (v : CornerPath) (u w : Occurrence v) : Prop := u = w ∨ Fold v u w

def Rel (x y : AuxiliarySphere) : Prop :=
  x = y ∨ ∃ u w, FoldE v u w ∧ x ∈ fh hv h u ∧ y ∈ fh hv h w

theorem foldE_symm {u w : Occurrence v} (hf : FoldE v u w) : FoldE v w u := by
  rcases hf with rfl | hf
  · exact .inl rfl
  · exact .inr (fold_symm hf)

theorem rel_symm {x y : AuxiliarySphere} (hr : Rel hv h x y) : Rel hv h y x := by
  rcases hr with rfl | ⟨u, w, hf, hx, hy⟩
  · exact .inl rfl
  · exact .inr ⟨w, u, foldE_symm hf, hy, hx⟩

theorem rel_trans (hp : Polarity v) {x y z : AuxiliarySphere} (h1 : Rel hv h x y)
    (h2 : Rel hv h y z) : Rel hv h x z := by
  rcases h1 with rfl | ⟨u, w, hf, hx, hy⟩
  · exact h2
  rcases h2 with rfl | ⟨u', w', hf', hy', hz⟩
  · exact .inr ⟨u, w, hf, hx, hy⟩
  right
  rcases fh_meet hv h hy hy' with e | ⟨p, q, hwp, hpq, hqu, _⟩
  · rcases hf with rfl | hf
    · exact ⟨u', w', hf', by rwa [← fh_congr hv h e], hz⟩
    · rcases hf' with rfl | hf'
      · exact ⟨u, w, .inr hf, hx, by rwa [fh_congr hv h e]⟩
      · exact ⟨u, w', .inr (fold_direct_fold hv hp.1 hf e hf'), hx, hz⟩
  · -- replace `u, w` by a fold from the hull of `x` to `q`
    have step : ∃ u1, Fold v u1 q ∧ x ∈ fh hv h u1 := by
      rcases hf with rfl | hf
      · exact ⟨p, hpq, by rwa [← fh_congr hv h hwp]⟩
      · exact ⟨u, fold_direct_fold hv hp.1 hf hwp hpq, hx⟩
    obtain ⟨u1, hu1, hx1⟩ := step
    rcases hf' with rfl | hf'
    · exact ⟨u1, q, .inr hu1, hx1, by rwa [fh_congr hv h hqu]⟩
    · exact ⟨u1, w', .inr (fold_direct_fold hv hp.1 hu1 hqu hf'), hx1, hz⟩

theorem generator_rel {x y : AuxiliarySphere} (hg : HullGenerator v (model hv h) x y) :
    Rel hv h x y := by
  rcases hg with ⟨u, hx, hy⟩ | ⟨u, w, hc, rfl, rfl⟩
  · exact .inr ⟨u, u, .inl rfl, hx, hy⟩
  · rcases hc with hd | hf
    · exact .inr ⟨u, u, .inl rfl, occ_mem hv h u, by rw [fh_congr hv h hd]; exact occ_mem hv h w⟩
    · exact .inr ⟨u, w, .inr hf, occ_mem hv h u, occ_mem hv h w⟩

/-- The generated equivalence relation, with chains of bounded length. -/
theorem setoid_iff (hp : Polarity v) (x y : AuxiliarySphere) :
    (auxiliarySetoid v (model hv h)).r x y ↔ Rel hv h x y := by
  constructor
  · intro hr
    change Relation.EqvGen _ x y at hr
    induction hr with
    | rel x y hg => exact generator_rel hv h hg
    | refl x => exact .inl rfl
    | symm x y _ ih => exact rel_symm hv h ih
    | trans x y z _ _ ih1 ih2 => exact rel_trans hv h hp ih1 ih2
  · rintro (rfl | ⟨u, w, hf, hx, hy⟩)
    · exact Relation.EqvGen.refl x
    · refine .trans _ _ _ (.rel _ _ (.inl ⟨u, hx, occ_mem hv h u⟩))
        (.trans _ _ _ ?_ (.rel _ _ (.inl ⟨w, occ_mem hv h w, hy⟩)))
      rcases hf with rfl | hf
      · exact .refl _
      · exact .rel _ _ (.inr ⟨u, w, .inr hf, rfl, rfl⟩)

/-- On labels the relation is the contact relation. -/
theorem setoid_contact (hp : Polarity v) (u w : Occurrence v) :
    (auxiliarySetoid v (model hv h)).r ((model hv h).occurrence u) ((model hv h).occurrence w) ↔
      Contact v u w := by
  have foldE_contact : ∀ {u w : Occurrence v}, FoldE v u w → Contact v u w := by
    rintro u w (rfl | hf)
    · exact .refl _
    · exact .rel _ _ (.inr hf)
  constructor
  · intro hr
    rcases (setoid_iff hv h hp _ _).mp hr with he | ⟨u', w', hf, hu, hw⟩
    · exact foldE_contact (occ_eq hv h he)
    · obtain ⟨p, hp1, hp2⟩ := occ_in hv h hu
      obtain ⟨q, hq1, hq2⟩ := occ_in hv h hw
      exact .trans _ _ _ (.symm _ _ (foldE_contact hp2)) (.trans _ _ _
        (.symm _ _ (.rel _ _ (.inl hp1))) (.trans _ _ _ (foldE_contact hf)
          (.trans _ _ _ (.rel _ _ (.inl hq1)) (foldE_contact hq2))))
  · intro hc
    change Relation.EqvGen _ _ _
    induction hc with
    | rel u w hg => exact .rel _ _ (.inr ⟨u, w, hg, rfl, rfl⟩)
    | refl u => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ### Closedness -/

theorem incidence_compact : IsCompact {p : AuxiliarySphere × Occurrence v | p.1 ∈ fh hv h p.2} := by
  have hside : ∀ a : Side, IsCompact {q : ℂ × ℝ | q.2 ∈ Icc 0 (contourEnd v a) ∧
      q.1 ∈ hull (contourHeight v a) (contourEnd v a) q.2} := by
    intro a
    apply ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_Icc (a := 0) (b := contourEnd v a))).of_isClosed_subset
        (closed_hull (excursion hv a))
    exact fun q hq => ⟨hull_subset _ hq.2, hq.1⟩
  have he : {p : AuxiliarySphere × Occurrence v | p.1 ∈ fh hv h p.2} =
      ⋃ a : Side, (fun q : {q : ℂ × ℝ | q.2 ∈ Icc 0 (contourEnd v a) ∧
        q.1 ∈ hull (contourHeight v a) (contourEnd v a) q.2} =>
          ((model hv h).sideMap a q.val.1, sideOccurrence v a ⟨q.val.2, q.2.1⟩)) '' univ := by
    ext p
    simp only [mem_iUnion, image_univ, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hzp⟩
      rw [hull_eq] at hz
      exact ⟨p.2.val.1, ⟨(z, p.2.val.2), p.2.2, hz⟩, Prod.ext hzp rfl⟩
    · rintro ⟨a, ⟨⟨z, x⟩, hx, hz⟩, rfl⟩
      exact ⟨z, by rw [hull_eq]; exact hz, rfl⟩
  rw [he]
  refine isCompact_iUnion fun a => ?_
  haveI := isCompact_iff_compactSpace.mp (hside a)
  apply isCompact_univ.image
  refine Continuous.prodMk ?_ ((continuous_sideOccurrence a).comp
    ((continuous_subtype_val.snd).subtype_mk _))
  exact (side_continuous hv h a).comp_continuous continuous_subtype_val.fst
    fun q => hull_subset _ q.2.2

theorem rel_closed (hp : Polarity v) : IsClosed {p : AuxiliarySphere × AuxiliarySphere |
    (auxiliarySetoid v (model hv h)).r p.1 p.2} := by
  let I := {p : AuxiliarySphere × Occurrence v | p.1 ∈ fh hv h p.2}
  have hI : IsCompact I := incidence_compact hv h
  have hF : IsClosed {q : (AuxiliarySphere × Occurrence v) × (AuxiliarySphere × Occurrence v) |
      FoldE v q.1.2 q.2.2} :=
    (isClosed_eq continuous_fst.snd continuous_snd.snd).union
      ((fold_closed hv).preimage (continuous_fst.snd.prodMk continuous_snd.snd))
  have he : {p : AuxiliarySphere × AuxiliarySphere |
      (auxiliarySetoid v (model hv h)).r p.1 p.2} = {p | p.1 = p.2} ∪
      (fun q : (AuxiliarySphere × Occurrence v) × (AuxiliarySphere × Occurrence v) =>
        (q.1.1, q.2.1)) '' ((I ×ˢ I) ∩ {q | FoldE v q.1.2 q.2.2}) := by
    ext p
    rw [mem_ofPred_eq, setoid_iff hv h hp]
    constructor
    · rintro (e | ⟨u, w, hf, hx, hy⟩)
      · exact .inl e
      · exact .inr ⟨((p.1, u), (p.2, w)), ⟨⟨hx, hy⟩, hf⟩, rfl⟩
    · rintro (e | ⟨q, ⟨⟨hx, hy⟩, hf⟩, rfl⟩)
      · exact .inl e
      · exact .inr ⟨q.1.2, q.2.2, hf, hx, hy⟩
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    ((((hI.prod hI).inter_right hF).image (by fun_prop)).isClosed)

end CriticalFK.P144
