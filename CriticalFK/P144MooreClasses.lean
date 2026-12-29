import CriticalFK.P144Classes
import CriticalFK.P144Moore
import CriticalFK.P37FiniteHulls

/-! Every class is a point, one folded hull, or finitely many folded hulls through one
fold point; hence a proper connected compactum which does not separate the sphere. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07 Lam

variable {v : CornerPath} {R : ℕ → ℝ} (hv : CornerRegular v) (h : RadiusBounds v R)

include hv in
/-- Folded labels of one side which are directly linked are the same circle point. -/
theorem fold_direct_pt {u w : Occurrence v} (hf : Fold v u w) (hd : DirectLink v u w) :
    pt (contourEnd v u.val.1) u.val.2 = pt (contourEnd v u.val.1) w.val.2 := by
  have ha := hd.1
  have hL := (excursion hv u.val.1).pos
  rcases hf with ⟨t, ht, ht'⟩ | ⟨h1, h2⟩
  · by_cases hj : ∃ n, jumpEnumeration v n = some (t, u.val.1)
    · obtain ⟨n, hn⟩ := hj
      have hjump := ((P142.isJumpEnumeration.2 v).1 (t, u.val.1) |>.mpr ⟨n, hn⟩).2.2
      have hne : sideLeft v u.val.1 t ≠ sidePath v u.val.1 t := fun e => hjump (by
        simp [sideJump, e])
      obtain ⟨e1, e2⟩ := P142.height_tips (a := u.val.1) hv ht.1
      have hh : contourHeight v u.val.1 u.val.2 = contourHeight v u.val.1 w.val.2 := by
        have := hd.2.1
        simp only [occurrenceHeight] at this
        rwa [← ha] at this
      have t2 := ht'.2
      rw [← ha] at t2
      rcases ht.2 with a1 | a1 <;> rcases t2 with a2 | a2
      · rw [a1, a2]
      · rw [a1, a2, e1, e2] at hh; exact absurd hh hne
      · rw [a1, a2, e1, e2] at hh; exact absurd hh.symm hne
      · rw [a1, a2]
    · push Not at hj
      have he := after_none hj
      have t2 := ht'.2
      rw [← ha, he] at t2
      have t1 := ht.2
      rw [he] at t1
      rw [t1.elim id id, t2.elim id id]
  · have k : ∀ x, x = 0 ∨ x = contourEnd v u.val.1 → pt (contourEnd v u.val.1) x = 1 := by
      rintro x (rfl | rfl)
      · exact pt_zero
      · exact pt_last hL
    have h2' := h2
    unfold IsTargetCopy at h2'
    rw [← ha] at h2'
    rw [k _ h1, k _ h2']

/-- The side chart is injective on every hull. -/
theorem side_injOn (u : Occurrence v) :
    InjOn ((model hv h).sideMap u.val.1) (classHull v u) := by
  intro z hz z' hz' he
  rcases (hull_norm hz).lt_or_eq with n1 | n1
  · exact (inner_unique hv h n1 (hull_norm hz') he).2
  rcases (hull_norm hz').lt_or_eq with n2 | n2
  · exact (inner_unique hv h n2 (hull_norm hz) he.symm).2.symm
  obtain ⟨p, hp, hzp, hpe⟩ := circle_label hv h hz n1
  obtain ⟨q, hq, hzq, hqe⟩ := circle_label hv h hz' n2
  rw [hzp, hzq]
  rcases occ_eq hv h (hpe.symm.trans (he.trans hqe)) with e | e
  · rw [e]
  · have := fold_direct_pt hv e (direct_trans (direct_symm hp) hq)
    rwa [← hp.1] at this

abbrev toS : AuxiliarySphere ≃ₜ P37.Sphere := P37.SphereModel.onePoint

theorem embedded (u : Occurrence v) : P37.IsEmbeddedHull (toS '' fh hv h u) := by
  have hE := excursion hv u.val.1
  have hc : IsCompact (classHull v u) := by rw [hull_eq]; exact compact_class_hull hE u.2
  refine ⟨classHull v u, ⟨_, subset_convexHull ℝ _ ⟨u, direct_refl u, rfl⟩⟩, hc,
    convex_convexHull ℝ _, fun z => toS ((model hv h).sideMap u.val.1 z.val), ?_, ?_⟩
  · have := isCompact_iff_compactSpace.mp hc
    have hcont : Continuous fun z : classHull v u => (model hv h).sideMap u.val.1 z.val :=
      (side_continuous hv h u.val.1).comp_continuous continuous_subtype_val
        fun z => by simpa using hull_norm z.2
    exact ((toS.continuous.comp hcont).isClosedEmbedding fun z w he =>
      Subtype.ext (side_injOn hv h u z.2 w.2 (toS.injective he))).isEmbedding
  · ext x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, ⟨z.val, z.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩

theorem infty_notin (u : Occurrence v) : (OnePoint.infty : AuxiliarySphere) ∉ fh hv h u := by
  rintro ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty _ hz

/-- The four conditions on a class. -/
def GoodSet (C : Set AuxiliarySphere) : Prop :=
  IsCompact C ∧ IsConnected C ∧ C ≠ univ ∧ IsConnected Cᶜ

theorem good_of_sphere {C : Set AuxiliarySphere} (h1 : IsCompact (toS '' C))
    (h2 : IsConnected (toS '' C)) (h3 : IsConnected (toS '' C)ᶜ) : GoodSet C := by
  have hC : toS.symm '' (toS '' C) = C := by
    rw [← image_comp]; simp
  have hC' : toS.symm '' (toS '' C)ᶜ = Cᶜ := by
    rw [image_compl_eq toS.symm.bijective, hC]
  refine ⟨hC ▸ h1.image toS.symm.continuous, hC ▸ h2.image _ toS.symm.continuous.continuousOn, ?_,
    hC' ▸ h3.image _ toS.symm.continuous.continuousOn⟩
  intro hu
  obtain ⟨x, hx⟩ := h3.nonempty
  apply hx
  rw [hu, image_univ]
  exact mem_range.mpr (toS.surjective x)

theorem good_singleton (x : AuxiliarySphere) : GoodSet {x} := by
  have hs : P37.IsEmbeddedHull (toS '' {x}) := by
    refine ⟨{0}, ⟨0, rfl⟩, isCompact_singleton, convex_singleton 0, fun _ => toS x, ?_, ?_⟩
    · have : Subsingleton ({0} : Set ℂ) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
      exact Topology.IsEmbedding.of_subsingleton _
    · have : Nonempty ({0} : Set ℂ) := ⟨⟨0, rfl⟩⟩
      rw [range_const, image_singleton]
  obtain ⟨z, hz, _⟩ := P37.Separation.third_point (toS x) (toS x)
  have := P37.embedded_hull_nonseparating hs z (by rwa [image_singleton])
  exact good_of_sphere this.1 this.2.1 this.2.2

/-- Finitely many hulls through one point. -/
theorem good_union {S : Set (Occurrence v)} (hS : S.Finite) (hne : S.Nonempty)
    (p : AuxiliarySphere) (hp : ∀ w ∈ S, p ∈ fh hv h w)
    (hint : ∀ w ∈ S, ∀ w' ∈ S, fh hv h w ≠ fh hv h w' → fh hv h w ∩ fh hv h w' ⊆ {p}) :
    GoodSet (⋃ w ∈ S, fh hv h w) := by
  let I : Set (Set P37.Sphere) := (fun w => toS '' fh hv h w) '' S
  have : Finite I := (hS.image _).to_subtype
  have hI := P37.finite_hulls_nonseparating (fun i : I => i.val)
    (by rintro ⟨_, w, _, rfl⟩; exact embedded hv h w) (toS p) (toS OnePoint.infty)
    (by rintro ⟨_, w, hw, rfl⟩; exact mem_image_of_mem _ (hp w hw))
    (by
      rintro ⟨_, w, _, rfl⟩ ⟨x, hx, hxe⟩
      exact infty_notin hv h w (toS.injective hxe ▸ hx))
    (by
      rintro ⟨_, w, hw, rfl⟩ ⟨_, w', hw', rfl⟩ hij
      have hne' : fh hv h w ≠ fh hv h w' := fun e => hij (Subtype.ext (by simp only [e]))
      show toS '' fh hv h w ∩ toS '' fh hv h w' ⊆ _
      rw [← image_inter toS.injective]
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_singleton_iff.mp (hint w hw w' hw' hne' hx)]
      rfl)
  have he : {toS p} ∪ ⋃ i : I, i.val = toS '' ⋃ w ∈ S, fh hv h w := by
    ext x
    constructor
    · rintro (rfl | hx)
      · obtain ⟨w, hw⟩ := hne
        exact ⟨p, mem_iUnion₂.mpr ⟨w, hw, hp w hw⟩, rfl⟩
      · obtain ⟨⟨_, w, hw, rfl⟩, y, hy, rfl⟩ := mem_iUnion.mp hx
        exact ⟨y, mem_iUnion₂.mpr ⟨w, hw, hy⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hy⟩ := mem_iUnion₂.mp hy
      exact .inr (mem_iUnion.mpr ⟨⟨_, w, hw, rfl⟩, y, hy, rfl⟩)
  rw [he] at hI
  exact good_of_sphere hI.1 hI.2.1 hI.2.2

theorem fold_self_of {u w : Occurrence v} (hf : Fold v u w) : Fold v u u := by
  rcases hf with ⟨t, h1, _⟩ | ⟨h1, _⟩
  · exact .inl ⟨t, h1, h1⟩
  · exact .inr ⟨h1, h1⟩

theorem fold_occ {u w : Occurrence v} (hf : Fold v u w) :
    (model hv h).occurrence u = (model hv h).occurrence w := by
  refine congrArg OnePoint.some (show plc hv h u = plc hv h w from ?_)
  rcases hf with ⟨t, h1, h2⟩ | ⟨h1, h2⟩
  · rw [tip_place hv h h1, tip_place hv h h2]
  · rw [target_place hv h h1, target_place hv h h2]

theorem fold_finite (u : Occurrence v) : {w | Fold v u w}.Finite := by
  let t := contourTime v u.val.1 u.val.2
  have hfin : (⋃ a : Side, (fun x : ℝ => (a, x)) ''
      {0, contourEnd v a, contourBefore v a t, contourAfter v a t}).Finite :=
    finite_iUnion fun a => (toFinite _).image _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  refine mem_iUnion.mpr ⟨w.val.1, w.val.2, ?_, rfl⟩
  rcases hw with ⟨s, h1, h2⟩ | ⟨_, h2 | h2⟩
  · have : s = t := (tipLabel_of_tip h1).2.symm
    subst this
    rcases h2.2 with e | e <;> simp [e]
  · simp [h2]
  · simp [h2]

theorem class_good (hp : Polarity v) (x : AuxiliarySphere) :
    GoodSet {y | (auxiliarySetoid v (model hv h)).r x y} ∧
      ({y | (auxiliarySetoid v (model hv h)).r x y} ∩
        auxiliarySkeleton v (model hv h)).Nonempty := by
  have hself : (auxiliarySetoid v (model hv h)).r x x := (auxiliarySetoid v (model hv h)).refl x
  by_cases hx : ∃ u, x ∈ fh hv h u
  · obtain ⟨u, hu⟩ := hx
    refine ⟨?_, ⟨(model hv h).occurrence u, (setoid_iff hv h hp _ _).mpr
      (.inr ⟨u, u, .inl rfl, hu, occ_mem hv h u⟩), place_skeleton hv h u⟩⟩
    by_cases hf : ∃ u1 w1, DirectLink v u u1 ∧ Fold v u1 w1
    · obtain ⟨u1, w1, hd, hf⟩ := hf
      have hs := fold_self_of hf
      rw [fh_congr hv h hd] at hu
      have hC : {y | (auxiliarySetoid v (model hv h)).r x y} =
          ⋃ w ∈ {w | Fold v u1 w}, fh hv h w := by
        ext y
        rw [mem_ofPred_eq, setoid_iff hv h hp]
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
        constructor
        · rintro (rfl | ⟨a, b, hab, hxa, hyb⟩)
          · exact ⟨u1, hs, hu⟩
          · have key : ∃ c, Fold v u1 c ∧ DirectLink v c a := by
              rcases fh_meet hv h hu hxa with e | ⟨p, q, e1, e2, e3, _⟩
              · exact ⟨u1, hs, e⟩
              · exact ⟨q, fold_direct_fold hv hp.1 hs e1 e2, e3⟩
            obtain ⟨c, hc, hca⟩ := key
            rcases hab with rfl | hab
            · exact ⟨c, hc, by rwa [fh_congr hv h hca]⟩
            · exact ⟨b, fold_direct_fold hv hp.1 hc hca hab, hyb⟩
        · rintro ⟨w, hw, hy⟩
          exact .inr ⟨u1, w, .inr hw, hu, hy⟩
      rw [hC]
      refine good_union hv h (fold_finite u1) ⟨u1, hs⟩ ((model hv h).occurrence u1) ?_ ?_
      · intro w hw
        rw [fold_occ hv h hw]; exact occ_mem hv h w
      · rintro w hw w' hw' hne y ⟨hy, hy'⟩
        rcases fh_meet hv h hy hy' with e | ⟨p, q, e1, e2, _, e4⟩
        · exact absurd (fh_congr hv h e) hne
        · rw [mem_singleton_iff, ← e4]
          exact (fold_occ hv h (fold_direct_fold hv hp.1 hw e1 (fold_self_of e2))).symm
    · push Not at hf
      have hC : {y | (auxiliarySetoid v (model hv h)).r x y} = ⋃ w ∈ ({u} : Set (Occurrence v)),
          fh hv h w := by
        ext y
        rw [mem_ofPred_eq, setoid_iff hv h hp, biUnion_singleton]
        constructor
        · rintro (rfl | ⟨a, b, hab, hxa, hyb⟩)
          · exact hu
          · have hua : DirectLink v u a := by
              rcases fh_meet hv h hu hxa with e | ⟨p, q, e1, e2, _, _⟩
              · exact e
              · exact absurd e2 (hf p q e1)
            rcases hab with rfl | hab
            · rwa [fh_congr hv h hua]
            · exact absurd hab (hf a b hua)
        · intro hy; exact .inr ⟨u, u, .inl rfl, hu, hy⟩
      rw [hC]
      refine good_union hv h (finite_singleton u) ⟨u, rfl⟩ ((model hv h).occurrence u) ?_ ?_
      · rintro w rfl; exact occ_mem hv h w
      · rintro w rfl w' rfl hne; exact absurd rfl hne
  · push Not at hx
    have hC : {y | (auxiliarySetoid v (model hv h)).r x y} = {x} := by
      ext y
      rw [mem_ofPred_eq, setoid_iff hv h hp]
      constructor
      · rintro (rfl | ⟨a, _, _, hxa, _⟩)
        · rfl
        · exact absurd hxa (hx a)
      · rintro rfl; exact .inl rfl
    refine ⟨hC ▸ good_singleton x, x, hself, ?_⟩
    rcases covered hv h x with ⟨a, z, hz, rfl⟩ | hs
    · obtain ⟨y, hy, hzy⟩ := cover (excursion hv a) hz
      exact absurd ⟨z, by rw [hull_eq]; exact hzy, rfl⟩ (hx ⟨(a, y), hy⟩)
    · exact hs

theorem moore (hp : Polarity v) : MooreDecomposition v (model hv h) := by
  refine ⟨rel_closed hv h hp, fun x => ?_⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := class_good hv h hp x
  exact ⟨h1, h2, h3, h4, h5⟩

end CriticalFK.P144
