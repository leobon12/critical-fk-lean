import CriticalFK.P227Twin

/-! P227: two copies of one bounded internal caller have the same target system. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

variable {d : DepthReader} {w : ComparisonSample} {U : Window} {s n s' n' : ℕ}

theorem pole_limit {R : Set Sph} (hR : IsOpen R) (hp : pole ∈ R) : pole ∈ closure (pt '' (pt ⁻¹' R)) := by
  refine mem_closure_iff.2 fun o ho hpo => ?_
  have h1 : (o ∩ R) ∈ 𝓝[≠] (pole : Sph) := mem_nhdsWithin_of_mem_nhds ((ho.inter hR).mem_nhds ⟨hpo, hp⟩)
  have : (𝓝[≠] (pole : Sph)).NeBot := (inferInstance : (𝓝[≠] (OnePoint.infty : OnePoint ℂ)).NeBot)
  obtain ⟨z, hz, hne⟩ := Filter.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
  induction z using OnePoint.rec with
  | infty => exact absurd rfl hne
  | coe v => exact ⟨pt v, hz.1, v, hz.2, rfl⟩

/-- A bounded caller stays away from the pole. -/
theorem region_bounded (H : SlotAll d w s n) (hb : IsCompact (closure (points (slotCaller d w.1 s n).node.domain))) :
    callerRegion w s n = pt '' points (slotCaller d w.1 s n).node.domain ∧ pole ∉ closure (callerRegion w s n) := by
  obtain ⟨R, hR, hu⟩ := H.ok.valid.1
  have e : callerRegion w s n = R := P223.embed_image hu
  have hc : closure (pt '' points (slotCaller d w.1 s n).node.domain) ⊆ pt '' closure (points (slotCaller d w.1 s n).node.domain) :=
    closure_minimal (image_mono subset_closure) (hb.image OnePoint.continuous_coe).isClosed
  have h0 : pole ∉ pt '' closure (points (slotCaller d w.1 s n).node.domain) := by
    rintro ⟨v, -, h⟩; exact OnePoint.coe_ne_infty v h
  have hp : pole ∉ R := fun hp => h0 (hc (hR ▸ pole_limit hu.2.1.1 hp))
  have e2 : R = pt '' points (slotCaller d w.1 s n).node.domain := by
    rw [← hR]
    refine Subset.antisymm (fun z hz => ?_) (image_preimage_subset _ _)
    induction z using OnePoint.rec with
    | infty => exact absurd hz hp
    | coe v => exact ⟨v, hz, rfl⟩
  exact ⟨e.trans e2, fun h => h0 (hc (e2 ▸ e ▸ h))⟩

theorem path_off_pole (H : SlotAll d w s n) (hb : pole ∉ closure (callerRegion w s n)) {y : Sph} (hy : y ∈ (slotFan ∅ d w s n).Y) :
    pole ∉ ((slotFan ∅ d w s n).P y).trace := fun hz => hb (by
  have := (slot_ok H.ok).inside y hy _ hz
  rw [slot_region] at this
  exact this.elim (fun h => subset_closure h) fun h => frontier_subset_closure h)

/-- The target is read in the same way by the two copies. -/
structure Good (d : DepthReader) (w : ComparisonSample) (s n s' n' : ℕ) (y : Sph) : Prop where
  l : y ∈ (slotFan ∅ d w s n).Y
  r : y ∈ (slotFan ∅ d w s' n').Y
  path : fanPortion d w s n y = fanPortion d w s' n' y

section
variable (H : Twin d w U s n s' n') (hs : Sampled d w U) (hb : IsCompact (closure (points (slotCaller d w.1 s n).node.domain)))
include H hb

theorem Twin.region : callerRegion w s n = callerRegion w s' n' := by
  rw [(region_bounded H.l.all hb).1, (region_bounded H.r.all (H.dom ▸ hb)).1, H.dom]

theorem Twin.read {y : Sph} (hy : Good d w s n s' n' y) (K : Set Sph) (V : Window) (A : List DirectedPortion) (c : Curve) :
    anchoredReadout K V (callerRegion w s n) (callerChart w s n y) A c = anchoredReadout K V (callerRegion w s' n') (callerChart w s' n' y) A c := by
  rw [← H.region hb]
  exact read_pos (pos_same H.l.all.ok H.r.all.ok (H.region hb) H.src (fun h => (region_bounded H.l.all hb).2 (subset_closure h)) hy.l hy.r) K V A c

include hs

theorem Twin.good_test (k : ℕ) : Good d w s n s' n' (targetPoint w s n k) := by
  have h2 : targetPoint w s n k ∈ (slotFan ∅ d w s' n').Y := H.tgt k ▸ slot_test H.r.all.ok k
  have h := hs.tst s n s' n' k k H.l.pres H.r.pres H.sm
  rw [← H.tgt k] at h
  exact ⟨slot_test H.l.all.ok k, h2, H.path h (slot_test H.l.all.ok k) h2 (path_off_pole H.l.all (region_bounded H.l.all hb).2 (slot_test H.l.all.ok k))
    (path_off_pole H.r.all (region_bounded H.r.all (H.dom ▸ hb)).2 h2)⟩

theorem Twin.good_ae {V : Window} (hV : V ≤ U) : ∀ᵐ y ∂localBoundaryMeasure w s n V, Good d w s n s' n' y := by
  have hD : SameDom d w.1 s n s' n' U := by show points _ ∩ _ = points _ ∩ _; rw [H.dom]
  have h1 := hs.ext s n s' n' H.l.pres H.r.pres hD H.sm
  refine (ae_restrict_iff' (P223.open_on V).measurableSet).2 ?_
  filter_upwards [h1, own H.l.all.ok] with y a1 a2 hyV
  obtain ⟨b1, b2⟩ := a1 (image_mono hV hyV)
  exact ⟨a2, b2, H.path b1 a2 b2 (path_off_pole H.l.all (region_bounded H.l.all hb).2 a2) (path_off_pole H.r.all (region_bounded H.r.all (H.dom ▸ hb)).2 b2)⟩

variable {K : Set Sph} {V U' : Window} {A : List DirectedPortion}

omit hs in
theorem Twin.one {y : Sph} (hy : Good d w s n s' n' y) :
    (targetReadout d w s n K V U' A).portions y = (targetReadout d w s' n' K V U' A).portions y ∧
    (targetReadout d w s n K V U' A).chartOrder y = (targetReadout d w s' n' K V U' A).chartOrder y ∧
    (targetReadout d w s n K V U' A).branchGrouping y = (targetReadout d w s' n' K V U' A).branchGrouping y := by
  have h1 : (targetReadout d w s n K V U' A).portions y = (targetReadout d w s' n' K V U' A).portions y := by
    show (if y ∈ onSphere V then anchoredReadout _ _ _ _ _ (fanPortion d w s n y) else _) = if y ∈ onSphere V then anchoredReadout _ _ _ _ _ (fanPortion d w s' n' y) else _
    rw [H.read hb hy, hy.path]
  refine ⟨h1, congrArg (List.map fun _ => 0) h1, ?_⟩
  funext i j
  show decide (∃ a b, _ ∧ _ ∧ UsesAnchor (fanPortion d w s n y) a ∧ UsesAnchor (fanPortion d w s n y) b ∧ (fanPortion d w s n y).precedes _ _) = _
  rw [hy.path]; rfl

omit hs in
theorem Twin.two {y z : Sph} (hy : Good d w s n s' n' y) (hz : Good d w s n s' n' z) :
    (targetReadout d w s n K V U' A).commonPrefix y z = (targetReadout d w s' n' K V U' A).commonPrefix y z := by
  show (if y ∈ onSphere V ∧ z ∈ onSphere V then anchoredReadout _ _ _ _ _ (commonPrefix (fanPortion d w s n y) (fanPortion d w s n z)) else _) =
    if y ∈ onSphere V ∧ z ∈ onSphere V then anchoredReadout _ _ _ _ _ (commonPrefix (fanPortion d w s' n' y) (fanPortion d w s' n' z)) else _
  rw [H.read hb hy, hy.path, hz.path]

theorem Twin.exterior : (targetReadout d w s n K V U' A).exteriorPortions = (targetReadout d w s' n' K V U' A).exteriorPortions := by
  ext r
  refine exists_congr fun k => ?_
  show targetPoint w s n k ∉ onSphere V ∧ r = anchoredReadout _ _ _ _ _ (fanPortion d w s n (targetPoint w s n k)) ↔
    targetPoint w s' n' k ∉ onSphere V ∧ r = anchoredReadout _ _ _ _ _ (fanPortion d w s' n' (targetPoint w s' n' k))
  have g := H.good_test hs hb k
  rw [H.read hb g, g.path, H.tgt k]

theorem Twin.rep (a : Curve) : anchorRepresentative d w s n a = anchorRepresentative d w s' n' a := by
  let rp : (ℕ → Prop) → (ℕ → Sph) → Sph → Sph := fun u t x => if h : ∃ j, u j then t (Nat.find h) else x
  have e1 : anchorRepresentative d w s n a = rp (fun j => UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) (targetPoint w s n) (sourcePoint w s n) := rfl
  have e2 : anchorRepresentative d w s' n' a = rp (fun j => UsesAnchor (fanPortion d w s' n' (targetPoint w s' n' j)) a) (targetPoint w s' n') (sourcePoint w s' n') := rfl
  have h1 : (fun j => UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) = fun j => UsesAnchor (fanPortion d w s' n' (targetPoint w s' n' j)) a :=
    funext fun j => by rw [(H.good_test hs hb j).path, H.tgt j]
  rw [e1, e2, h1, funext H.tgt, H.src]

theorem Twin.used (a : Curve) : (∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) ↔ ∃ j, UsesAnchor (fanPortion d w s' n' (targetPoint w s' n' j)) a :=
  exists_congr fun j => by rw [(H.good_test hs hb j).path, H.tgt j]

theorem Twin.prefix_ : (targetReadout d w s n K V U' A).anchorPrefix = (targetReadout d w s' n' K V U' A).anchorPrefix := by
  funext i j
  unfold targetReadout
  dsimp only
  cases hi : A[i]? with
  | none => rfl
  | some a =>
    cases hj : A[j]? with
    | none => rfl
    | some b =>
      dsimp only
      rw [H.used hs hb a, H.used hs hb b, H.rep hs hb a, H.rep hs hb b]
      by_cases h : (∃ j, UsesAnchor (fanPortion d w s' n' (targetPoint w s' n' j)) a) ∧ ∃ j, UsesAnchor (fanPortion d w s' n' (targetPoint w s' n' j)) b
      · rw [ite_eq_left h, ite_eq_left h]
        have rg : ∀ c, (∃ j, UsesAnchor (fanPortion d w s' n' (targetPoint w s' n' j)) c) → Good d w s n s' n' (anchorRepresentative d w s' n' c) := fun c hc => by
          have : ∃ k, anchorRepresentative d w s' n' c = targetPoint w s' n' k := by
            unfold anchorRepresentative; rw [dite_eq_left hc]; exact ⟨_, rfl⟩
          obtain ⟨k, hk⟩ := this
          rw [hk, ← H.tgt k]; exact H.good_test hs hb k
        rw [H.read hb (rg a h.1), (rg a h.1).path, (rg b h.2).path]
      · rw [ite_eq_right h, ite_eq_right h]

/-- **The target systems of two copies.** -/
theorem Twin.system (hV : V ≤ U) : SameTargetSystem (localBoundaryMeasure w s n V) (targetPoint w s n) (targetReadout d w s n K V U' A) (targetReadout d w s' n' K V U' A) := by
  have g := H.good_ae hs hb hV
  exact ⟨fun k => H.one hb (H.good_test hs hb k), fun k l => H.two hb (H.good_test hs hb k) (H.good_test hs hb l), g.mono fun y hy => H.one hb hy,
    g.mono fun y hy => g.mono fun z hz => H.two hb hy hz, H.exterior hs hb, H.prefix_ hs hb⟩

end

end CriticalFK.P227
#print axioms CriticalFK.P227.Twin.system
