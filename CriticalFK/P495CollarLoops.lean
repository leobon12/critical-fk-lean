import CriticalFK.P495CollarRegions

/-! P495: the collar identifies all loops of its filling, with both perimeters. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P495
open ST1 S03 P84 S48 S09

variable {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e}
  {side : Bool} {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ ST3.Sphere}
  {η : SourceLoop x.1 → ST3.ParametrizedLoop}

theorem cut_side_flag (h : CutDarts x t c e) (side : Bool)
    {a : DiskDart (codeDisk c side).2} (ha : diskCrossed (codeDisk c side).2 a) :
    ∃ u : ST1.Flag x.1.1, e (.inl u) = sideDart c side a := by
  obtain ⟨-, -, -, -, -, -, hx, -⟩ := h
  have he : ringCrossed c.2.2.1 c.2.2.2 (sideDart c side a) := by
    cases side <;> exact ha
  obtain ⟨u, hu⟩ := (hx (e.symm (sideDart c side a))).mpr (by simpa using he)
  exact ⟨u, by rw [← hu, Equiv.apply_symm_apply]⟩

theorem cap_loop_flag {D : S08.Filling} (F : Frame D) {i : SourceLoop (capSample F.cap)}
    (hi : i ≠ capLoop F.cap) :
    ∃ (u : ST1.Flag (capSample F.cap).1) (a : DiskDart D.2),
      comp (representative F.cap.sample.1) u = i ∧ F.cap.darts (.inl u) = .inl (.inl a) ∧
      diskCrossed D.2 a := by
  let u := i.out
  have hu : comp (representative F.cap.sample.1) u = i := Quot.out_eq i
  cases he : F.cap.darts (.inl u) with
  | inl z =>
    cases z with
    | inl a =>
      refine ⟨u, a, hu, he, ?_⟩
      have hx := (F.exact.2.2.2.1 (.inl u)).mp ⟨u, rfl⟩
      rw [he] at hx
      exact hx
    | inr a => exact Fin.elim0 a
  | inr z => exact (hi (hu.symm.trans ((cap_dart_regions F u).mpr ⟨z, he⟩))).elim

def SamePerimeters (x : FiniteMarked) {D : S08.Filling} (F : Frame D) (side : Bool)
    (i : SourceLoop x.1) (j : SourceLoop (capSample F.cap)) : Prop :=
  (bluePerimeter (representative x.1.2.1) i, redPerimeter (representative x.1.2.1) i) =
    if side then (redPerimeter (representative F.cap.sample.1) j,
      bluePerimeter (representative F.cap.sample.1) j)
    else (bluePerimeter (representative F.cap.sample.1) j,
      redPerimeter (representative F.cap.sample.1) j)

theorem collar_loop_preimage (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {j : SourceLoop (capSample F.cap)} (hj : j ≠ capLoop F.cap) :
    ∃ i : SourceLoop x.1, i ≠ x.2.1 ∧
      G '' P191.sourceTrace x.1 i ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1 ∧
      η i = F.tour j ∧ SamePerimeters x F side i j := by
  obtain ⟨u, a, hu, he, ha⟩ := cap_loop_flag F hj
  obtain ⟨v, hv⟩ := cut_side_flag h side ha
  obtain ⟨u', he', -, ht, hn, -, hp⟩ := hc.2.2.2.2.1 v a hv
  have hu' : u' = u := Sum.inl.inj (F.cap.darts.injective (he'.trans he.symm))
  subst u'
  simp only [comp] at hu
  rw [hu] at ht hp
  exact ⟨comp (representative x.1.2.1) v, hn, collar_trace_inside h hc ⟨a, hv⟩, ht, hp⟩

theorem collar_loop_image (h : CutDarts x t c e) (hc : Collar x c e side F G η)
    {i : SourceLoop x.1} (hi : i ≠ x.2.1) (hsub : G '' P191.sourceTrace x.1 i ⊆ closedDisc) :
    ∃ j : SourceLoop (capSample F.cap), j ≠ capLoop F.cap ∧
      η i = F.tour j ∧ SamePerimeters x F side i j := by
  obtain ⟨u, hu, a, ha⟩ := collar_trace_flag h hc hi hsub
  obtain ⟨v, -, -, ht, -, hn, hp⟩ := hc.2.2.2.2.1 u a ha
  simp only [comp] at hu
  rw [hu] at ht hp
  exact ⟨comp (representative F.cap.sample.1) v, hn, ht, hp⟩

theorem tours_injective {z : FiniteSample} (H : Source z ≃ₜ ST3.Sphere)
    (τ : SourceLoop z → ST3.ParametrizedLoop)
    (ht : ∀ i, range (τ i) = H '' P191.sourceTrace z i) : Function.Injective τ := by
  intro i j hij
  let p := τ i 0
  have hi : p ∈ H '' P191.sourceTrace z i := (ht i) ▸ (show p ∈ range (τ i) from ⟨0, rfl⟩)
  have hj : p ∈ H '' P191.sourceTrace z j := by rw [← ht j, ← hij]; exact ⟨0, rfl⟩
  obtain ⟨u, hu, he⟩ := hi
  obtain ⟨v, hv, he'⟩ := hj
  have huv := H.injective (he.trans he'.symm)
  subst v
  exact P191.interface_eq (representative z.2.1) hu hv

/-- All nonseam cap loops are exactly all noncentral loops on the chosen closed side. -/
theorem collar_loop_equiv (h : CutDarts x t c e) (hc : Collar x c e side F G η) :
    ∃ b : {j : SourceLoop (capSample F.cap) // j ≠ capLoop F.cap} ≃
      {i : SourceLoop x.1 // i ≠ x.2.1 ∧ G '' P191.sourceTrace x.1 i ⊆ closedDisc},
      ∀ j, η (b j).val = F.tour j.val ∧ SamePerimeters x F side (b j).val j.val := by
  have hex (j : {j : SourceLoop (capSample F.cap) // j ≠ capLoop F.cap}) :
      ∃ i : {i : SourceLoop x.1 // i ≠ x.2.1 ∧ G '' P191.sourceTrace x.1 i ⊆ closedDisc},
        η i.val = F.tour j.val ∧ SamePerimeters x F side i.val j.val := by
    obtain ⟨i, hi, hs, ht, hp⟩ := collar_loop_preimage h hc j.property
    exact ⟨⟨i, hi, hs.trans (image_mono Metric.ball_subset_closedBall)⟩, ht, hp⟩
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply tours_injective F.place F.tour (fun i => (F.tour_spec i).2)
    exact (hf i).1.symm.trans ((congrArg (fun z => η z.val) hij).trans (hf j).1)
  have hfs : Function.Surjective f := by
    intro i
    obtain ⟨j, hj, he, -⟩ := collar_loop_image h hc i.property.1 i.property.2
    refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
    apply tours_injective G η (fun i => (hc.1 i).2)
    exact (hf ⟨j, hj⟩).1.trans he.symm
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hf⟩

#print axioms collar_loop_equiv
end CriticalFK.P495
