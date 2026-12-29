import CriticalFK.P481Ring
import CriticalFK.P481Local
import CriticalFK.P481Homotopy
import CriticalFK.P191Seam
import CriticalFK.P191Disjoint
import CriticalFK.S48StatementsFinite

/-! P481: the closed flag disk. The ring interface of a capped disk separates the darts of the disk from the red
point, and Schoenflies gives a frame. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P481
open ST1 S03 P84 S48

/-- An exact joined disk as an isomorphism of gluings. -/
theorem exact_cap {k : ℕ} {D : Disk k} {J : I01.JoinedDisk k D} (h : J.Exact) :
    IsCap (representative J.sample.1) D J.darts ∧
      ∃ i : Fin (k+0), i.val = 0 ∧ J.darts (.inl J.anchor) = .inr (i, true) :=
  ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

theorem point_volume : diskVolume pointDisk = 0 := rfl

theorem triangleFlag_bit {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    (triangleFlag M q).2 = decide ((triangleFlag M q).1.1 ∉ M.2) := by
  unfold triangleFlag
  split_ifs with h
  · exact h
  · rw [P70.seam_bit, P70.seam_edge]
    revert h; cases q.out.2 <;> by_cases h2 : q.out.1.1 ∈ M.2 <;> simp [h2]

section
variable {n : ℕ+} {M : ST1.F n} {k : ℕ} {D : Disk k} {g : TutteSide (representative M) ≃ RingDart D pointDisk}
  {t : Flag n}

/-- The side of the red point. -/
theorem red_side (h : IsCap (representative M) D g) (ht : t.2 = false) {i₀ : Fin (k+0)} (hi : i₀.val = 0)
    (h0 : g (.inl t) = .inr (i₀, true)) :
    flagInclusion (representative M).1.val t (triangleCorner 2) ∉
        interfaceTrace (representative M).1.val (representative M).2 (comp (representative M) t) ∧
      (∀ u, comp (representative M) u ≠ comp (representative M) t → ∀ p,
        flagInclusion (representative M).1.val u p ∉ connectedComponentIn
          (interfaceTrace (representative M).1.val (representative M).2 (comp (representative M) t))ᶜ
          (flagInclusion (representative M).1.val t (triangleCorner 2))) ∧
      ∀ u p, comp (representative M) u = comp (representative M) t → p.val.1 + p.val.2 < 1/3 →
        flagInclusion (representative M).1.val u p ∉ connectedComponentIn
          (interfaceTrace (representative M).1.val (representative M).2 (comp (representative M) t))ᶜ
          (flagInclusion (representative M).1.val t (triangleCorner 2)) := by
  have hcut : P84.CutAt M t (I01.capWord k) D pointDisk := ⟨g, h, i₀, hi, h0⟩
  obtain ⟨A, B, bl, -, hB, -, -, hS, -⟩ := sides_of_cut P70.U3_tutte_of hcut
  have H := hS ht
  generalize representative M = N at *
  have hB' : ∀ u, ¬ B u := by
    intro u hu
    rw [point_volume, mul_zero, Nat.card_eq_zero] at hB
    rcases hB with hB | hB
    · exact hB.elim ⟨u, hu⟩
    · exact absurd hB (not_infinite_iff_finite.2 inferInstance)
  have et : t = tf h i₀ true := tf_eq h h0
  have hbit : (tf h i₀ true).2 = false := et ▸ ht
  have hocc : Occ N t := by rw [et]; exact (tf_occ h hi i₀ true).2 hbit
  have hc2 : (triangleCorner 2).val.2 = 1 := by simp [triangleCorner]
  have hnt : flagInclusion N.1.val t (triangleCorner 2) ∉ interfaceTrace N.1.val N.2 (comp N t) := by
    rintro ⟨u, hu, s, e⟩
    have h1 := glue_lift N (Q := fun q => comp N q.1 = comp N t ∧ P191.OnSegment N q.1 q.2)
      (fun u p i hp hq => P191.segment_step N _ u p i hp hq) (Quotient.exact e)
    have h2 := (h1.mpr ⟨hu, P191.onSegment_point N u s⟩).2
    simp only [P191.OnSegment, ite_eq_left hocc, hc2] at h2
    norm_num at h2
  obtain ⟨R, S, hR, hSo, hRS, hc, hm⟩ := regions H
  have hrS : flagInclusion N.1.val t (triangleCorner 2) ∈ S := by
    have h1 : flagInclusion N.1.val t (triangleCorner 2) ∈ R ∪ S := by rw [← hc]; exact hnt
    refine h1.resolve_left fun h2 => ?_
    rcases (hm _ _).1 h2 with h3 | ⟨-, h3⟩
    · exact H.al _ h3 rfl
    · simp only [BlueP, ite_eq_left hocc, hc2] at h3
      norm_num at h3
  have hsub : connectedComponentIn (interfaceTrace N.1.val N.2 (comp N t))ᶜ
      (flagInclusion N.1.val t (triangleCorner 2)) ⊆ S := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hSo hR hRS.symm ?_
      ⟨_, mem_connectedComponentIn hnt, hrS⟩
    rw [union_comm, ← hc]; exact connectedComponentIn_subset _ _
  have key : ∀ x ∈ R, x ∉ connectedComponentIn (interfaceTrace N.1.val N.2 (comp N t))ᶜ
      (flagInclusion N.1.val t (triangleCorner 2)) := fun x hx hx' => hRS.le_bot ⟨hx, hsub hx'⟩
  refine ⟨hnt, fun u hu p => key _ ((hm _ _).2 (Or.inl ?_)), fun u p hu hp => key _ ((hm _ _).2 (Or.inr ⟨hu, ?_⟩))⟩
  · rcases H.cover u with h1 | h1 | h1
    · exact h1
    · exact (hB' u h1).elim
    · exact (hu h1).elim
  · unfold BlueP
    have := p.2.1
    split_ifs
    · change 0 ≤ p.val.1 at this; linarith
    · exact hp

/-- The place of a dart of the disk. -/
theorem dart_side (h : IsCap (representative M) D g) (ht : t.2 = false) {i₀ : Fin (k+0)} (hi : i₀.val = 0)
    (h0 : g (.inl t) = .inr (i₀, true)) (a : DiskDart D) :
    (∀ u, g (.inl u) = .inl (.inl a) → comp (representative M) u ≠ comp (representative M) t) ∧
      ∀ q, comp (representative M) (triangleFlag (representative M) q) = comp (representative M) t →
        (triangleFlag (representative M) q).2 = false := by
  have et : t = tf h i₀ true := tf_eq h h0
  have hbit : (tf h i₀ true).2 = false := et ▸ ht
  refine ⟨fun u hu hc => ?_, fun q hq => ?_⟩
  · rw [et] at hc
    obtain ⟨i, b, rfl⟩ := (tf_comp h hi u).1 hc
    rw [tf_spec] at hu; exact Sum.inr_ne_inl hu
  · rw [et] at hq
    obtain ⟨i, b, e⟩ := (tf_comp h hi _).1 hq
    have h1 : Occ (representative M) (triangleFlag (representative M) q) := by
      rw [e]; exact (tf_occ h hi i b).2 hbit
    rw [triangleFlag_bit, decide_eq_false_iff_not, not_not]; exact h1

end

theorem closedDisc_eq : closedDisc = disc := rfl

section
variable {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2)

theorem capLoop_eq : capLoop J = comp (representative J.sample.1) J.anchor := rfl

theorem cells (h : J.Exact) (hb : J.anchor.2 = false) :
    (∀ a, dartCell J a ⊆ capSide J) ∧ redPoint J ∉ capSide J ∧
      redPoint J ∉ interfaceTrace (representative J.sample.1).1.val (representative J.sample.1).2 (capLoop J) := by
  obtain ⟨hc, i₀, hi, h0⟩ := exact_cap h
  obtain ⟨h1, h2, h3⟩ := red_side hc hb hi h0
  refine ⟨fun a => ?_, fun h4 => h4 (mem_connectedComponentIn h1), h1⟩
  have h5 := dart_side hc hb hi h0 a
  unfold dartCell
  split
  · next u hu =>
    rintro _ ⟨p, rfl⟩
    exact h2 u (h5.1 u (by rw [← hu, Equiv.apply_symm_apply])) p
  · next q hq =>
    rintro _ rfl
    by_cases h6 : comp (representative J.sample.1) (triangleFlag (representative J.sample.1) q) =
        comp (representative J.sample.1) J.anchor
    · refine h3 _ _ ((P70.seam_component _ _).trans h6) ?_
      rw [h5.2 q h6]
      norm_num [triangleCorner]
    · exact h2 _ (fun h7 => h6 ((P70.seam_component _ _).symm.trans h7)) _

/-- Schoenflies: a frame of the capped disk. -/
theorem exists_place (h : J.Exact) (hb : J.anchor.2 = false) : ∃ F : Frame D, F.cap = J := by
  have hr := (cells J h hb).2.2
  set N := representative J.sample.1 with hN
  let c : LoopCircle ≃ₜ interfaceTrace N.1.val N.2 (capLoop J) := P70.interfaceCircle N (capLoop J)
  have hx : ∃ v, v ≠ redPoint J := ⟨_, fun h => hr (h ▸ (c 0).2)⟩
  obtain ⟨v, hv⟩ := hx
  obtain ⟨f, -, -, hf⟩ := exists_uniformizing N.1 hv
  let ζ : ST3.ParametrizedLoop :=
    ⟨fun s => f (c s).val, f.continuous.comp (continuous_subtype_val.comp c.continuous)⟩
  have hζ : Function.Injective ζ := fun a b e => c.injective (Subtype.ext (f.injective e))
  have hζr : (ST3.loopOf ζ).trace = f '' interfaceTrace N.1.val N.2 (capLoop J) := by
    rw [ST3.trace_loopOf]
    ext z; constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, (c s).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs⟩ := c.surjective ⟨y, hy⟩
      exact ⟨s, congrArg (fun q => f (Subtype.val q)) hs⟩
  have hi : (OnePoint.infty : ST3.Sphere) ∉ (ST3.loopOf ζ).trace := by
    rw [hζr, ← hf]; rintro ⟨y, hy, e⟩
    exact hr (f.injective e ▸ hy)
  obtain ⟨G, hG, -⟩ := P191.exists_frame ⟨ζ, rfl, hζ⟩ hi
  let E : ST3.Sphere ≃ₜ ST3.Sphere := G.onePointCongr
  let H : Cap J ≃ₜ ST3.Sphere := f.trans E.symm
  let e (i : S09.SourceLoop (capSample J)) := P70.interfaceCircle N i
  refine ⟨⟨J, h, H, fun i => ⟨fun s => H (e i s).val,
    H.continuous.comp (continuous_subtype_val.comp (e i).continuous)⟩, fun i => ⟨fun a b hab =>
      (e i).injective (Subtype.ext (H.injective hab)), ?_⟩, ?_, ?_⟩, rfl⟩
  · ext z; constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, (e i s).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs⟩ := (e i).surjective ⟨y, hy⟩
      exact ⟨s, congrArg (fun q => H (Subtype.val q)) hs⟩
  · have e1 : H '' interfaceTrace N.1.val N.2 (capLoop J) = E.symm '' (ST3.loopOf ζ).trace := by
      rw [hζr, image_image]; rfl
    refine e1.trans ?_
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, rfl⟩ := E.surjective y
      rw [E.symm_apply_apply]
      cases w using OnePoint.rec with
      | infty => exact (hi hy).elim
      | coe w => exact ⟨w, mem_sphere_zero_iff_norm.2 ((hG w).1 hy), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨E (OnePoint.some w), (hG w).2 (mem_sphere_zero_iff_norm.1 hw), E.symm_apply_apply _⟩
  · change E.symm (f (redPoint J)) = _
    rw [hf, Homeomorph.symm_apply_eq]; rfl

end

/-- In every frame the closed side goes onto the closed disc. -/
theorem frame_side {D : S08.Filling} (F : Frame D) (x : Cap F.cap) : x ∈ capSide F.cap ↔ F.place x ∈ closedDisc := by
  have h1 := component_iff F.place F.seam F.outer x
  rw [capSide, mem_compl_iff, h1, not_not]; rfl

theorem frame_disc {D : S08.Filling} (F : Frame D) : F.place '' capSide F.cap = closedDisc := by
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩; exact (frame_side F x).1 hx
  · intro hz
    obtain ⟨x, rfl⟩ := F.place.surjective z
    exact ⟨x, (frame_side F x).2 hz, rfl⟩

/-- All clauses of `CapSphere` for one capped disk with blue side `D`. -/
theorem cap_facts {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (h : J.Exact) (hb : J.anchor.2 = false) :
    Nonempty (Cap J ≃ₜ ST3.Sphere) ∧ (∀ a, dartCell J a ⊆ capSide J) ∧ redPoint J ∉ capSide J ∧
      ∃ F : Frame D, F.cap = J ∧ F.place '' capSide F.cap = closedDisc := by
  obtain ⟨F, hF⟩ := exists_place J h hb
  obtain ⟨h1, h2, -⟩ := cells J h hb
  exact ⟨P266.flagSphere_sphere _, h1, h2, F, hF, frame_disc F⟩

/-- A capped disk with a prescribed colour of the start link; `Exact` is stated by its four clauses. -/
theorem exists_joined (D : S08.Filling) (hD : 0 < D.1) (β : Bool) : ∃ J : I01.JoinedDisk D.1 D.2,
    J.anchor.2 = β ∧ IsCap (representative J.sample.1) D.2 J.darts ∧
      ∃ i : Fin (D.1+0), i.val = 0 ∧ J.darts (.inl J.anchor) = .inr (i, true) := by
  obtain ⟨j, M, g, t, h1, h2, h3⟩ := exists_cap hD D.2 β
  have := flagSphere_infinite (representative M).1
  obtain ⟨a, b, hab⟩ := exists_pair_ne (FlagSphere (representative M).1.val)
  obtain ⟨x, -⟩ := exists_marks (representative M).1 hab
  exact ⟨⟨j, ⟨M, x⟩, t, g⟩, h2, h1, h3⟩

/-- **F2a**, without hypotheses. -/
theorem CapSphere_of : S48.CapSphere := by
  intro D hD
  obtain ⟨J, h1, h2, h3⟩ := exists_joined D hD false
  exact ⟨⟨J, h1, h2.flip, h2.face, h2.cross, h3⟩, fun J h => cap_facts J h h.1⟩

#print axioms CapSphere_of
end CriticalFK.P481
