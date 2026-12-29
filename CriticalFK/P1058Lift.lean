import CriticalFK.P613NestedGeometry
import CriticalFK.P613LoopPush
import CriticalFK.P613Surround
import CriticalFK.P615PlanDefs

/-! P1058: the first loop inside a loop of depth `n` is, in the surface, a loop of depth `n+1` with the same inside. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT InteractingSLE.WangWu
open scoped Classical ENNReal
namespace CriticalFK.P1058
open S49 ST3 P613 P615

/-- The chart of the inside of the image loop. -/
theorem comp_chart {L M M₁ : Loop} {p ζ : ℂ} {a : ℂ → ℂ}
    (hM : M.IsSimple) (hMs : M.trace ⊆ pt '' points pWin)
    (ha : RingChart 0 (inside L) (flat L.trace) p a) (he : flat M₁.trace = a '' flat M.trace)
    (hj : a '' inside M = inside M₁) {d : ℂ → ℂ} (hd : RingChart 0 (inside M) (flat M.trace) ζ d) :
    RingChart 0 (inside M₁) (flat M₁.trace) (a ζ) (a ∘ d) := by
  have hi : inside M ⊆ ring 0 := by
    rw [← points_ringWin 0]; exact inner_in_window (Or.inl rfl) hM hMs
  have ht : flat M.trace ⊆ ring 0 := by
    rw [← points_ringWin 0]; intro z hz; obtain ⟨w, hw, e⟩ := hMs hz; exact OnePoint.coe_injective e ▸ hw
  have m1 : MapsTo d (ring 0) (ring 0) := fun z hz => hi (hd.image ▸ mem_image_of_mem d hz)
  have m2 : MapsTo d (ring 0 ∪ S04.boundaryCircle) (ring 0) := by
    rintro z (hz | hz)
    · exact m1 hz
    · exact ht (hd.edge ▸ mem_image_of_mem d hz)
  refine ⟨hd.radius, ha.hol.comp hd.hol m1, (ha.cont.mono subset_union_left).comp hd.cont m2,
    (ha.inj.mono subset_union_left).comp hd.inj m2, ?_, ?_, ?_⟩
  · rw [image_comp, hd.image, hj]
  · rw [image_comp, hd.edge, he]
  · show a (d 1) = a ζ; rw [hd.root]

theorem trace_flat {L : Loop} (hp : pole ∉ L.trace) : L.trace = pt '' flat L.trace := by
  ext z
  constructor
  · intro hz
    induction z using OnePoint.rec with
    | infty => exact (hp hz).elim
    | coe w => exact ⟨w, hz, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact hw

/-- Loops read through two charts, one after the other. -/
theorem loops_comp {Γ Δ Θ : LoopCollection} {a d : SphereMap} {A U A' V : Set Sph} (h : LoopsBy a A U Γ Δ) (hi : InjOn a A)
    (hm : MapsTo a A U) (hV : V ⊆ A) (h' : LoopsBy d A' V Δ Θ) : LoopsBy (a ∘ d) A' (a '' V) Γ Θ := by
  obtain ⟨f, hf⟩ := matching_restrict_chart h hi hm hV
  obtain ⟨g, hg⟩ := h'
  refine ⟨g.trans f, fun i => ⟨(hg i).1, (hg i).2.1, ?_⟩⟩
  change (occurrenceLoop (f (g i)).1).trace = _
  rw [hf, (hg i).2.2, image_comp]

/-- **The loop of the inside is a loop of the surface, one deeper.** -/
theorem lift {n : ℕ} {y I : Core} {L M : Loop} {z ζ : ℂ} {O U : Rim} {V : Core} {a : ℂ → ℂ} (hs : y.2.IsSimpleDisjoint)
    (hall : ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
      ∀ p ∈ flat (occurrenceLoop i).trace, ∃ O I, LoopHole pWin (pt 1) y.1 y.2 (occurrenceLoop i) p O I)
    (H : Hole n y L z O I) (ha : RingChart 0 (inside L) (flat L.trace) z a) (J : Hole 0 I M ζ U V) :
    ∃ M₁ U₁, Hole (n + 1) y M₁ (a ζ) U₁ V ∧ M₁.trace = pt '' (a '' flat M.trace) ∧
      ∀ t ζ₁, AtLabel M ζ V t ζ₁ → AtLabel M₁ (a ζ) V t (a ζ₁) := by
  obtain ⟨⟨iL, hiL⟩, hLn, HL⟩ := H
  obtain ⟨⟨j, hjM⟩, hM0, HM⟩ := J
  have hpL := pole_not_trace HL.sub
  have hpM := pole_not_trace HM.sub
  obtain ⟨hI1, e, heI⟩ := inner_data HL ha
  -- closed chart
  obtain ⟨b, hb, hbc, hbi, hab⟩ := closed_inner_data HL ha
  have b0 : b 0 = 0 := inner_zero HL.simple hpL HL.around hb hbc hbi
  have flatring : ∀ {K : Loop}, K.trace ⊆ pt '' ring 0 → flat K.trace ⊆ ring 0 := fun hK z hz => by
    obtain ⟨w, hw, e⟩ := hK hz; exact OnePoint.coe_injective e ▸ hw
  -- images of loops of the inside
  have img : ∀ k : Occurrence I.2, (occurrenceLoop (e k).1).trace = pt '' (b '' flat (occurrenceLoop k).trace) := fun k => by
    have hk : (occurrenceLoop k).trace ⊆ pt '' ring 0 := (heI k).2.1
    have hkp : pole ∉ (occurrenceLoop k).trace := fun h => by obtain ⟨w, -, e⟩ := hk h; exact OnePoint.coe_ne_infty w e
    rw [(heI k).2.2]
    conv_lhs => rw [trace_flat hkp]
    rw [atInfinity_image_pt, image_congr (hab.mono ((flatring hk).trans subset_union_left))]
  have hrw : pt '' ring 0 = pt '' points pWin := by rw [points_ringWin]
  have pole_img : ∀ k : Occurrence I.2, pole ∉ (occurrenceLoop (e k).1).trace := fun k h => by
    rw [img k] at h; obtain ⟨w, -, e⟩ := h; exact OnePoint.coe_ne_infty w e
  have inj : ∀ k : Occurrence I.2, b '' jordanIn (flat (occurrenceLoop k).trace) = jordanIn (flat (occurrenceLoop (e k).1).trace) := fun k =>
    nested_image_inside (heI k).1 (hrw ▸ (heI k).2.1) (hs.1 _) (pole_img k) hbc hbi (img k)
  have sub : ∀ k : Occurrence I.2, closure (jordanIn (flat (occurrenceLoop k).trace)) ⊆ cring 0 := fun k z hz =>
    ⟨norm_nonneg z, (Metric.mem_ball.1 (disk_closure_inside (heI k).1 (hrw ▸ (heI k).2.1) hz) |>.le.trans_eq' (by simp)) ⟩
  have zero_iff : ∀ k : Occurrence I.2, S08.surroundsZero (occurrenceLoop (e k).1) ↔ S08.surroundsZero (occurrenceLoop k) := fun k => by
    have h1 : S08.surroundsZero (occurrenceLoop (e k).1) ↔ (0 : ℂ) ∈ jordanIn (flat (occurrenceLoop (e k).1).trace) := by
      rw [← flat_inner_eq (hs.1 _) (pole_img k)]; rfl
    have h2 : S08.surroundsZero (occurrenceLoop k) ↔ (0 : ℂ) ∈ jordanIn (flat (occurrenceLoop k).trace) := by
      rw [← flat_inner_eq (heI k).1 (disk_trace_pole (hrw ▸ (heI k).2.1))]; rfl
    rw [h1, h2, ← inj k]
    constructor
    · rintro ⟨w, hw, h⟩
      rwa [← hbi (sub k (subset_closure hw)) (show (0 : ℂ) ∈ cring 0 by simp [cring]) (h.trans b0.symm)]
    · exact fun h => ⟨0, h, b0⟩
  subst hjM
  set i₁ := (e j).1 with hi₁
  have hMr : flat (occurrenceLoop j).trace ⊆ ring 0 := flatring (heI j).2.1
  have hflat : flat (occurrenceLoop i₁).trace = a '' flat (occurrenceLoop j).trace := by
    rw [flat_image_pt (img j)]; exact (image_congr (hab.mono (hMr.trans subset_union_left))).symm
  have h1a : S08.surroundsZero (occurrenceLoop i₁) := (zero_iff j).2 HM.around
  have hinL : ∀ k : Occurrence I.2, (occurrenceLoop (e k).1).trace ⊆ loopInterior L := fun k => by
    refine (e k).2.trans ?_
    rintro _ ⟨w, hw, rfl⟩; exact hw.1
  -- the depth
  have hdep : depth y.2 (occurrenceLoop i₁) = (n + 1 : ℕ) := by
    set S : Set (Occurrence y.2) := {i | S08.surroundsZero (occurrenceLoop i) ∧ L.trace ⊆ loopInterior (occurrenceLoop i)} with hS
    have hn : iL ∉ S := fun h => by
      obtain ⟨w, hw⟩ := P170.trace_nonempty L
      have := h.2 hw; rw [hiL] at this; exact this (Or.inl hw)
    have hset : {i : Occurrence y.2 | S08.surroundsZero (occurrenceLoop i) ∧ (occurrenceLoop i₁).trace ⊆ loopInterior (occurrenceLoop i)} = insert iL S := by
      ext i
      constructor
      · rintro ⟨h0, h1⟩
        by_cases hi : i = iL
        · exact Or.inl hi
        refine Or.inr ⟨h0, ?_⟩
        obtain ⟨w, hw⟩ := P170.trace_nonempty (occurrenceLoop i)
        have hd : Disjoint L.trace (occurrenceLoop i).trace := by rw [← hiL]; exact hs.2 _ _ (Ne.symm hi)
        have hpi : pole ∉ (occurrenceLoop i).trace := by
          by_contra hpp
          have hne : (flat (occurrenceLoop i).trace).Nonempty := P611.flat_nonempty (hs.1 i)
          obtain ⟨p, hp⟩ := hne
          obtain ⟨O', I', H'⟩ := hall i h0 p hp
          exact pole_not_trace H'.sub hpp
        rcases P170.nested_or_disjoint hd with h | h | h
        · exact trace_inside_of_inner_subset HL.simple hpL hd h
        · -- then the loop `i` is one of the inside, around `M`
          exfalso
          have h2 : (occurrenceLoop i).trace ⊆ loopInterior L := trace_inside_of_inner_subset (hs.1 i) hpi hd.symm h
          have h3 : (occurrenceLoop i).trace ⊆ pt '' inside L := by
            intro x hx
            rw [trace_flat hpi] at hx
            obtain ⟨u, hu, rfl⟩ := hx
            refine ⟨u, ⟨h2 hu, fun hu0 => ?_⟩, rfl⟩
            rw [mem_singleton_iff] at hu0; subst hu0
            exact h0 (Or.inl hu)
          obtain ⟨k, hk⟩ := e.surjective ⟨i, h3⟩
          have hki : (e k).1 = i := congrArg Subtype.val hk
          have k0 : S08.surroundsZero (occurrenceLoop k) := (zero_iff k).1 (hki ▸ h0)
          have k1 : (occurrenceLoop j).trace ⊆ loopInterior (occurrenceLoop k) := by
            rw [trace_flat hpM]
            rintro _ ⟨m, hm, rfl⟩
            have h4 : b m ∈ jordanIn (flat (occurrenceLoop (e k).1).trace) := by
              rw [← flat_inner_eq (hs.1 _) (pole_img k), hki]
              refine h1 ?_
              show pt (b m) ∈ _
              rw [hi₁, img j]; exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩
            rw [← inj k] at h4
            obtain ⟨w, hw, h5⟩ := h4
            have h6 : w = m := hbi (sub k (subset_closure hw)) ⟨norm_nonneg m, (hMr hm).2.le⟩ h5
            have h7 : m ∈ flat (loopInterior (occurrenceLoop k)) := by
              rw [flat_inner_eq (heI k).1 (disk_trace_pole (hrw ▸ (heI k).2.1))]; exact h6 ▸ hw
            exact h7
          have h8 : {i : Occurrence I.2 | S08.surroundsZero (occurrenceLoop i) ∧ (occurrenceLoop j).trace ⊆ loopInterior (occurrenceLoop i)} = ∅ :=
            encard_eq_zero.1 (hM0.2.trans Nat.cast_zero)
          exact (h8 ▸ (show k ∈ {i : Occurrence I.2 | S08.surroundsZero (occurrenceLoop i) ∧ (occurrenceLoop j).trace ⊆ loopInterior (occurrenceLoop i)} from ⟨k0, k1⟩) : k ∈ (∅ : Set _))
        · exact (disjoint_left.1 h HL.around h0).elim
      · rintro (rfl | ⟨h0, h1⟩)
        · exact ⟨hiL ▸ HL.around, by rw [hiL]; exact hinL j⟩
        · exact ⟨h0, (hinL j).trans (inner_subset_of_trace_inside HL.simple hpL h1)⟩
    show encard _ = _
    rw [hset, encard_insert_of_notMem hn, show S.encard = n from hLn.2]; push_cast; rfl
  have hin : a '' inside (occurrenceLoop j) = inside (occurrenceLoop i₁) := by
    have hjr : inside (occurrenceLoop j) ⊆ ring 0 := by
      rw [← points_ringWin 0]; exact inner_in_window (Or.inl rfl) HM.simple HM.sub
    rw [image_congr (hab.mono (hjr.trans subset_union_left)), inside, inside, flat_inner_eq HM.simple hpM, flat_inner_eq (hs.1 _) (pole_img j),
      ← inj j]
    have h0c : (0 : ℂ) ∈ cring 0 := by simp [cring]
    ext w
    constructor
    · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, fun h => hu0 (hbi (sub j (subset_closure hu)) h0c (h.trans b0.symm))⟩
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      exact ⟨u, ⟨hu, fun h0 => h (by rw [mem_singleton_iff] at h0; subst h0; exact b0)⟩, rfl⟩
  have key : ∀ {d : ℂ → ℂ}, RingChart 0 (inside (occurrenceLoop j)) (flat (occurrenceLoop j).trace) ζ d →
      RingChart 0 (inside (occurrenceLoop i₁)) (flat (occurrenceLoop i₁).trace) (a ζ) (a ∘ d) := fun hd =>
    comp_chart HM.simple HM.sub ha hflat hin hd
  obtain ⟨d, hd, -⟩ := HM.inner
  have hmem : a ζ ∈ flat (occurrenceLoop i₁).trace := hflat ▸ mem_image_of_mem a (chart_root_mem hd)
  obtain ⟨U₁, V₁, HN⟩ := hall i₁ h1a _ hmem
  have hV : V₁ = V := by
    obtain ⟨c1, c2⟩ := inner_data HN (key hd)
    obtain ⟨d1, d2⟩ := inner_data HM hd
    refine Prod.ext ?_ (P612.loopsBy_unique (P612.atInfinity_injOn ((key hd).inj.mono subset_union_left)) c2 ?_)
    · rw [c1, d1, hI1]
      exact (chg_comp 2 (ringChart_conf ha (inner_in_window (Or.inl rfl) HL.simple HL.sub))
        (ringChart_conf hd (inner_in_window (Or.inl rfl) HM.simple HM.sub)) _).symm
    · have hr : inside (occurrenceLoop j) ⊆ ring 0 := by
        rw [← points_ringWin 0]; exact inner_in_window (Or.inl rfl) HM.simple HM.sub
      have hm : MapsTo (atInfinity a) (pt '' ring 0) (pt '' inside L) := by
        rintro _ ⟨z, hz, rfl⟩; exact ⟨a z, ha.image ▸ mem_image_of_mem a hz, rfl⟩
      have h := loops_comp ⟨e, heI⟩ (P612.atInfinity_injOn (ha.inj.mono subset_union_left)) hm (image_mono hr) d2
      rw [atInfinity_image_pt, hin] at h
      refine P612.loopsBy_congr ?_ h
      rintro _ ⟨w, hw, rfl⟩
      rfl
  refine ⟨_, U₁, ⟨⟨i₁, rfl⟩, ⟨h1a, hdep⟩, hV ▸ HN⟩, (img j).trans ?_, ?_⟩
  · rw [image_congr (hab.mono (hMr.trans subset_union_left))]
  · rintro t ζ₁ ⟨d', hd', rfl⟩
    exact ⟨a ∘ d', key hd', rfl⟩

end CriticalFK.P1058
