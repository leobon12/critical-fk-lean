import CriticalFK.P1616Gap5
import CriticalFK.P1615
import CriticalFK.P874Split
import CriticalFK.P1158Plan

/-! P1617: the ring panels of two maps with the same outside of a disk correspond, flag by flag. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1617
open I01 S03 P656 P659 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

abbrev rep (x : PalmSample) := ST1.representative x.2.1.1.1
abbrev ctr (x : PalmSample) (t : ST1.Flag (ST4.size x.1)) : ST1.FlagSphere (rep x).1.val :=
  ST1.flagInclusion (rep x).1.val t P874.centre
abbrev full (x : PalmSample) (t : ST1.Flag (ST4.size x.1)) : Set (ST1.FlagSphere (rep x).1.val) :=
  range (ST1.flagInclusion (rep x).1.val t)

theorem good_of {E : ED x} (h : Located E) : P874.Good E :=
  ⟨h.cross, fun a ha => h.next a fun hs => hs.uncrossed ha⟩

theorem centre_disk {E : ED x} (h : Located E) (t) : ctr x t ∈ E.cell ↔ .inl t ∈ rg E :=
  ⟨(good_of h).centre_iff, fun ht => (good_of h).range_subset ht ⟨_, rfl⟩⟩

theorem full_disk {E : ED x} (h : Located E) {t} (ht : ctr x t ∈ E.cell) : full x t ⊆ E.cell :=
  (good_of h).range_subset ((centre_disk h t).1 ht)

/-- The other flag of the triangle. -/
theorem seam_rel (h : Outside x x' D D' ρ) {u u'} (hr : ρ (.inl u) (.inl u')) :
    ρ (.inl (seam (rep x) u)) (.inl (seam (rep x') u')) := by
  have h1 := h.next _ _ hr
  have hl := h.link _ _ h1
  rcases P84.next_cases (rep x) u with ⟨a1, -⟩ | ⟨a1, a2⟩ <;>
    rcases P84.next_cases (rep x') u' with ⟨b1, -⟩ | ⟨b1, b2⟩
  · rwa [a1, b1] at h1
  · rw [a1, b1] at hl; obtain ⟨t, ht⟩ := hl.1 ⟨_, rfl⟩; cases ht
  · rw [a1, b1] at hl; obtain ⟨t, ht⟩ := hl.2 ⟨_, rfl⟩; cases ht
  · have h2 := h.next _ _ h1
    rwa [a1, b1, a2, b2] at h2

theorem triangle_iff (y : PalmSample) {t u} :
    triangleOf (rep y) t = triangleOf (rep y) u ↔ t = u ∨ t = seam (rep y) u :=
  ⟨fun h => P874.triangle_flags h.symm, by
    rintro (rfl | rfl)
    · rfl
    · exact P70.triangleOf_seam _ _⟩

theorem triangle_rel (h : Outside x x' D D' ρ) {t t' u u'} (ht : ρ (.inl t) (.inl t')) (hu : ρ (.inl u) (.inl u')) :
    triangleOf (rep x) t = triangleOf (rep x) u ↔ triangleOf (rep x') t' = triangleOf (rep x') u' := by
  rw [triangle_iff, triangle_iff]
  have h1 := h.one _ _ _ _ ht hu
  have h2 := h.one _ _ _ _ ht (seam_rel h hu)
  simpa using or_congr h1 h2

theorem seam_mem {E : ED x} (hE : Located E) {t u} (h : triangleOf (rep x) t = triangleOf (rep x) u)
    (ht : (.inl t : Sd x) ∈ rg E) : (.inl u : Sd x) ∈ rg E := by
  obtain ⟨a, ha⟩ := ht
  rcases (triangle_iff x).1 h.symm with rfl | rfl
  · exact ⟨a, ha⟩
  · exact (good_of hE).has_seam ha

/-- Centres in a slice. -/
theorem centre_slice {r : RingPanel (rep x)} {lo hi : ℕ} {t} : ctr x t ∈ r.slice lo hi ↔ t ∈ r.sliceFlags lo hi := by
  constructor
  · intro h
    obtain ⟨t', ht', q, hq⟩ := mem_iUnion₂.mp h
    obtain rfl := (P874.centre_flag hq.symm).2
    exact ht'
  · exact fun h => mem_iUnion₂.mpr ⟨t, h, ⟨_, rfl⟩⟩

theorem full_slice {r : RingPanel (rep x)} {lo hi : ℕ} {t} (h : ctr x t ∈ r.slice lo hi) : full x t ⊆ r.slice lo hi :=
  fun _ hp => mem_iUnion₂.mpr ⟨t, centre_slice.1 h, hp⟩

/-- Corresponding panels, apart from D. -/
structure PanelLift (D : ED x) (ρ : Sd x → Sd x' → Prop) (r : RingPanel (rep x)) (r' : RingPanel (rep x')) : Prop where
  outer : r'.outer = r.outer
  fwd : ∀ i, ∃ i', r'.baseIndex i' = r.baseIndex i ∧ ∃ u u', r.flag i = some u ∧ r'.flag i' = some u' ∧
    ρ (.inl u) (.inl u') ∧ (.inl u : Sd x) ∉ rg D
  bwd : ∀ i', ∃ i, r'.baseIndex i' = r.baseIndex i ∧ ∃ u u', r.flag i = some u ∧ r'.flag i' = some u' ∧
    ρ (.inl u) (.inl u') ∧ (.inl u : Sd x) ∉ rg D

theorem PanelLift.mem (h : Outside x x' D D' ρ) {r r'} (H : PanelLift D ρ r r') {lo hi : ℕ} {t t'}
    (ht : ρ (.inl t) (.inl t')) : t ∈ r.sliceFlags lo hi ↔ t' ∈ r'.sliceFlags lo hi := by
  constructor
  · rintro ⟨i, h1, h2, u, hu, htu⟩
    obtain ⟨i', hb, v, u', hv, hu', hr, -⟩ := H.fwd i
    obtain rfl := Option.some.inj (hu.symm.trans hv)
    exact ⟨i', hb ▸ h1, hb ▸ h2, u', hu', (triangle_rel h ht hr).1 htu⟩
  · rintro ⟨i', h1, h2, u', hu', htu⟩
    obtain ⟨i, hb, u, v, hu, hv, hr, -⟩ := H.bwd i'
    obtain rfl := Option.some.inj (hu'.symm.trans hv)
    exact ⟨i, hb ▸ h1, hb ▸ h2, u, hu, (triangle_rel h ht hr).2 htu⟩

/-- No flag of the second ring lies in D'. -/
theorem PanelLift.off (h : Outside x x' D D' ρ) {r r'} (H : PanelLift D ρ r r') {lo hi : ℕ} {t'}
    (ht : t' ∈ r'.sliceFlags lo hi) : (.inl t' : Sd x') ∉ rg D' := by
  obtain ⟨i', -, -, u', hu', htu⟩ := ht
  obtain ⟨i, -, u, v, -, hv, hr, hn⟩ := H.bwd i'
  obtain rfl := Option.some.inj (hu'.symm.trans hv)
  exact fun hm => hn ((h.mem hr).2 (seam_mem h.located' htu hm))

theorem panel_empty : PanelLift D ρ (emptyPanel (rep x)) (emptyPanel (rep x')) :=
  ⟨rfl, fun i => i.elim0, fun i => i.elim0⟩

/-! The ring of a step. -/

theorem lab_rel {a a'} (h : Lab ρ (sideNumber a) (sideNumber a')) : ρ a a' := by
  obtain ⟨b, b', hr, h1, h2⟩ := h
  rwa [← sideNumber_injective h1, ← sideNumber_injective h2]

section face
variable {y : PalmSample} {z : PeelState (rep y)} {s : F14.Side} {runs : List ℕ} {A B : ED y}

theorem face_dec (hz : z.Valid) (hl : Located z.disk) (hF : EmbeddedFace y.2.1 z s runs A B) {e}
    (hI : FacePanelIdentification y.2.1 z s runs A B e) :
    ∃ (E : S08.Filling) (r : DiskDart E.2 ≃ DiskDart z.disk.filling.2),
      P1615.Good (atRoot z.disk E r) ∧ P1615.FcDec (atRoot z.disk E r) A B s runs (e.trans r.symm) := by
  obtain ⟨E, r, hr⟩ := valid_rooted hz
  obtain ⟨hk, hsum, hper, _, -, -, -, c1, c2, -⟩ := hF
  refine ⟨E, r, P1615.root_good hz hl hr, hr.join hz.1 hI.1, hk, hsum.symm, ?_, fun a => ?_, fun a => ?_, c1, c2⟩
  · change B.filling.1 + 2 = E.1 + runs.length
    rw [hr.per]; exact hper
  · change A.dart a = z.disk.dart (r (r.symm _))
    rw [r.apply_symm_apply]; exact hI.2.1 a
  · change B.dart a = z.disk.dart (r (r.symm _))
    rw [r.apply_symm_apply]; exact hI.2.2 a
end face

theorem dec_ring (h : Outside x x' D D' ρ) {T A B : ED x} {T' A' B' : ED x'} (g : P1615.Good T) (g' : P1615.Good T')
    {s : F14.Side} {runs : List ℕ} {e e'} (hd : P1615.FcDec T A B s runs e) (hd' : P1615.FcDec T' A' B' s runs e')
    (h0 : ρ (T.dart (e (.inl (.inr false)))) (T'.dart (e' (.inl (.inr false)))))
    (h0D : T.dart (e (.inl (.inr false))) ∉ rg D) (hX : ∀ q, T.dart (e (.inr q)) ∉ rg D) (q) :
    ρ (T.dart (e (.inr q))) (T'.dart (e' (.inr q))) := by
  have h1 := P1615.rel_flip h g.loc g'.loc h0 h0D
  rw [← hd.join.1, ← hd'.join.1] at h1
  have h2 := P1615.rel_next h g.loc g'.loc h1 (hd.flip_slot g) (hd'.flip_slot g')
  rw [← hd.join.2.1, ← hd'.join.2.1] at h2
  change ρ (T.dart (e (faceNext _ _ _ (.inl (.inr true))))) (T'.dart (e' (faceNext _ _ _ (.inl (.inr true))))) at h2
  rw [P1615.next_flip (hd.rw g), P1615.next_flip (hd'.rw g')] at h2
  obtain ⟨i, b⟩ := q
  exact (P1615.ring_rel h g.loc g'.loc (hd.rw g) (hd'.rw g') hd.join hd'.join hX h2 i.val i.isLt i.isLt).2.1 b

theorem face_ring (h : Outside x x' D D' ρ) {z : PeelState (rep x)} {z' : PeelState (rep x')} (hz : z.Valid) (hz' : z'.Valid)
    (hl : Located z.disk) (hl' : Located z'.disk) (hact : Lab ρ z.frame.active z'.frame.active) {s : F14.Side} {runs : List ℕ}
    {A B : ED x} {A' B' : ED x'} (hF : EmbeddedFace x.2.1 z s runs A B) (hF' : EmbeddedFace x'.2.1 z' s runs A' B') {e e'}
    (hI : FacePanelIdentification x.2.1 z s runs A B e) (hI' : FacePanelIdentification x'.2.1 z' s runs A' B' e')
    (hD : Disjoint (rg z.disk) (rg D) ∨ rg D ⊆ rg A ∨ rg D ⊆ rg B) (q) :
    ρ (z.disk.dart (e (.inr q))) (z'.disk.dart (e' (.inr q))) ∧ z.disk.dart (e (.inr q)) ∉ rg D := by
  have out : ∀ u, (∀ a, u ≠ .inl (.inl (.inl a))) → (∀ a, u ≠ .inl (.inl (.inr a))) → z.disk.dart (e u) ∉ rg D := by
    intro u h1 h2 hm
    rcases hD with hD | hD | hD
    · exact disjoint_left.1 hD ⟨_, rfl⟩ hm
    · obtain ⟨a, ha⟩ := hD hm
      rw [hI.2.1] at ha
      exact h1 a (e.injective (hz.1 ha)).symm
    · obtain ⟨a, ha⟩ := hD hm
      rw [hI.2.2] at ha
      exact h2 a (e.injective (hz.1 ha)).symm
  have hX : ∀ q, z.disk.dart (e (.inr q)) ∉ rg D := fun q => out _ (by simp) (by simp)
  refine ⟨?_, hX q⟩
  obtain ⟨E, r, g, hd⟩ := face_dec hz hl hF hI
  obtain ⟨E', r', g', hd'⟩ := face_dec hz' hl' hF' hI'
  have t : ∀ u, (atRoot z.disk E r).dart ((e.trans r.symm) u) = z.disk.dart (e u) := fun u =>
    congrArg z.disk.dart (r.apply_symm_apply _)
  have t' : ∀ u, (atRoot z'.disk E' r').dart ((e'.trans r'.symm) u) = z'.disk.dart (e' u) := fun u =>
    congrArg z'.disk.dart (r'.apply_symm_apply _)
  have h0 : ρ (z.disk.dart (e (.inl (.inr false)))) (z'.disk.dart (e' (.inl (.inr false)))) := by
    refine lab_rel ?_
    rw [hI.1.2.2.2, hI'.1.2.2.2]; exact hact
  have h1 : ρ ((atRoot z.disk E r).dart ((e.trans r.symm) (.inl (.inr false))))
      ((atRoot z'.disk E' r').dart ((e'.trans r'.symm) (.inl (.inr false)))) :=
    (congrArg₂ ρ (t _) (t' _)).mpr h0
  exact (congrArg₂ ρ (t _) (t' _)).mp (dec_ring h g g' hd hd' h1
    (fun hm => out _ (by simp) (by simp) ((t _).subst (motive := fun q => q ∈ rg D) hm))
    (fun q hm => hX q ((t _).subst (motive := fun q => q ∈ rg D) hm)) q)

/-- The panel of a step. -/
theorem face_panel (h : Outside x x' D D' ρ) {z : PeelState (rep x)} {z' : PeelState (rep x')} {a : PeelEvent (rep x)}
    {a' : PeelEvent (rep x')} (ha : IsPeelEvent x.2.1 z a) (ha' : IsPeelEvent x'.2.1 z' a')
    (hl : Located z.disk) (hl' : Located z'.disk) (hact : Lab ρ z.frame.active z'.frame.active) (hs : a.step = a'.step)
    (hD : Disjoint (rg z.disk) (rg D) ∨ rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk) :
    PanelLift D ρ (facePanel x.2.1 z a) (facePanel x'.2.1 z' a') := by
  obtain ⟨hz, -, -, -, hm⟩ := ha
  obtain ⟨hz', -, -, -, hm'⟩ := ha'
  rcases a with ⟨st, ins, C, Z⟩
  rcases a' with ⟨st', ins', C', Z'⟩
  dsimp only at hs hm hm' hD
  subst hs
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩
  · exact panel_empty
  cases ins with
  | bridge => cases hm
  | face s1 d1 r1 c1 =>
  cases ins' with
  | bridge => cases hm'
  | face s2 d2 r2 c2 =>
  obtain ⟨-, -, hF, -⟩ := hm
  obtain ⟨-, -, hF', -⟩ := hm'
  have hex : ∃ e, FacePanelIdentification x.2.1 z s runs C Z.disk e := by
    obtain ⟨-, -, -, e, h1, h2, h3, -⟩ := hF; exact ⟨e, h1, h2, h3⟩
  have hex' : ∃ e, FacePanelIdentification x'.2.1 z' s runs C' Z'.disk e := by
    obtain ⟨-, -, -, e, h1, h2, h3, -⟩ := hF'; exact ⟨e, h1, h2, h3⟩
  have key := fun i : Fin (runWord s runs).length => face_ring h hz hz' hl hl' hact hF hF' hex.choose_spec
    hex'.choose_spec hD (i, (runWord s runs)[i])
  have fl : ∀ i, ∃ u u', crossedFlag (z.disk.dart (hex.choose (.inr (i, (runWord s runs)[i])))) = some u ∧
      crossedFlag (z'.disk.dart (hex'.choose (.inr (i, (runWord s runs)[i])))) = some u' ∧
      ρ (.inl u) (.inl u') ∧ (.inl u : Sd x) ∉ rg D := by
    intro i
    obtain ⟨u, hu⟩ := (hl.cross _).1 ((hex.choose_spec.1.2.2.1 (.inr (i, (runWord s runs)[i]))).1 trivial)
    obtain ⟨u', hu'⟩ := (hl'.cross _).1 ((hex'.choose_spec.1.2.2.1 (.inr (i, (runWord s runs)[i]))).1 trivial)
    obtain ⟨k1, k2⟩ := key i
    rw [hu] at k1 k2
    rw [hu'] at k1
    exact ⟨u, u', by rw [hu]; rfl, by rw [hu']; rfl, k1, k2⟩
  simp only [facePanel, dite_eq_left hex, dite_eq_left hex']
  exact ⟨rfl, fun i => ⟨i, rfl, fl i⟩, fun i => ⟨i, rfl, fl i⟩⟩

/-! The central ring. -/

/-- The panel of a cut. -/
def cutPanel {y : PalmSample} {k l : ℕ} (w : RingWord k l) (F : Disk k) (G : Disk l) (e : Sd y ≃ RingDart F G) :
    RingPanel (rep y) :=
  ⟨k+l, k, (fun i => ((List.ofFn w.val).take (i.val+1)).count true - 1),
    (fun i => crossedFlag (e.symm (.inr (i,w.val i)))),
    (fun i => (ringBase w F G i).map (fun a => sideNumber (e.symm a))), w.val⟩

theorem cutting_ring {y : PalmSample} {k l : ℕ} {w : RingWord k l} {F : Disk k} {G : Disk l} {e}
    (h : RingInOriginal (markedLoop y) w F G e) : P1616.Cutting (M := rep y) y.2.2 w F G e := by
  obtain ⟨hf, hn, hc, i, hi, h0⟩ := h
  refine ⟨by omega, hf, hn, hc, fun h => ?_⟩
  refine h0.trans ?_
  exact congrArg (fun i => (Sum.inr (i, true) : RingDart F G)) (Fin.ext hi)

theorem central_eq {y : PalmSample} {pair} (h : embeddedCut (markedLoop y) = some pair) :
    ∃ (k l : ℕ) (w : RingWord k l) (F : Disk k) (G : Disk l) (e : Sd y ≃ RingDart F G),
      P1616.Cutting (M := rep y) y.2.2 w F G e ∧ centralPanel y = cutPanel w F G e ∧
      rg pair.1 = range (fun a => e.symm (.inl (.inl a))) ∧ rg pair.2 = range (fun a => e.symm (.inl (.inr a))) := by
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop y)
      (bluePerimeter (ST1.representative (markedLoop y).map) (markedLoop y).loop)
      (redPerimeter (ST1.representative (markedLoop y).map) (markedLoop y).loop) with
  | none => rw [hq] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [bind, Option.bind] at h
    split at h
    · rename_i hex
      cases Option.some.inj h
      refine ⟨_, _, q.1, q.2.1, q.2.2, hex.choose, cutting_ring hex.choose_spec, ?_, rfl, rfl⟩
      unfold centralPanel
      dsimp only
      split
      · rename_i hq'
        exact absurd (hq.symm.trans hq') (by simp)
      · rename_i q' hq'
        obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
        exact dite_eq_left hex
    · contradiction

theorem cut_panel (h : Outside x x' D D' ρ) {k l k' l' : ℕ} {w : RingWord k l} {F : Disk k} {G : Disk l}
    {e : Sd x ≃ RingDart F G} {w' : RingWord k' l'} {F' : Disk k'} {G' : Disk l'} {e' : Sd x' ≃ RingDart F' G'}
    (H : P1616.Cutting (M := rep x) x.2.2 w F G e) (H' : P1616.Cutting (M := rep x') x'.2.2 w' F' G' e')
    (hD : ∀ m b, P1616.ps e H.pos m b ∉ rg D) : PanelLift D ρ (cutPanel w F G e) (cutPanel w' F' G' e') := by
  have hN := P1616.ring_length h H H' hD
  have hk := P1616.ring_first h H H' hD
  subst hk
  obtain rfl : l' = l := by omega
  obtain rfl := P1616.ring_word h H H' hD
  have fl : ∀ i, ∃ u u', crossedFlag (e.symm (.inr (i, w'.val i))) = some u ∧
      crossedFlag (e'.symm (.inr (i, w'.val i))) = some u' ∧ ρ (.inl u) (.inl u') ∧ (.inl u : Sd x) ∉ rg D := by
    intro i
    have h1 := P1616.ring_related h H H' hD i.val (w'.val i)
    have h2 := hD i.val (w'.val i)
    have hi : P1616.idx H.pos i.val = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    unfold P1616.ps at h1 h2
    rw [hi] at h1 h2
    obtain ⟨u, hu⟩ := (H.cross (e.symm (.inr (i, w'.val i)))).2 (by rw [e.apply_symm_apply]; trivial)
    obtain ⟨u', hu'⟩ := (H'.cross (e'.symm (.inr (i, w'.val i)))).2 (by rw [e'.apply_symm_apply]; trivial)
    rw [hu] at h1 h2
    rw [hu'] at h1
    exact ⟨u, u', by rw [hu]; rfl, by rw [hu']; rfl, h1, h2⟩
  exact ⟨rfl, fun i => ⟨i, rfl, fl i⟩, fun i => ⟨i, rfl, fl i⟩⟩

theorem central_panel (h : Outside x x' D D' ρ) {pair pair'} (hp : embeddedCut (markedLoop x) = some pair)
    (hp' : embeddedCut (markedLoop x') = some pair') (hD : rg D ⊆ rg pair.1 ∨ rg D ⊆ rg pair.2) :
    PanelLift D ρ (centralPanel x) (centralPanel x') := by
  obtain ⟨k, l, w, F, G, e, H, h1, h2, h3⟩ := central_eq hp
  obtain ⟨k', l', w', F', G', e', H', h1', -, -⟩ := central_eq hp'
  rw [h1, h1']
  refine cut_panel h H H' fun m b hm => ?_
  rcases hD with hD | hD
  · have := hD hm
    rw [h2] at this
    obtain ⟨a, ha⟩ := this
    cases e.symm.injective ha
  · have := hD hm
    rw [h3] at this
    obtain ⟨a, ha⟩ := this
    cases e.symm.injective ha

end CriticalFK.P1617
