import CriticalFK.P2016Marks
import CriticalFK.P2016Order
import CriticalFK.P1984Good

/-! P2016, copy for the `Scene` without `IsProper` of: P2094 (`P1987.Gap7`): the slots of the callers of the map y carry the labels of the views of the blueprint, so every reader of y takes the
entry of the target list which it takes in x. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2016.T2094
open I01 S08 S03 P1402 P1893 P1987
open P1302 (callers childStep readsTarget)
open P1980 (mapF lab)
open P1984 (view_eq fresh_view fresh_birth caller_next)
open P799 (OldBoundary)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} {k' : RawChartKey c} {B : Blueprint} {W : Views}
  {a b : S12.Address}

/-- The slots of the caller d carry the labels of the view of a, and its list is that of its birth. -/
structure Named (c : FiniteChartCode) (B : Blueprint) (W : Views) (y : PalmSample) (a : S12.Address)
    (d : FanCaller (ST1.representative y.2.1.1.1)) : Prop where
  view : d.disk.boundary.map (lab d) = W.view a
  source : d.sourceIndex = (B.sheet a).source
  old : OldBoundary d.originalRim d.disk
  nodup : d.originalRim.Nodup
  birth : W.birth a ∈ callers c ∧ ∃ D, mosaicCaller y (W.birth a) = some D ∧ D.fresh = true ∧ D.originalRim = d.originalRim ∧ D.poolKey = d.poolKey

theorem child_call {p : S12.Address} {s l : ℕ} (hs : b = P873.child p s) {d e} (hd : mosaicCaller y p = some d) (h : childStep y b = some l)
    (he : (mosaicTrace y p)[l]? = some e) : mosaicCaller y b = some (detachedCaller y.2.1 d e) := by
  subst hs; exact caller_next hd h he

variable (S : Scene c P m x P' k' m' B W y)
include S

theorem size_y (ha : a ∈ callers c) {d} (hd : mosaicCaller y a = some d) : d.disk.filling.1 = (W.view a).length ∧
    (d.fresh = true → d.sourceIndex = (B.sheet a).source) ∧ (d.fresh = true ↔ W.birth a = a) ∧
    (d.fresh = true → P1920.slotsOf y.2.1 d (B.sheet a).list.length = (B.sheet a).list) := by
  obtain ⟨d', hd', -, -, hf, hc, hl, -⟩ := S.plays.2 a ha
  cases hd.symm.trans hd'
  refine ⟨congrArg P1302.CallerCode.size hc, fun h => ?_, hf, hl⟩
  have h2 := congrArg P1302.CallerCode.source hc
  simpa [P1302.codeOf, h] using h2

theorem named_fresh (ha : a ∈ callers c) {d} (hd : mosaicCaller y a = some d) (hf : d.fresh = true) : Named c B W y a d := by
  obtain ⟨h1, h2, h3, -⟩ := size_y S ha hd
  have hb := h3.1 hf
  have hv := P1647.mosaic_valid hd
  refine ⟨?_, h2 hf, ?_, ?_, by rw [hb]; exact ⟨ha, d, hd, hf, rfl, rfl⟩⟩
  · rw [← view_eq hd, fresh_view hd hf (by rw [h1]; exact (S.legal.own a ha).1), h1, h2 hf]
    exact (P1980.birth_view S.legal ha hb).symm
  · obtain ⟨D, u, rfl⟩ := P1920.fresh_form hd hf
    exact fun t ht => P866.old_at_self hv.1 t (List.mem_rotate.1 ht)
  · obtain ⟨D, u, rfl⟩ := P1920.fresh_form hd hf
    exact List.nodup_rotate.2 (P656.boundary_nodup D hv.1)

/-- The frames of y carry the labels of the frames of the blueprint. -/
theorem frames (ha : a ∈ callers c) {d} (hd : mosaicCaller y a = some d) (N : Named c B W y a d) (h0 : (B.sheet a).steps ≠ []) :
    ∀ t ≤ (B.sheet a).steps.length, ∃ z, mosaicState y a t = some z ∧ mapF (lab d) z.frame = W.frame a t := by
  have hf : ∀ t ∉ d.originalRim, lab d t = 0 := fun t ht => by
    unfold P1980.lab
    exact ite_eq_right fun h => ht (P1920.eligible_rim _ a rfl hd t h)
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨_, P874.requestState_zero hd, ?_⟩
    obtain ⟨d', hd', -, -, -, -, -, ht⟩ := S.plays.2 a ha
    have ht := ht (.inl h0)
    unfold P965.targetAt at ht
    rw [hd, Option.map_some, Option.getD_some] at ht
    have ht : d.disk.boundary.idxOf ((d.target y.2.1).getD d.active) = W.target a := by exact_mod_cast ht
    rw [S.legal.start a ha, ← N.view, ← N.source, ← ht]
    exact P1980.frameAt_map _ _ _ _ (by rw [P656.boundary_length, (size_y S ha hd).1]; exact (S.legal.own a ha).1)
  | succ t ih =>
    intro ht
    obtain ⟨z, hz, h1⟩ := ih (by omega)
    obtain ⟨e, he, hB⟩ := T2095.step_y S ha (n := t) (by omega)
    obtain ⟨z', hz', hv, -, -, hz2⟩ := P872.step_data hd he
    cases hz.symm.trans hz'
    refine ⟨_, hz2, ?_⟩
    rw [P1980.event_map hv (P1648.old_run hd N.old hz) hf, h1, (S.legal.walk a ha t _ hB).2.1]
    rfl

theorem named_kid (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) {d} (hd : mosaicCaller y b.dropLast = some d)
    (N : Named c B W y b.dropLast d) {d'} (hd' : mosaicCaller y b = some d') : Named c B W y b d' := by
  by_cases hf' : d'.fresh = true
  · exact named_fresh S hb hd' hf'
  have ha := P1596.drop_mem hb h1 h2
  obtain ⟨s4, -, s3, -⟩ := size_y S hb hd'
  have hne : W.birth b ≠ b := fun h => hf' (s3.2 h)
  obtain ⟨_, -, hborn, -⟩ := S.plays.2 b hb
  have hborn := hborn h1 h2
  obtain ⟨g, hg, hkid⟩ := S.legal.kids b hb h1 h2
  have hlt := (List.getElem?_eq_some_iff.1 hg).1
  obtain ⟨e, he, hB⟩ := T2095.step_y S ha hlt
  have hge : g.1 = e.step := by rw [hg, Option.some.injEq] at hB; rw [hB]; rfl
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  have hcall : mosaicCaller y b = some (detachedCaller y.2.1 d e) := child_call hs hd hborn he
  cases hd'.symm.trans hcall
  rcases P1595.detached_cases (x := y.2.1) d e with ⟨u, hf⟩ | hf
  · exact absurd (by rw [hf]; rfl) hf'
  obtain ⟨z, hz, hfr⟩ := frames S ha hd N (List.ne_nil_of_length_pos (by omega)) _ hlt.le
  obtain ⟨z', hz', hv, -⟩ := P872.step_data hd he
  cases hz.symm.trans hz'
  have hold : OldBoundary d.originalRim (detachedCaller y.2.1 d e).disk :=
    P1648.old_down hd N.old (.single ⟨s, hs⟩) hd'
  have hsrc := ((S.legal.own b hb).2.2 hne).1
  rw [hge] at hkid
  cases hst : e.step with
  | face σ r => rw [hst] at hkid; exact absurd hkid.2 hne
  | bridge σ j =>
    rw [hst] at hkid
    dsimp only at hkid
    split_ifs at hkid with hx
    swap; · exact absurd hkid.2 hne
    rw [hf] at hold ⊢
    refine ⟨?_, hsrc.symm, hold, N.nodup, by rw [hkid.2]; exact N.birth⟩
    rw [hkid.1, ← hfr, ← P1980.child_map hv _ hst]
    refine List.map_congr_left fun t ht => ?_
    unfold P1980.lab
    simp only [List.mem_filter, ht, decide_true, and_true]

/-- **Every caller of y carries the labels of its view.** -/
theorem named : ∀ (n : ℕ) (a : S12.Address), a.length = n → a ∈ callers c → ∀ d, mosaicCaller y a = some d → Named c B W y a d := by
  intro n
  induction n with
  | zero =>
    intro a h ha d hd
    obtain rfl := List.eq_nil_of_length_eq_zero h
    exact named_fresh S ha hd ((size_y S ha hd).2.2.1.2 S.legal.roots.2.1)
  | succ n ih =>
    intro a h ha d hd
    by_cases h0 : a = [0]
    · subst h0
      exact named_fresh S ha hd ((size_y S ha hd).2.2.1.2 S.legal.roots.2.2.2)
    have h1 : a ≠ [] := by rintro rfl; simp at h
    have hp := P1596.drop_mem ha h1 h0
    obtain ⟨d₀, hd₀, -⟩ := S.plays.2 _ hp
    exact named_kid S ha h1 h0 hd₀ (ih _ (by rw [List.length_dropLast]; omega) hp d₀ hd₀) hd

/-- **The entry of a reader.** -/
theorem index (hr : readsTarget c a) : targetPoolIndex y a = targetPoolIndex x a := by
  have ha := P1920.reads_mem hr
  obtain ⟨d, hd, -⟩ := S.plays.2 a ha
  have N := named S _ a rfl ha d hd
  obtain ⟨i, v, h1, h2, h3, h4⟩ := S.aims a hr
  obtain ⟨hb, D, hD, hDf, hrim, hkey⟩ := N.birth
  have hv := P1647.mosaic_valid hd
  have helig : ∀ t ∈ d.eligible, t ∈ d.originalRim := P1920.eligible_rim _ a rfl hd
  have hnd : d.disk.boundary.Nodup := P656.boundary_nodup _ hv.1
  have hlen : 0 < d.disk.boundary.length := by rw [P656.boundary_length, (size_y S ha hd).1]; exact (S.legal.own a ha).1
  have hsrc : d.sourceIndex < d.disk.boundary.length := by
    rw [P656.boundary_length] at hlen ⊢; exact hv.2.2.resolve_right (by omega)
  have hact : d.disk.boundary[d.sourceIndex]? = some d.active := by
    unfold FanCaller.active; rw [List.getElem?_eq_getElem hsrc]; rfl
  have hrpos : 0 < d.originalRim.length := by
    have h5 : ∃ t, t ∈ d.eligible := by
      rw [← N.view, List.getElem?_map] at h3
      obtain ⟨t, -, h5⟩ := Option.map_eq_some_iff.1 h3
      exact ⟨t, ((P1980.lab_eq N.nodup helig).1 h5).1⟩
    obtain ⟨t, h5⟩ := h5
    exact List.length_pos_of_mem (helig t h5)
  -- the entries of the list
  have entry : ∀ j v, (B.sheet (W.birth a)).list[j]? = some v → ∃ t, d.targetAt y.2.1 j = some t ∧ d.originalRim[v]? = some t := by
    intro j v hj
    obtain ⟨t, g1, g2⟩ := P1984.target_some hrpos j
    refine ⟨t, g1, ?_⟩
    have g3 := (size_y S hb hD).2.2.2 hDf
    have g4 : D.targetAt y.2.1 j = d.targetAt y.2.1 j := by unfold FanCaller.targetAt; rw [hrim, hkey]
    have hjl := (List.getElem?_eq_some_iff.1 hj).1
    rw [← g3] at hj
    unfold P1920.slotsOf at hj
    rw [List.getElem?_map, List.getElem?_range hjl, Option.map_some, g4, g1, hrim] at hj
    rw [← Option.some.inj hj]
    exact List.getElem?_idxOf g2
  obtain ⟨t, k1, k2⟩ := entry i v h2
  have h3' := h3
  rw [← N.view, List.getElem?_map] at h3'
  obtain ⟨u, k3, k4⟩ := Option.map_eq_some_iff.1 h3'
  obtain ⟨k5, k6⟩ := (P1980.lab_eq N.nodup helig).1 k4
  obtain rfl := Option.some.inj (k2.symm.trans k6)
  have hne : t ≠ d.active := fun h => by
    refine (S.legal.aim a ha (.inr (.inl hr))).1 ?_
    rw [← N.source]
    rw [h, ← hact] at k3
    exact ((hnd.getElem?_inj hsrc).1 k3.symm).symm
  have hex : ∃ j, ∃ t, d.targetAt y.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨i, t, k1, k5, hne⟩
  rw [h1]
  unfold targetPoolIndex
  rw [hd]
  dsimp only
  rw [dite_eq_left hex, Option.some.injEq, Nat.find_eq_iff]
  refine ⟨⟨t, k1, k5, hne⟩, ?_⟩
  rintro i' hi' ⟨t', q1, q2, q3⟩
  have hl : i' < (B.sheet (W.birth a)).list.length := hi'.trans (List.getElem?_eq_some_iff.1 h2).1
  obtain ⟨t'', q4, q5⟩ := entry i' _ (List.getElem?_eq_getElem hl)
  cases q1.symm.trans q4
  obtain ⟨r, hr'⟩ := List.mem_iff_getElem?.1 (hv.2.1 _ q2)
  have q6 := h4 i' hi' _ (List.getElem?_eq_getElem hl) r (by
    rw [← N.view, List.getElem?_map, hr']
    exact congrArg some ((P1980.lab_eq N.nodup helig).2 ⟨q2, q5⟩))
  rw [q6, ← N.source, hact] at hr'
  exact q3 (Option.some.inj hr').symm

end CriticalFK.P2016.T2094
