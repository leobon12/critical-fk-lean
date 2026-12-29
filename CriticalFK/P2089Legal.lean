import CriticalFK.P1984Born
import CriticalFK.P1987Main

/-! P2089. The blueprint read off a chart (`own`), with every caller of the code in it, and the proof that it is legal if every caller with an
inherited list finds a target. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2089
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item stepAt codeItem restOf)
open P1980 (mapF lab)
open P1921 (ent)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address}

/-- The blueprint of the chart x. -/
def own (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Blueprint where
  runs := P1302.centralRuns x
  born := fun b => (childStep x b).getD 0
  sheet := fun a => {
    source := ((mosaicCaller x a).map (·.sourceIndex)).getD 0
    list := if poolBirth x a = a then (List.range (H22.poolLen c x a)).map (ent x a) else []
    steps := (List.range (stopStep c x P m a)).map (stepAt c x a)
    rest := restOf c x P m a }

theorem own_step {t : ℕ} {e} (h : (((own c P m x).sheet a).steps)[t]? = some e) : t < stopStep c x P m a ∧ e = stepAt c x a t := by
  change ((List.range _).map _)[t]? = _ at h
  rw [List.getElem?_map] at h
  obtain ⟨t', h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
  rw [List.getElem_range] at h4
  subst h4
  exact ⟨by simpa using h3, h2.symm⟩

theorem own_get {t : ℕ} (h : t < stopStep c x P m a) : (((own c P m x).sheet a).steps)[t]? = some (stepAt c x a t) := by
  change ((List.range _).map _)[t]? = _
  rw [List.getElem?_map, List.getElem?_range h]; rfl

theorem own_length : ((own c P m x).sheet a).steps.length = stopStep c x P m a := by
  change ((List.range _).map _).length = _
  rw [List.length_map, List.length_range]

theorem own_steps : ((own c P m x).sheet a).steps ≠ [] ↔ 0 < stopStep c x P m a := by
  rw [← List.length_pos_iff_ne_nil, own_length]

theorem own_list (h : poolBirth x a = a) : ((own c P m x).sheet a).list = (List.range (H22.poolLen c x a)).map (ent x a) := by
  change (if _ then _ else _) = _; rw [ite_eq_left h]

theorem own_source {d} (hd : mosaicCaller x a = some d) : ((own c P m x).sheet a).source = d.sourceIndex := by
  change ((mosaicCaller x a).map _).getD 0 = _; rw [hd]; rfl

theorem own_born {l : ℕ} (h : childStep x b = some l) : (own c P m x).born b = l := by
  change (childStep x b).getD 0 = l; rw [h]; rfl

section
variable (W : H22.Whole c P m x)
include W

theorem own_entered {t : ℕ} : t ∈ enteredOf c (own c P m x) a ↔ t ∈ entered c x a := by
  rw [P1596.mem_entered]
  unfold enteredOf
  rw [List.mem_filterMap]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  constructor
  · intro h
    split_ifs at h with h1
    obtain ⟨l, hl⟩ := (whole_half W).kid b hb h1.1 h1.2.1
    refine ⟨h1, ?_⟩
    rw [hl, ← Option.some.inj h, own_born hl]
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1, own_born h2]

/-- The entry which a caller takes, if it finds one. -/
theorem taken' (ha : a ∈ callers c) (hs : H22.Shows c a (poolBirth x a)) {d} (hd : mosaicCaller x a = some d) {j : ℕ} (hj : targetPoolIndex x a = some j) :
    ∃ t, j < H22.poolLen c x (poolBirth x a) ∧ d.target x.2.1 = some t ∧ t ∈ d.eligible ∧ t ≠ d.active ∧
      d.originalRim[ent x (poolBirth x a) j]? = some t ∧ ∀ i < j, ∀ t', d.targetAt x.2.1 i = some t' → t' ∈ d.eligible → t' = d.active := by
  have hlt : j < H22.poolLen c x (poolBirth x a) := by
    unfold H22.poolLen
    have h1 : j + 1 ∈ (callers c).filterMap fun a' => if poolBirth x a' = poolBirth x a ∧ H22.Shows c a' (poolBirth x a) then (targetPoolIndex x a').map (· + 1) else none :=
      List.mem_filterMap.2 ⟨a, ha, by rw [ite_eq_left ⟨rfl, hs⟩, hj]; rfl⟩
    generalize (callers c).filterMap _ = l at h1
    induction l with
    | nil => simp at h1
    | cons u l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
      · exact (ih h1).trans_le (le_max_right _ _)
  have hj' := hj
  unfold targetPoolIndex at hj'
  rw [hd] at hj'
  dsimp only at hj'
  split_ifs at hj' with h1
  obtain rfl := Option.some.inj hj'
  obtain ⟨t, h2, h3, h4⟩ := Nat.find_spec h1
  obtain ⟨-, t', h5, h6⟩ := ent_lt W ha hd (Nat.find h1)
  obtain rfl := Option.some.inj (h2.symm.trans h5)
  refine ⟨t, hlt, ?_, h3, h4, h6, fun i hi t' ht he => ?_⟩
  · unfold FanCaller.target; rw [dite_eq_left h1]; exact h2
  · by_contra hne
    exact Nat.find_min h1 hi ⟨t', ht, he, hne⟩

theorem own_roots (hb : 0 < palmBlue x) (hr : (P1302.centralRuns x).sum = palmRed x) :
    (views x).view [] = rimView (own c P m x).runs.length ((own c P m x).sheet []).source ∧
    (views x).birth [] = [] ∧ (views x).view [0] = rimView (own c P m x).runs.sum ((own c P m x).sheet [0]).source ∧ (views x).birth [0] = [0] := by
  obtain ⟨D, hD⟩ := P1920.caller_some W (P1920.blue_used W)
  obtain ⟨p, hp, r1, r2⟩ := root_callers hD
  obtain ⟨-, l1, l2, -⟩ := P874.central_split x hp
  have hred : 0 < p.2.filling.1 := P1920.size_pos W W.2.2.2.2 r2
  refine ⟨?_, (P1984.fresh_birth hb r1).1 rfl, ?_, (P1984.fresh_birth hb r2).1 rfl⟩
  · rw [own_source r1, fresh_view r1 rfl (by change 0 < p.1.filling.1; omega)]
    change rimView p.1.filling.1 _ = rimView (P1302.centralRuns x).length _
    rw [l1, P1598.central_length]
  · rw [own_source r2, fresh_view r2 rfl hred]
    change rimView p.2.filling.1 _ = rimView (P1302.centralRuns x).sum _
    rw [l2, hr]

theorem own_own (hb : 0 < palmBlue x) (ha : a ∈ callers c) : 0 < ((views x).view a).length ∧
    ((views x).birth a = a → ((own c P m x).sheet a).source < ((views x).view a).length ∧
      ∀ v ∈ ((own c P m x).sheet a).list, v < ((views x).view a).length) ∧
    ((views x).birth a ≠ a → ((own c P m x).sheet a).source = 0 ∧ ((own c P m x).sheet a).list = []) :=
  print_own (R := []) (I := fun _ _ => (.bridge .left 0, ⟨0, pointDisk⟩)) (Z := fun _ => ⟨0, pointDisk⟩) W hb ha

theorem own_aim (ha : a ∈ callers c) (hs : H22.Shows c a (poolBirth x a)) {j : ℕ} (hj : targetPoolIndex x a = some j) :
    (views x).target a ≠ ((own c P m x).sheet a).source ∧
    ∃ v : ℕ, ((own c P m x).sheet ((views x).birth a)).list[j]? = some v ∧ ((views x).view a)[(views x).target a]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < j → ∀ v' : ℕ, ((own c P m x).sheet ((views x).birth a)).list[i']? = some v' → ∀ r : ℕ, ((views x).view a)[r]? = some (v' + 1) →
        r = ((own c P m x).sheet a).source := by
  have G := P1921.st_of W
  obtain ⟨d, hd⟩ := G.caller ha
  obtain ⟨t, h2, h3, h4, h5, h6, h7⟩ := taken' W ha hs hd hj
  have hv := P1647.mosaic_valid hd
  have K := P1921.kin_of G _ rfl ha hd
  have hnd : d.disk.boundary.Nodup := P656.boundary_nodup _ hv.1
  have hsrc : d.sourceIndex < d.disk.boundary.length := by
    rw [P656.boundary_length]; have := P1920.size_pos W ha hd; exact hv.2.2.resolve_right (by omega)
  have hact : d.disk.boundary[d.sourceIndex]? = some d.active := by
    unfold FanCaller.active; rw [List.getElem?_eq_getElem hsrc]; rfl
  have helig : ∀ t ∈ d.eligible, t ∈ d.originalRim := P1920.eligible_rim _ a rfl hd
  have hL : ((own c P m x).sheet ((views x).birth a)).list = (List.range (H22.poolLen c x (poolBirth x a))).map (ent x (poolBirth x a)) :=
    own_list (birth_birth G ha hd)
  have htb : t ∈ d.disk.boundary := hv.2.1 t h4
  rw [hL, target_eq hd, own_source hd, view_eq hd, h3, Option.getD_some]
  have hti := List.idxOf_lt_length_iff.2 htb
  have htg : d.disk.boundary[d.disk.boundary.idxOf t]? = some t := by rw [List.getElem?_eq_getElem hti, List.getElem_idxOf]
  refine ⟨fun h8 => h5 ?_, ent x (poolBirth x a) j, by rw [List.getElem?_map, List.getElem?_range h2]; rfl, ?_, fun i hi v hv' r hr' => ?_⟩
  · rw [h8, hact] at htg; exact (Option.some.inj htg).symm
  · rw [List.getElem?_map, htg]
    exact congrArg some ((P1980.lab_eq K.nodup helig).2 ⟨h4, h6⟩)
  · rw [List.getElem?_map, List.getElem?_range (hi.trans h2)] at hv'
    obtain rfl := Option.some.inj hv'
    rw [List.getElem?_map] at hr'
    obtain ⟨u, hu, hl⟩ := Option.map_eq_some_iff.1 hr'
    obtain ⟨h8, h9⟩ := (P1980.lab_eq K.nodup helig).1 hl
    obtain ⟨-, u', h10, h11⟩ := ent_lt W ha hd i
    obtain rfl := Option.some.inj (h9.symm.trans h11)
    rw [h7 i hi u h10 h8, ← hact] at hu
    exact (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 (hu.trans hact)).1).1 hu

theorem own_walk (ha : a ∈ callers c) (t : ℕ) (e : F14.Step × Filling) (he : ((own c P m x).sheet a).steps[t]? = some e) :
    (lengthStep ((views x).frame a t).lengths e.1).isSome ∧ (views x).frame a (t+1) = survivor ((views x).frame a t) e.1 ∧
      (if t ∈ enteredOf c (own c P m x) a then e.2 = ⟨0, pointDisk⟩ else e.2.1 = e.1.child) := by
  obtain ⟨ht, rfl⟩ := own_step he
  obtain ⟨d, z, e, hd, hz, he, hz', -, h1, h2, h3, -⟩ := step_at W ha ht
  rw [P1598.stepAt_eq he, frame_eq hd hz, frame_eq hd hz', P1980.mapF_lengths]
  simp only [codeItem]
  rw [h2, h1]
  refine ⟨rfl, rfl, ?_⟩
  simp only [own_entered W]
  split_ifs with h4
  · rfl
  · exact h3

theorem own_kids (hb0 : 0 < palmBlue x) (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ e : F14.Step × Filling, ((own c P m x).sheet b.dropLast).steps[(own c P m x).born b]? = some e ∧
    match e.1 with
    | .face _ runs => (views x).view b = rimView runs.sum ((own c P m x).sheet b).source ∧ (views x).birth b = b
    | .bridge s j => if ∃ v ∈ cutView ((views x).frame b.dropLast ((own c P m x).born b)) s j, v ≠ 0
        then (views x).view b = cutView ((views x).frame b.dropLast ((own c P m x).born b)) s j ∧ (views x).birth b = (views x).birth b.dropLast
        else (views x).view b = rimView j ((own c P m x).sheet b).source ∧ (views x).birth b = b := by
  have hp := P1596.drop_mem hb h1 h2
  obtain ⟨l, d, e, q1, q2, q3, q4, q5, q6⟩ := kid_at W hb h1 h2
  obtain ⟨d', z, e', k1, k2, k3, -, -, -, -, k4, k5⟩ := step_at W hp q2
  cases q4.symm.trans k1
  cases q5.symm.trans k3
  have hdisk : (detachedCaller x.2.1 d e).disk = e.child := P843.detached_disk _ _ _
  have hsz := P1920.size_pos W hb q6
  have B := born_of hb0 q6
  rw [own_born q1]
  refine ⟨_, own_get q2, ?_⟩
  rw [P1598.stepAt_eq q5]
  dsimp only [codeItem]
  have hfr : ∀ n, n = e.step.child → (detachedCaller x.2.1 d e).fresh = true →
      (views x).view b = rimView n ((own c P m x).sheet b).source ∧ (views x).birth b = b := by
    intro n hn hf
    refine ⟨?_, B.fresh hf⟩
    rw [fresh_view q6 hf hsz, own_source q6, hdisk, k4, hn]
  cases hs : e.step with
  | face σ r =>
    dsimp only
    refine hfr _ (by rw [hs]; rfl) ?_
    unfold detachedCaller; rw [hs]; rfl
  | bridge σ j =>
    dsimp only
    rw [frame_eq q4 k2, ← k5 σ j hs]
    have hiff : (∃ v ∈ e.child.boundary.map (lab d), v ≠ 0) ↔ d.eligible.filter (· ∈ e.child.boundary) ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_pos_iff_exists_mem]
      constructor
      · rintro ⟨v, hv, h0⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
        exact ⟨t, List.mem_filter.2 ⟨(lab_pos d t).1 h0, by simpa using ht⟩⟩
      · rintro ⟨t, ht⟩
        obtain ⟨h3, h4⟩ := List.mem_filter.1 ht
        exact ⟨_, List.mem_map_of_mem (by simpa using h4), (lab_pos d t).2 h3⟩
    split_ifs with h
    · have h4 := hiff.1 h
      have g : detachedCaller x.2.1 d e = ⟨e.child, d.poolKey, d.originalRim, d.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ := by
        unfold detachedCaller; rw [hs]; exact ite_eq_right h4
      refine ⟨?_, (B.old (by rw [g])).2.2⟩
      rw [view_eq q6, g]
      refine List.map_congr_left fun t ht => ?_
      unfold P1980.lab
      simp only [List.mem_filter, ht, decide_true, and_true]
    · refine hfr j (by rw [hs]; rfl) ?_
      have h4 := not_not.1 (fun h' => h (hiff.2 h'))
      unfold detachedCaller; rw [hs]
      dsimp only
      rw [ite_eq_left h4]; rfl

theorem own_rest (ha : a ∈ callers c) : ((own c P m x).sheet a).rest.1 =
    if ((own c P m x).sheet a).steps = [] then ((views x).view a).length else
      ((views x).frame a ((own c P m x).sheet a).steps.length).perimeter := by
  have G := P1921.st_of W
  obtain ⟨d, hd⟩ := G.caller ha
  rw [own_length, view_length hd]
  change (restOf c x P m a).1 = _
  rw [G.rest_perim ha]
  split_ifs with h
  · rw [Nat.eq_zero_of_not_pos fun h' => own_steps.2 h' h, P1921.perim_zero hd]
  · have h1 := own_steps.1 h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
    obtain ⟨d', z, e, hd', -, -, hz', hv, -⟩ := step_at W ha (t := n) (by omega)
    have hz2 : mosaicState x a (stopStep c x P m a) = some e.after := by rw [hn]; exact hz'
    rw [P1598.perim_eq hz2, frame_eq hd' hz2]
    have hval : e.after.Valid := P1649.valid_state hd (by have := G.stop_le ha; omega) hz2
    rw [P656.valid_perimeter hval]
    simp [SlotFrame.perimeter, SideLengths.perimeter, SlotFrame.lengths, mapF]

theorem own_legal (hb0 : 0 < palmBlue x)
    (hA : ∀ a ∈ callers c, H22.Shows c a (poolBirth x a) → ∃ j, targetPoolIndex x a = some j) : Legal c (own c P m x) (views x) where
  ring := by change 0 < (P1302.centralRuns x).length; rw [P1598.central_length]; exact hb0
  roots := by
    obtain ⟨D, hD⟩ := P1920.caller_some W (P1920.blue_used W)
    obtain ⟨p, hp, -⟩ := root_callers hD
    exact own_roots W hb0 (P1598.central_sum W.1 hp)
  own := fun a ha => own_own W hb0 ha
  aim := fun a ha h => by
    have hs : H22.Shows c a (poolBirth x a) := h.elim (fun h => .inl (P1920.step_reads W (own_steps.1 h))) id
    obtain ⟨j, hj⟩ := hA a ha hs
    obtain ⟨h1, h2⟩ := own_aim W ha hs hj
    exact ⟨h1, j, h2⟩
  start := fun a ha => by
    obtain ⟨d, hd⟩ := P1920.caller_some W ha
    rw [frame_eq hd (P874.requestState_zero hd), view_eq hd, own_source hd, target_eq hd]
    exact P1980.frameAt_map _ _ _ _ (by rw [P656.boundary_length]; exact P1920.size_pos W ha hd)
  walk := fun a ha => own_walk W ha
  rest := fun a ha => own_rest W ha
  kids := fun b hb h1 h2 => own_kids W hb0 hb h1 h2
  apart := fun b hb b' hb' h1 h2 h1' h2' hp h => by
    have H := whole_half W
    obtain ⟨l, hl⟩ := H.kid b hb h1 h2
    obtain ⟨l', hl'⟩ := H.kid b' hb' h1' h2'
    rw [own_born hl, own_born hl'] at h
    exact H.inj b hb b' hb' h1 h2 h1' h2' hp (by rw [hl, hl', h])

theorem own_aims (hA : ∀ a ∈ callers c, H22.Shows c a (poolBirth x a) → ∃ j, targetPoolIndex x a = some j) : P1987.Aims c x (own c P m x) (views x) := by
  intro a hr
  have ha := P1920.reads_mem hr
  obtain ⟨j, hj⟩ := hA a ha (.inl hr)
  obtain ⟨-, v, h⟩ := own_aim W ha (.inl hr) hj
  exact ⟨j, v, hj, h⟩

end
end CriticalFK.P2089
