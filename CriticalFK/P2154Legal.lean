import CriticalFK.P2154Trim

/-! P2154. The blueprint read off a realized chart of a `Shut` code is legal, first part: `P1984Legal` with lists of the length `P2119.seen`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

variable {R : List ℕ} {I : S12.Address → ℕ → Item} {Z : S12.Address → Filling}

def print (c : FiniteChartCode) (N : ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (R : List ℕ) (I : S12.Address → ℕ → Item) (Z : S12.Address → Filling) : Blueprint where
  runs := R
  born := fun b => (childStep x b).getD 0
  sheet := fun a => {
    source := ((mosaicCaller x a).map (·.sourceIndex)).getD 0
    list := if poolBirth x a = a then (List.range (seen c N x a)).map (ent x a) else []
    steps := (List.range (stopStep c x P m a)).map fun t => ((I a t).1, if t ∈ entered (trim c x) x a then ⟨0, pointDisk⟩ else (I a t).2)
    rest := Z a }

theorem print_step {t : ℕ} {e} (h : (((print c N P m x R I Z).sheet a).steps)[t]? = some e) :
    t < stopStep c x P m a ∧ e = ((I a t).1, if t ∈ entered (trim c x) x a then ⟨0, pointDisk⟩ else (I a t).2) := by
  change ((List.range _).map _)[t]? = _ at h
  rw [List.getElem?_map] at h
  obtain ⟨t', h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
  rw [List.getElem_range] at h4
  subst h4
  exact ⟨by simpa using h3, h2.symm⟩

theorem print_get {t : ℕ} (h : t < stopStep c x P m a) :
    (((print c N P m x R I Z).sheet a).steps)[t]? = some ((I a t).1, if t ∈ entered (trim c x) x a then ⟨0, pointDisk⟩ else (I a t).2) := by
  change ((List.range _).map _)[t]? = _
  rw [List.getElem?_map, List.getElem?_range h]; rfl

theorem print_length : ((print c N P m x R I Z).sheet a).steps.length = stopStep c x P m a := by
  change ((List.range _).map _).length = _
  rw [List.length_map, List.length_range]

theorem print_steps : ((print c N P m x R I Z).sheet a).steps ≠ [] ↔ 0 < stopStep c x P m a := by
  rw [← List.length_pos_iff_ne_nil, print_length]

theorem print_list (h : poolBirth x a = a) : ((print c N P m x R I Z).sheet a).list = (List.range (seen c N x a)).map (ent x a) := by
  change (if _ then _ else _) = _; rw [ite_eq_left h]

theorem print_source {d} (hd : mosaicCaller x a = some d) : ((print c N P m x R I Z).sheet a).source = d.sourceIndex := by
  change ((mosaicCaller x a).map _).getD 0 = _; rw [hd]; rfl

theorem print_born {l : ℕ} (h : childStep x b = some l) : (print c N P m x R I Z).born b = l := by
  change (childStep x b).getD 0 = l; rw [h]; rfl

section
variable (W : Good c P m x)
include W

theorem print_entered {t : ℕ} : t ∈ enteredOf (trim c x) (print c N P m x R I Z) a ↔ t ∈ entered (trim c x) x a := by
  rw [P1596.mem_entered]
  unfold enteredOf
  rw [List.mem_filterMap]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  constructor
  · intro h
    split_ifs at h with h1
    obtain ⟨l, hl⟩ := (whole_half W).kid b ((trim_callers W).1 hb).1 h1.1 h1.2.1
    refine ⟨h1, ?_⟩
    rw [hl, ← Option.some.inj h, print_born hl]
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1, print_born h2]

theorem trim_entered {t : ℕ} (h : t ∈ entered (trim c x) x a) : t ∈ entered c x a := by
  obtain ⟨b, hb, h1, h2⟩ := P1596.mem_entered.1 h
  exact P1596.mem_entered.2 ⟨b, ((trim_callers W).1 hb).1, h1, h2⟩

/-- The entry which a reader takes. -/
theorem taken (h : readsTarget c a) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    ∃ t j, targetPoolIndex x a = some j ∧ j < seen c N x (poolBirth x a) ∧ d.target x.2.1 = some t ∧ t ∈ d.eligible ∧ t ≠ d.active ∧
      d.originalRim[ent x (poolBirth x a) j]? = some t ∧ ∀ i < j, ∀ t', d.targetAt x.2.1 i = some t' → t' ∈ d.eligible → t' = d.active := by
  obtain ⟨j, hj⟩ := P1920.index_some W.1 h
  have hlt := P2119.index_lt (N := N) h hj
  have hj' := hj
  unfold targetPoolIndex at hj'
  rw [hd] at hj'
  dsimp only at hj'
  split_ifs at hj' with h1
  obtain rfl := Option.some.inj hj'
  obtain ⟨t, h2, h3, h4⟩ := Nat.find_spec h1
  obtain ⟨-, t', h5, h6⟩ := ent_lt W ha hd (Nat.find h1)
  obtain rfl := Option.some.inj (h2.symm.trans h5)
  refine ⟨t, _, hj, hlt, ?_, h3, h4, h6, fun i hi t' ht he => ?_⟩
  · unfold FanCaller.target; rw [dite_eq_left h1]; exact h2
  · by_contra hne
    exact Nat.find_min h1 hi ⟨t', ht, he, hne⟩

/-- A step of the chart with its two states. -/
theorem step_at (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) : ∃ d z e, mosaicCaller x a = some d ∧ mosaicState x a t = some z ∧
    (mosaicTrace x a)[t]? = some e ∧ mosaicState x a (t+1) = some e.after ∧ IsPeelEvent x.2.1 z e ∧
    mapF (lab d) e.after.frame = survivor (mapF (lab d) z.frame) e.step ∧ lengthStep z.frame.lengths e.step = some e.after.frame.lengths ∧
    e.child.filling.1 = e.step.child ∧ ∀ s j, e.step = .bridge s j → e.child.boundary.map (lab d) = cutView (mapF (lab d) z.frame) s j := by
  have G := W
  obtain ⟨d, hd⟩ := (caller G) ha
  obtain ⟨e, he⟩ : ∃ e, (mosaicTrace x a)[t]? = some e := ⟨_, List.getElem?_eq_getElem (ht.trans_le ((stop_le G) ha))⟩
  obtain ⟨z, hz, hv, -, -, hz'⟩ := step_data hd he
  have K := kin_of G _ rfl ha hd
  have ho := P1648.old_run hd K.old hz
  have hf : ∀ t ∉ d.originalRim, lab d t = 0 := fun t ht => by
    unfold P1980.lab
    exact ite_eq_right fun h => ht (P1920.eligible_rim _ a rfl hd t h)
  exact ⟨d, z, e, hd, hz, he, hz', hv, P1980.event_map hv ho hf, hv.2.2.2.1, P1615.event_child_per hv, fun s j hs => P1980.child_map hv _ hs⟩

theorem print_roots (hb : 0 < palmBlue x) (S : Swap c P m x R I Z) : (views x).view [] = rimView (print c N P m x R I Z).runs.length ((print c N P m x R I Z).sheet []).source ∧
    (views x).birth [] = [] ∧ (views x).view [0] = rimView (print c N P m x R I Z).runs.sum ((print c N P m x R I Z).sheet [0]).source ∧ (views x).birth [0] = [0] := by
  obtain ⟨D, hD⟩ := P2119.caller_some W (P2119.blue_used W)
  obtain ⟨p, hp, r1, r2⟩ := root_callers hD
  obtain ⟨-, l1, l2, -⟩ := P874.central_split x hp
  have hred : 0 < p.2.filling.1 := P2119.size_pos W W.2.2.2.2 r2
  refine ⟨?_, (fresh_birth hb r1).1 rfl, ?_, (fresh_birth hb r2).1 rfl⟩
  · rw [print_source r1, fresh_view r1 rfl (by change 0 < p.1.filling.1; omega)]
    change rimView p.1.filling.1 _ = rimView R.length _
    rw [l1, S.len]
  · rw [print_source r2, fresh_view r2 rfl hred]
    change rimView p.2.filling.1 _ = rimView R.sum _
    rw [l2, S.sum]

theorem print_own (hb : 0 < palmBlue x) (ha : a ∈ callers c) : 0 < ((views x).view a).length ∧
    ((views x).birth a = a → ((print c N P m x R I Z).sheet a).source < ((views x).view a).length ∧
      ∀ v ∈ ((print c N P m x R I Z).sheet a).list, v < ((views x).view a).length) ∧
    ((views x).birth a ≠ a → ((print c N P m x R I Z).sheet a).source = 0 ∧ ((print c N P m x R I Z).sheet a).list = []) := by
  have G := W
  obtain ⟨d, hd⟩ := (caller G) ha
  have h0 := P2119.size_pos W ha hd
  rw [view_length hd, print_source hd]
  refine ⟨h0, fun h => ⟨(P1647.mosaic_valid hd).2.2.resolve_right (by omega), fun v hv => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [print_list h] at hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    have h1 := (ent_lt W ha hd j).1
    rw [show poolBirth x a = a from h] at h1
    obtain ⟨D, b, rfl⟩ := P1920.fresh_form hd ((fresh_birth hb hd).2 h)
    refine h1.trans_eq ?_
    change (D.boundary.rotate _).length = D.filling.1
    rw [List.length_rotate, P656.boundary_length]
  · refine old_source G ha hd ?_
    by_contra hf
    exact h ((fresh_birth hb hd).1 (by simpa using hf))
  · change (if _ then _ else _) = _; exact ite_eq_right h

theorem print_aim (ha : a ∈ callers (trim c x)) (h : ((print c N P m x R I Z).sheet a).steps ≠ [] ∨ H22.Shows (trim c x) a ((views x).birth a)) :
    (views x).target a ≠ ((print c N P m x R I Z).sheet a).source ∧
    ∃ i v : ℕ, ((print c N P m x R I Z).sheet ((views x).birth a)).list[i]? = some v ∧ ((views x).view a)[(views x).target a]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < i → ∀ v' : ℕ, ((print c N P m x R I Z).sheet ((views x).birth a)).list[i']? = some v' → ∀ r : ℕ, ((views x).view a)[r]? = some (v' + 1) →
        r = ((print c N P m x R I Z).sheet a).source := by
  have G := W
  have hr : readsTarget c a := trim_shown W ha (h.imp_left print_steps.1)
  have hac := ((trim_callers W).1 ha).1
  obtain ⟨d, hd⟩ := (caller G) hac
  obtain ⟨t, j, h1, h2, h3, h4, h5, h6, h7⟩ := taken W hr hac hd
  have hv := P1647.mosaic_valid hd
  have K := kin_of G _ rfl hac hd
  have hnd : d.disk.boundary.Nodup := P656.boundary_nodup _ hv.1
  have hsrc : d.sourceIndex < d.disk.boundary.length := by
    rw [P656.boundary_length]; have := P2119.size_pos W hac hd; exact hv.2.2.resolve_right (by omega)
  have hact : d.disk.boundary[d.sourceIndex]? = some d.active := by
    unfold FanCaller.active; rw [List.getElem?_eq_getElem hsrc]; rfl
  have helig : ∀ t ∈ d.eligible, t ∈ d.originalRim := P1920.eligible_rim _ a rfl hd
  have hL : ((print c N P m x R I Z).sheet ((views x).birth a)).list = (List.range (seen c N x (poolBirth x a))).map (ent x (poolBirth x a)) :=
    print_list (birth_birth G hac hd)
  have htb : t ∈ d.disk.boundary := hv.2.1 t h4
  rw [hL, target_eq hd, print_source hd, view_eq hd, h3, Option.getD_some]
  have hti := List.idxOf_lt_length_iff.2 htb
  have htg : d.disk.boundary[d.disk.boundary.idxOf t]? = some t := by rw [List.getElem?_eq_getElem hti, List.getElem_idxOf]
  refine ⟨fun h8 => h5 ?_, j, ent x (poolBirth x a) j, by rw [List.getElem?_map, List.getElem?_range h2]; rfl, ?_, fun i hi v hv' r hr' => ?_⟩
  · rw [h8, hact] at htg; exact (Option.some.inj htg).symm
  · rw [List.getElem?_map, htg]
    exact congrArg some ((P1980.lab_eq K.nodup helig).2 ⟨h4, h6⟩)
  · rw [List.getElem?_map, List.getElem?_range (hi.trans h2)] at hv'
    obtain rfl := Option.some.inj hv'
    rw [List.getElem?_map] at hr'
    obtain ⟨u, hu, hl⟩ := Option.map_eq_some_iff.1 hr'
    obtain ⟨h8, h9⟩ := (P1980.lab_eq K.nodup helig).1 hl
    obtain ⟨-, u', h10, h11⟩ := ent_lt W hac hd i
    obtain rfl := Option.some.inj (h9.symm.trans h11)
    rw [h7 i hi u h10 h8, ← hact] at hu
    exact (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 (hu.trans hact)).1).1 hu

theorem print_walk (S : Swap c P m x R I Z) (ha : a ∈ callers c) (t : ℕ) (e : F14.Step × Filling) (he : ((print c N P m x R I Z).sheet a).steps[t]? = some e) :
    (lengthStep ((views x).frame a t).lengths e.1).isSome ∧ (views x).frame a (t+1) = survivor ((views x).frame a t) e.1 ∧
      (if t ∈ enteredOf (trim c x) (print c N P m x R I Z) a then e.2 = ⟨0, pointDisk⟩ else e.2.1 = e.1.child) := by
  obtain ⟨ht, rfl⟩ := print_step he
  obtain ⟨d, z, e, hd, hz, he, hz', -, h1, h2, -, -⟩ := step_at W ha ht
  obtain ⟨k1, k2, k3⟩ := S.step a ha t ht e he
  rw [frame_eq hd hz, frame_eq hd hz', P1980.mapF_lengths, k1.lengthStep, h2, k1.survivor, h1]
  refine ⟨rfl, rfl, ?_⟩
  simp only [print_entered W]
  split_ifs with h3
  · rfl
  · exact k3

theorem print_rest (S : Swap c P m x R I Z) (ha : a ∈ callers c) : ((print c N P m x R I Z).sheet a).rest.1 =
    if ((print c N P m x R I Z).sheet a).steps = [] then ((views x).view a).length else
      ((views x).frame a ((print c N P m x R I Z).sheet a).steps.length).perimeter := by
  obtain ⟨d, hd⟩ := P2119.caller_some W ha
  rw [print_length, view_length hd]
  change (Z a).1 = _
  split_ifs with h
  · exact (S.rest a ha).1 d hd (Nat.eq_zero_of_not_pos fun h' => print_steps.2 h' h)
  · have h1 := print_steps.1 h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
    obtain ⟨d', z, e, hd', -, -, hz', -⟩ := step_at W ha (t := n) (by omega)
    have hz2 : mosaicState x a (stopStep c x P m a) = some e.after := by rw [hn]; exact hz'
    rw [(S.rest a ha).2 _ h1 hz2, frame_eq hd' hz2]
    simp [SlotFrame.perimeter, mapF]

end

end CriticalFK.P2154
