import CriticalFK.P2154Legal

/-! P2154. The blueprint is legal, second part (`P1984Born`), and its names select its steps (`P1984Jumps`). -/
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

section
variable (W : Good c P m x)
include W

/-- A child as a caller: born at a step before the stop of its parent. -/
theorem kid_at (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : ∃ l d e, childStep x b = some l ∧ l < stopStep c x P m b.dropLast ∧ l ∈ entered c x b.dropLast ∧
    mosaicCaller x b.dropLast = some d ∧ (mosaicTrace x b.dropLast)[l]? = some e ∧ mosaicCaller x b = some (detachedCaller x.2.1 d e) := by
  obtain ⟨d, l, e, q1, q2, q3, q4⟩ := P2119.child_some W hb h1 h2
  have hm : l ∈ entered c x b.dropLast := P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, q2⟩
  exact ⟨l, d, e, q2, P1597.entered_lt hm, hm, q1, by rw [P1921.trace_eq q1]; exact q3, q4⟩

theorem print_kids (hb0 : 0 < palmBlue x) (S : Swap c P m x R I Z) (hb : b ∈ callers (trim c x)) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ e : F14.Step × Filling, ((print c N P m x R I Z).sheet b.dropLast).steps[(print c N P m x R I Z).born b]? = some e ∧
    match e.1 with
    | .face _ runs => (views x).view b = rimView runs.sum ((print c N P m x R I Z).sheet b).source ∧ (views x).birth b = b
    | .bridge s j => if ∃ v ∈ cutView ((views x).frame b.dropLast ((print c N P m x R I Z).born b)) s j, v ≠ 0
        then (views x).view b = cutView ((views x).frame b.dropLast ((print c N P m x R I Z).born b)) s j ∧ (views x).birth b = (views x).birth b.dropLast
        else (views x).view b = rimView j ((print c N P m x R I Z).sheet b).source ∧ (views x).birth b = b := by
  have hbc := ((trim_callers W).1 hb).1
  have hp := P1596.drop_mem hbc h1 h2
  obtain ⟨l, d, e, q1, q2, q3, q4, q5, q6⟩ := kid_at W hbc h1 h2
  obtain ⟨d', z, e', k1, k2, k3, -, -, -, -, k4, k5⟩ := step_at W hp q2
  cases q4.symm.trans k1
  cases q5.symm.trans k3
  obtain ⟨s1, s2, -⟩ := S.step _ hp l q2 e q5
  have s2 := s2 q3
  have hdisk : (detachedCaller x.2.1 d e).disk = e.child := P843.detached_disk _ _ _
  have hsz := P2119.size_pos W hbc q6
  have B := born_of hb0 q6
  rw [print_born q1]
  refine ⟨_, print_get q2, ?_⟩
  dsimp only
  have hfr : ∀ n, n = e.step.child → (detachedCaller x.2.1 d e).fresh = true →
      (views x).view b = rimView n ((print c N P m x R I Z).sheet b).source ∧ (views x).birth b = b := by
    intro n hn hf
    refine ⟨?_, B.fresh hf⟩
    rw [fresh_view q6 hf hsz, print_source q6, hdisk, k4, hn]
  cases hs : e.step with
  | face σ r =>
    rw [hs] at s1
    obtain ⟨r', h3, -⟩ := s1.child_face
    rw [h3]
    dsimp only
    refine hfr _ (by rw [← s2, h3]; rfl) ?_
    unfold detachedCaller; rw [hs]; rfl
  | bridge σ j =>
    rw [hs] at s1
    rw [s1.child_bridge]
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

theorem print_legal (hb0 : 0 < palmBlue x) (S : Swap c P m x R I Z) : Legal (trim c x) (print c N P m x R I Z) (views x) where
  ring := by change 0 < R.length; rw [S.len]; exact hb0
  roots := print_roots W hb0 S
  own := fun a ha => print_own W hb0 ((trim_callers W).1 ha).1
  aim := fun a ha h => print_aim W ha h
  start := fun a ha => by
    obtain ⟨d, hd⟩ := P2119.caller_some W ((trim_callers W).1 ha).1
    rw [frame_eq hd (P874.requestState_zero hd), view_eq hd, print_source hd, target_eq hd]
    exact P1980.frameAt_map _ _ _ _ (by rw [P656.boundary_length]; exact P2119.size_pos W ((trim_callers W).1 ha).1 hd)
  walk := fun a ha => print_walk W S ((trim_callers W).1 ha).1
  rest := fun a ha => print_rest W S ((trim_callers W).1 ha).1
  kids := fun b hb h1 h2 => print_kids W hb0 S hb h1 h2
  apart := fun b hb b' hb' h1 h2 h1' h2' hp h => by
    have H := whole_half W
    have g := ((trim_callers W).1 hb).1
    have g' := ((trim_callers W).1 hb').1
    obtain ⟨l, hl⟩ := H.kid b g h1 h2
    obtain ⟨l', hl'⟩ := H.kid b' g' h1' h2'
    rw [print_born hl, print_born hl'] at h
    exact H.inj b g b' g' h1 h2 h1' h2' hp (by rw [hl, hl', h])

end

theorem print_selects (W : Good c P m x) (S : Swap c P m x R I Z) : Selects (trim c x) (print c N P m x R I Z) := by
  intro b hb h1 h2
  have hbc := ((trim_callers W).1 hb).1
  have hp := P1596.drop_mem hbc h1 h2
  have G := W
  obtain ⟨l, hl⟩ := (whole_half W).kid b hbc h1 h2
  have hlt : l < stopStep c x P m b.dropLast := P1597.entered_lt (P1596.mem_entered.2 ⟨b, hbc, ⟨h1, h2, rfl⟩, hl⟩)
  obtain ⟨f, κ, r, q1, q2, q3⟩ := (name_step h1 h2).1 hl
  refine ⟨f, κ, r, q1, q2, ?_⟩
  rw [print_born hl, big_jumps]
  change (jumps _ f (κ * R.length))[r]? = _
  rw [S.len]
  refine jumps_prefix (N := stopStep c x P m b.dropLast) (fun t ht => ?_) hlt q3
  have he : (mosaicTrace x b.dropLast)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le ((stop_le G) hp))
  exact ⟨_, _, by rw [List.getElem?_map, he]; rfl, by rw [List.getElem?_map, print_get ht]; rfl, S.name b hbc h1 h2 f κ r q1 q2 t ht _ he⟩

end CriticalFK.P2154
