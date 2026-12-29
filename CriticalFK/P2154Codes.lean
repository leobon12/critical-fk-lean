import CriticalFK.P2154Items
import CriticalFK.P2154Place
import CriticalFK.P2154Hide

/-! P2154. The codes of the callers of y are those of x with the filling F at the place s. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen Site)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

variable {s : Site} {F : Filling}

/-- The map y has the callers of x with the filling F at the place s. -/
abbrev Play (c : FiniteChartCode) (N : ℕ) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) (s : Site) (F : Filling) : Prop :=
  Game c N P m x y (P1302.centralRuns x) (itemAt c P m x s F) (restAt c P m x s F)

namespace Play
variable (G : Play c N P m x y s F)
include G

theorem keep : Keep c P m x (P1302.centralRuns x) (itemAt c P m x s F) := keep_at

theorem stop_eq (a : S12.Address) : stopStep c y P m a = stopStep c x P m a := by
  have key : ∀ z : PalmSample, ((finiteMosaicPieces z P c.key.requests m).filter fun p : MosaicPiece z => p.request.address = a).map (fun p : MosaicPiece z => p.last) =
      ((rq c).zipIdx.filter fun q => q.1.address = a).map fun q => (pc c z P m q.2 q.1).last := by
    intro z
    unfold finiteMosaicPieces
    rw [List.filter_map, List.map_map]
    refine congrArg₂ _ rfl (List.filter_congr fun q _ => ?_)
    simp only [Function.comp_apply, pc_request]
  unfold P1302.stopStep
  rw [Game.entered_eq G, key, key]
  congr 2
  refine List.map_congr_left fun q hq => ?_
  exact (Game.ends G (keep G) (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hq).1)).2

theorem stop_len (ha : a ∈ callers c) : stopStep c x P m a ≤ (mosaicTrace y a).length := by
  rcases Nat.eq_zero_or_pos (stopStep c x P m a) with h | h
  · omega
  · obtain ⟨_, _, -, h2, -⟩ := Game.step G ha (t := stopStep c x P m a - 1) (by omega)
    have := (List.getElem?_eq_some_iff.1 h2).1
    omega

/-- The steps are the same. -/
theorem step_same (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) {e e'} (he : (mosaicTrace x a)[t]? = some e)
    (he' : (mosaicTrace y a)[t]? = some e') : e'.step = e.step := by
  obtain ⟨e₁, e₂, h1, h2, h3, -⟩ := Game.step G ha ht
  cases he.symm.trans h1
  cases he'.symm.trans h2
  rw [h3, item_step he]

/-- A disk cut off which is no caller. -/
theorem fill_free (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) (hn : t ∉ entered c x a) {e e'} (he : (mosaicTrace x a)[t]? = some e)
    (he' : (mosaicTrace y a)[t]? = some e') : e'.child.filling = if s = (a, some t) then F else e.child.filling := by
  obtain ⟨-, d', -, -, -, -, -, h, -⟩ := Game.kept G (Game.reader G (P2119.step_reads G.whole (by omega : 0 < stopStep c x P m a)))
  rw [(h t ht e' he').2 fun h => hn (trim_entered G.whole h)]
  unfold itemAt
  dsimp only
  rw [dite_eq_right, old_eq he]
  · rfl
  · rintro ⟨b, hb, hk, h1, h2⟩
    exact hn (P1596.mem_entered.2 ⟨b, hb, ⟨hk.1, hk.2.1, h1⟩, h2⟩)

/-- **The last disk of each caller.** -/
theorem rest (ha : a ∈ callers c) {d'} (hd' : mosaicCaller y a = some d') {E : List ℕ} {q r : Bool} :
    (P1302.codeOf y.2.1 d' (stopStep c x P m a) E q r).rest = restAt c P m x s F a := by
  by_cases hk : a ∈ callers (trim c x)
  · obtain ⟨-, d₁, -, hd₁, -, -, h1, -, h2, h3⟩ := Game.kept G hk
    cases hd'.symm.trans hd₁
    rw [P1598.code_rest hd', min_eq_left h1]
    split_ifs with h0
    · exact h3 h0
    · have he' : (mosaicTrace y a)[stopStep c x P m a - 1]? = some _ := List.getElem?_eq_getElem (by omega)
      obtain ⟨_, _, _, _, _, h4⟩ := step_data hd' he'
      rw [Nat.sub_add_cancel (by omega)] at h4
      rw [h4, Option.map_some, Option.getD_some]
      exact h2 (by omega) _ he'
  · have hk : Kept c x a := by
      by_contra h'; exact hk ((trim_callers G.whole).2 ⟨ha, h'⟩)
    obtain ⟨l, d, e, q1, q2, q3, q4, q5, q6⟩ := kid_at G.whole ha hk.1 hk.2.1
    obtain ⟨-, d₁, -, hd₁, -, -, h1, h2, -⟩ := Game.kept G (Game.reader G (P2119.child_reads G.whole ha hk.1 hk.2.1))
    obtain ⟨e', he'⟩ : ∃ e', (mosaicTrace y a.dropLast)[l]? = some e' := ⟨_, List.getElem?_eq_getElem (q2.trans_le h1)⟩
    have hy : mosaicCaller y a = some (detachedCaller y.2.1 d₁ e') := by
      obtain ⟨s, hs⟩ := P1596.child_of hk.1 hk.2.1
      have hl := (Game.born G ha hk.1 hk.2.1).trans q1
      rw [hs] at hl ⊢
      exact caller_next hd₁ hl he'
    have h3 := (h2 l q2 _ he').2 fun h => by
      obtain ⟨b, hb, ⟨b1, b2, b3⟩, b4⟩ := P1596.mem_entered.1 h
      obtain ⟨hb, hb'⟩ := (trim_callers G.whole).1 hb
      exact hb' ((whole_half G.whole).inj _ hb _ ha b1 b2 hk.1 hk.2.1 b3 (b4.trans q1.symm) ▸ hk)
    have hex : ∃ b ∈ callers c, Kept c x b ∧ b.dropLast = a.dropLast ∧ childStep x b = some l := ⟨a, ha, hk, rfl, q1⟩
    unfold itemAt at h3
    dsimp only at h3
    rw [dite_eq_left hex, choose_child G.whole ha hk q1 hex] at h3
    cases hd'.symm.trans hy
    rw [P1598.code_rest hy, kept_stop G.whole hk, Nat.zero_min, ite_eq_left rfl, P1984.detached_disk]
    exact h3

/-- **The code of a caller.** -/
theorem code (H : Fit c P m x s F) (ha : a ∈ callers c) : P1596.codeAt c y P m a =
    (P1596.codeAt c x P m a).map fun o => if s.1 = a then P2119.setDisk F s.2 o else o := by
  obtain ⟨d, hd⟩ := caller G.whole ha
  obtain ⟨d', hd'⟩ := Game.caller G ha
  obtain ⟨φ, hφ⟩ := (Game.kin G).perm
  have J := (Game.kin G).img hφ ha hd hd'
  have hsize := Game.size G ha hd hd'
  unfold P1596.codeAt
  rw [hd, hd', stop_eq G, Game.entered_eq G, Option.map_some, Option.map_some, Option.map_some]
  congr 1
  set L := stopStep c x P m a with hL
  have hLx : L ≤ (mosaicTrace x a).length := stop_le G.whole ha
  have hLy : L ≤ (mosaicTrace y a).length := by exact stop_len G ha
  have hsrc : (if decide ((a,0) ∈ c.key.marks) = true ∧ d'.fresh = true then some d'.sourceIndex else none) =
      if decide ((a,0) ∈ c.key.marks) = true ∧ d.fresh = true then some d.sourceIndex else none := by
    rw [J.fresh]
    by_cases hf : d.fresh = true
    · obtain ⟨d₁, d₂, g1, g2, -, g3, -⟩ := Game.kept G (Game.birth_kept G ha ((fresh_birth G.bx hd).1 hf))
      cases hd.symm.trans g1
      cases hd'.symm.trans g2
      rw [g3 (J.fresh.trans hf)]
    · rw [ite_eq_right fun h => hf h.2, ite_eq_right fun h => hf h.2]
  have htgt : (if decide (readsTarget c a) = true then (P1302.targetIndex y.2.1 d').map fun j =>
        (d'.originalRim.length, j, ((d'.targetAt y.2.1 j).map d'.originalRim.idxOf).getD 0) else none) =
      if decide (readsTarget c a) = true then (P1302.targetIndex x.2.1 d).map fun j =>
        (d.originalRim.length, j, ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0) else none := by
    by_cases hr : readsTarget c a
    · simp only [hr, decide_true, ite_true]
      rw [P1598.index_eq hd, P1598.index_eq hd', (Game.kin G).index ha (.inl hr)]
      cases hj : targetPoolIndex x a with
      | none => rfl
      | some j =>
        have h1 := J.target_at (.inl hr) ((Game.kin G).few a ha (.inl hr) j hj)
        have h2 := J.org (.inl hr)
        simp only [Option.map_some, h1, h2, List.length_map]
        congr 3
        cases d.targetAt x.2.1 j with
        | none => rfl
        | some t => simp only [Option.map_some, Option.getD_some]; exact P1984.idxOf_map φ _ _
    · simp only [hr, decide_false, Bool.false_eq_true, ite_false]
  have hsteps : ∀ t : ℕ, (P1302.codeOf y.2.1 d' L (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))).steps[t]? =
      ((P1302.codeOf x.2.1 d L (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))).steps[t]?).map
        fun e => if s = (a, some t) then (e.1, F) else e := by
    intro t
    rw [P1598.code_steps hd, P1598.code_steps hd']
    by_cases ht : t < L
    · rw [ite_eq_left ht, ite_eq_left ht]
      have he : (mosaicTrace x a)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le hLx)
      have he' : (mosaicTrace y a)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le hLy)
      rw [he, he']
      simp only [Option.map_some, P1598.codeItem]
      rw [step_same G ha ht he he']
      by_cases hn : t ∈ entered c x a
      · have h1 : s ≠ (a, some t) := by
          rintro rfl; exact (H.step t rfl).2.1 hn
        rw [ite_eq_left hn, ite_eq_left hn, ite_eq_right h1]
      · rw [ite_eq_right hn, ite_eq_right hn, fill_free G ha ht hn he he']
        split_ifs <;> rfl
    · rw [ite_eq_right ht, ite_eq_right ht]; rfl
  have hrest : (P1302.codeOf y.2.1 d' L (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))).rest = if s = (a, none) then F else
      (P1302.codeOf x.2.1 d L (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))).rest := by
    rw [rest G ha hd']
    unfold restAt P1598.restOf
    rw [hd]; rfl
  obtain ⟨a', t'⟩ := s
  have build : ∀ o o' : P1302.CallerCode, o'.size = o.size → o'.source = o.source → o'.target = o.target → o'.steps = o.steps → o'.rest = o.rest →
      o'.entered = o.entered → o' = o := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6
    dsimp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    rfl
  dsimp only
  split_ifs with hs
  · subst hs
    cases t' with
    | none =>
      refine build _ _ hsize hsrc htgt (List.ext_getElem? fun t => ?_) ?_ rfl
      · rw [hsteps]
        simp [P2119.setDisk]
      · rw [hrest, ite_eq_left rfl]; rfl
    | some t' =>
      refine build _ _ hsize hsrc htgt (List.ext_getElem? fun t => ?_) ?_ rfl
      · rw [hsteps]
        simp only [P2119.setDisk]
        rw [List.getElem?_modify]
        by_cases h : t' = t
        · subst h; simp
        · simp [h]
      · rw [hrest, ite_eq_right (by simp)]; rfl
  · refine build _ _ hsize hsrc htgt (List.ext_getElem? fun t => ?_) ?_ rfl
    · rw [hsteps]
      simp [hs]
    · rw [hrest, ite_eq_right (by simp [hs])]

end Play

end CriticalFK.P2154
