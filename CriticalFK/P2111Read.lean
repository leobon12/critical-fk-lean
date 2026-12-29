import CriticalFK.P2111Jump
import CriticalFK.P2066
import CriticalFK.P1118Keys

/-! P2111, part 5 (one good sample): what the limit tree says about late maps. Limit cells of named callers (`caller_core`) and of jumps (`jump_core`); the side of a jump is the side of the birth (`side_ev`); a caller is fresh iff its source is not 0 (`fresh_ev`);
the disk of a jump is the disk of a named caller iff the addresses in the tree agree (`born_ev`): equal keys have equal lengths, and different nodes have different perimeters. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2111
open I01 S03 S08 S48 P1587 P1761 P1153 P1374
open P594 (perimOf)
open P2036 (nd jmp)
open P1995 (callerAt jumpAt jumpOf)

theorem jump_of {r : MosaicRequest} (h : r.isJump = true) : ∃ f ε, jumpOf r = some (f,ε) := by cases r <;> first | exact ⟨_,_,rfl⟩ | cases h

/-- The step of a jump request. -/
theorem event_at {X : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f, ε)) :
    ((finiteMosaicPieces X P h m)[i]?).bind (·.events.head?) = (mosaicJump X r.address P ε f (m.2[i]?.getD 0)).map (·.2) := by
  rw [P1159.piece_at hr]
  cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;>
    simp only [readMosaicPiece, MosaicRequest.address, Option.bind_some] <;> split <;> simp_all

section sample
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem core_marks (a : S12.Address) : P598.core .marks (surfaceInput x ω) a = gaugeMap .marks (x.sphere ω).1 '' rawCore (surfaceInput x ω) a := rfl

/-- Limit of the disk of a named caller. -/
theorem caller_core (O : Ok x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) : callerAt x ω n = P598.core .marks (surfaceInput x ω) a := by
  unfold callerAt
  rw [P591.gaugePlacement_image, core_marks, ← P1473.limit_core O.sound]
  congr 1
  refine upper_congr ?_
  filter_upwards [hf] with j h
  rw [h]
  unfold finitePrimaryCell
  cases finiteCaller (x.primary.finite j ω) a <;> simp

/-- Limit of the disk behind a jump request. -/
theorem jump_core {h i : ℕ} {u : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f, ε)) :
    jumpAt x h (ω,u) i = gaugeMap .marks (x.sphere ω).1 '' cutOff x ω (pick x ω r.address f ε (u.2[i]?.getD 0)) := by
  unfold jumpAt
  rw [P591.gaugePlacement_image]
  congr 1
  unfold cutOff pick
  congr 1
  funext j
  rw [event_at hr hj, Option.map_map]
  rfl

/-- The side of the step at a jump of the side s of the limit. -/
theorem side_step (O : Ok x ω) {a : S12.Address} {I : ℕ → ℕ} {τ : ℝ≥0} (hI : At x.primary ω a (nd (surfaceInput x ω) a) I τ) {s : Fin 2} (hs : jmp (path (nd (surfaceInput x ω) a)) s τ ≠ 0) :
    ∀ᶠ j in atTop, ∀ e, (requestTrace (x.primary.finite j ω) a)[I j]? = some e → e.step.side = if s = 0 then F14.Side.left else F14.Side.right := by
  have g := O.fit.sam.fine.base
  have hv := tree_at O a
  set v := nd (surfaceInput x ω) a
  obtain ⟨ε₀, h1, h2⟩ := hI
  have hd := abs_pos.2 hs
  set d := |jmp (path v) s τ| with hdd
  filter_upwards [h2 _ (min_le_left ε₀ (d / 4)), P1336.linked g hv (lt_min h1 (show 0 < d / 4 by positivity)), g.scale.eventually_gt_atTop 1] with j k1 ⟨c, l, hc, k2, k3⟩ hP e he
  obtain ⟨k5, k6⟩ := P1311.link_sides hP k2 (k1 _ k3) s
  have ht : requestTrace (x.primary.finite j ω) a = callerTrace (x.primary.finite j ω).2.1 c := by simp [requestTrace, hc]
  rw [ht] at he
  have hst := sides_step _ c he
  have hne : P1311.sd (P661.callerSides (x.primary.finite j ω).2.1 c (I j + 1)) s ≠ P1311.sd (P661.callerSides (x.primary.finite j ω).2.1 c (I j)) s := fun h => by
    rw [h] at k5
    have k7 := min_le_right ε₀ (d / 4)
    have k8 : d ≤ d / 4 + d / 4 := by
      have := abs_sub_le (P1311.cd (path v) s τ) ((P1311.sd (P661.callerSides (x.primary.finite j ω).2.1 c (I j)) s : ℝ) / x.primary.scale j) (Function.leftLim (P1311.cd (path v) s) τ)
      rw [abs_sub_comm] at k5
      exact this.trans (add_le_add (k5.trans k7) (k6.trans k7))
    linarith
  obtain ⟨o1, o2⟩ := P1336.other_side hst
  have hse : e.step.side = P1336.sideOf e.step := by cases e.step <;> rfl
  rw [hse]
  fin_cases s
  · cases hs : P1336.sideOf e.step with
    | left => rfl
    | right => exact (hne (by simpa [P1311.sd] using o1 hs)).elim
  · cases hs : P1336.sideOf e.step with
    | right => rfl
    | left => exact (hne (by simpa [P1311.sd] using o2 hs)).elim

/-- **The side of a jump is the side of the birth.** -/
theorem side_ev (O : Ok x ω) {J} {a : S12.Address} {k : ℕ} (hK : Kid x ω J a k) {s : Fin 2} {τ : ℝ≥0} (hb : P598.BornAt (surfaceInput x ω) a k s τ) :
    ∀ᶠ j in atTop, (J j).map (·.2.step.side) = some (if s = 0 then F14.Side.left else F14.Side.right) := by
  have F := P2066.facts_of O.fit
  obtain ⟨I, τ', h0, hp, hI, hk⟩ := hK
  obtain ⟨h1, h2⟩ := F.jump_of hb
  obtain rfl : τ' = τ := F.tree.ties a τ' τ h0 (hp.symm.trans h2)
  have hs : jmp (path (nd (surfaceInput x ω) a)) s τ' ≠ 0 := by
    obtain ⟨p, c, q1, q2, q3, q4, q5, q6⟩ := hb
    cases Option.some.inj ((F.node_at a).symm.trans q1)
    have : (𝓝[<] τ').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, q4⟩
    have h7 := tendsto_nhds_unique q6 (P1311.cd_left (path (nd (surfaceInput x ω) a)) s τ')
    unfold jmp
    rw [← h7]
    have : P1311.cd (path (nd (surfaceInput x ω) a)) s τ' = P598.sideOf (nd (surfaceInput x ω) a) s τ' := rfl
    rw [this]
    split_ifs <;> intro h <;> linarith
  filter_upwards [hk, side_step O hI hs] with j ⟨e, c, q1, q2, _⟩ q3
  rw [q1, Option.map_some, q3 e q2]

/-- **A caller is fresh iff its source is not 0.** -/
theorem fresh_ev (O : Ok x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) :
    ∀ᶠ j in atTop, P866.freshAt (x.primary.finite j ω) n = some (decide (P598.sourceOf (nd (surfaceInput x ω) a) ≠ 0)) := by
  have T := O.fit.sam.typ
  have h := P964.fresh_fin T.conv (T.keyed a)
  rw [(P1697.keyed_label T a 0).2, tree_at O a] at h
  filter_upwards [h, hf] with j h1 h2
  unfold P866.freshAt
  rw [h2, h1]
  rfl

theorem key_length {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} (hD : 0 < D.filling.1) (hE : 0 < E.filling.1) (h : D.key = E.key) : D.filling.1 = E.filling.1 := by
  simp only [EmbeddedDisk.key, Nat.ne_of_gt hD, Nat.ne_of_gt hE, ite_false, List.cons.injEq, true_and] at h
  have := congrArg List.length h.2
  rwa [List.length_mergeSort, List.length_mergeSort, P656.boundary_length, P656.boundary_length] at this

/-- Different nodes, not both roots, have different keys from some size on. -/
theorem key_ne (O : Ok x ω) {a b : S12.Address} (hab : a ≠ b) (h0 : a ≠ []) (h1 : a ≠ [0]) :
    ∀ᶠ j in atTop, ∀ c d, finiteCaller (x.primary.finite j ω) a = some c → finiteCaller (x.primary.finite j ω) b = some d → d.disk.key ≠ c.disk.key := by
  have H := O.fit.sam.fine
  have lim : ∀ a, Tendsto (fun j => (P594.diskPerimeter a (x.primary.finite j ω) : ℝ) / x.primary.scale j) atTop (𝓝 (perimOf ((x.primary.limit ω).tree a))) := fun a => by
    have := P874.length_limit H.base.scale (tree_at O a) (H.base.node _) (F := fun j => (P594.diskPerimeter a (x.primary.finite j ω) : ℝ) / x.primary.scale j)
      (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
    rwa [P594.perimeter_eq] at this
  have hne : perimOf ((x.primary.limit ω).tree a) ≠ perimOf ((x.primary.limit ω).tree b) := fun h => by
    rcases O.fit.apart a b hab h with h | h
    · exact h0 h.1
    · exact h1 h.1
  filter_upwards [((lim a).sub (lim b)).eventually_ne (sub_ne_zero.2 hne), H.full a, H.full b] with j h2 ⟨c, hc, hp⟩ ⟨d, hd, hq⟩ c' d' hc' hd' hk
  cases hc.symm.trans hc'
  cases hd.symm.trans hd'
  refine h2 ?_
  simp only [P594.diskPerimeter, hc, hd, Option.map_some, Option.getD_some]
  rw [key_length hq hp hk, sub_self]

theorem child_ne (a : S12.Address) (k : ℕ) : P873.child a k ≠ [] ∧ P873.child a k ≠ [0] := by
  unfold P873.child
  split_ifs with h
  · subst h; simp
  · cases a <;> simp_all

/-- **Mothers**: the disk of the jump is the disk of a named caller iff the addresses agree. -/
theorem born_ev (O : Ok x ω) {J} {a : S12.Address} {k : ℕ} (hK : Kid x ω J a k) {n b : S12.Address} (hf : P873.Follows x.primary ω n b) :
    ∀ᶠ j in atTop, ((∃ e d, (J j).map (·.2) = some e ∧ mosaicCaller (x.primary.finite j ω) n = some d ∧ d.disk.key = e.child.key) ↔ b = P873.child a k) := by
  obtain ⟨I, τ, -, -, -, hk⟩ := hK
  by_cases hb : b = P873.child a k
  · filter_upwards [hk, hf] with j ⟨e, c, h1, h2, h3, h4⟩ h5
    refine iff_of_true ⟨e, _, by rw [h1]; rfl, by rw [h5, hb]; exact h4, by rw [P505.detachedCaller_disk]⟩ hb
  · filter_upwards [hk, hf, key_ne O (Ne.symm hb) (child_ne a k).1 (child_ne a k).2] with j ⟨e, c, h1, h2, h3, h4⟩ h5 h6
    refine iff_of_false ?_ hb
    rintro ⟨e', d, h7, h8, h9⟩
    rw [h1] at h7
    cases h7
    refine h6 _ d h4 (h5 ▸ h8) ?_
    rw [P505.detachedCaller_disk]; exact h9

end sample
end CriticalFK.P2111
