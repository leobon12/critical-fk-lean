import CriticalFK.P468PlanCore
import CriticalFK.P469ScaleReady

/-! P728: a good cut and good nodes stay good when a constant is added to the quantum field. The area is the only clause
which needs regularity of the field (`P47.CriticalGood`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P728
open S41 S44 MoT.S13M MoT.S13V P468 P469

/-! ## Measures of a shifted field -/

theorem fac_ne (b : ℝ) : ENNReal.ofReal (Real.exp b) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos b)).ne'

theorem lenM_shift' (h : HField) (b : ℝ) : lenM 2 (shift h b) = ENNReal.ofReal (Real.exp b) • lenM 2 h := by
  rw [P285.lenM_shift]; norm_num

theorem bank_shift (h : HField) (s : Side) (b : ℝ) :
    bank 2 (shift h b) s = ENNReal.ofReal (Real.exp b) • bank 2 h s := by
  unfold S41.bank
  rw [lenM_shift', Measure.map_smul _ (measurable_const_mul _).aemeasurable, Measure.restrict_smul]

theorem area_shift {h : HField} (H : P47.CriticalGood h) (b : ℝ) {B : Set ℂ} (hB : MeasurableSet B) :
    S41.area 2 (shift h b) B = ENNReal.ofReal (Real.exp (2 * b)) * S41.area 2 h B := by
  have e := P47.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2.2 (u := fun _ => b) continuousOn_const)
  rw [P291.area_two, P291.area_two]
  show S01.criticalChaos (h + regular hWin fun _ => b) B = _
  rw [e, withDensity_apply _ hB, lintegral_const, Measure.restrict_apply_univ]

theorem chainPos_shift (b : ℝ) (r : RawChain HField) (s : Side) {m : ℕ} (hm : (r m).isSome) (x : ℝ) :
    chainPos 2 (shiftChain b r) s m x = ENNReal.ofReal (Real.exp b) * chainPos 2 r s m x := by
  have h := chainStart_shift b r s m
  unfold chainStart at h
  unfold chainPos
  rw [h, shiftChain_field b hm, bank_shift, Measure.smul_apply, smul_eq_mul, mul_add]

/-! ## Lists -/

theorem unshift (d : CutData) (b : ℝ) : shiftList b (shiftList (-b) d) = d := by
  have e : (shiftChain b (shiftChain (-b) d.out)) = d.out := by
    funext k
    cases hk : d.out k with
    | none => simp [shiftChain, hk]
    | some p =>
      have h2 := P230.shift_shift_neg p.2 (-b)
      rw [neg_neg] at h2
      simp only [shiftChain, hk, Option.map_some, h2, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  cases d
  simp only [shiftList] at e ⊢
  rw [e]

theorem cut_unshift {h : HField} {c : Curve} {b : ℝ} {d : Side → CutData}
    (hd : S41.IsCut 2 (Cut.raw (shift h b, c)) d) :
    S41.IsCut 2 (Cut.raw (h, c)) fun s => shiftList (-b) (d s) := fun s => by
  have H := shiftList_of (p := (shift h b, c)) (hd s) (-b)
  rwa [show shift (shift h b) (-b) = h from P230.shift_shift_neg h b] at H

theorem match_shift {h : HField} {c : Curve} (H : P47.CriticalGood h) (hg : GoodCut 2 (h, c)) (b : ℝ)
    {d : Side → CutData} (hd : S41.IsCut 2 (Cut.raw (h, c)) d) :
    CutMatch 2 (Cut.raw (shift h b, c)) fun s => shiftList b (d s) := by
  have M := (hg.2.2.2 d hd).2
  have hl := goodCut_lists hg hd
  have h0 := P291.raw_zero (h, c)
  have ne := fac_ne b
  have nt : ENNReal.ofReal (Real.exp b) ≠ ⊤ := ENNReal.ofReal_ne_top
  have old : ∀ s m l g, (shiftList b (d s)).out m = some (l, g) →
      ∃ l' g', (d s).out m = some (l', g') ∧ g = shift g' b := fun s m l g e => by
    obtain ⟨⟨l', g'⟩, he, hp⟩ := Option.map_eq_some_iff.1 e
    exact ⟨l', g', he, (congrArg Prod.snd hp).symm⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m x hm hx
    rw [show (shiftList b (d .left)).out = shiftChain b (d .left).out from rfl] at hm ⊢
    rw [shiftChain_some] at hm
    rw [chainPos_shift b _ _ hm]
    exact ENNReal.mul_lt_top nt.lt_top (M.seam.1 m x hm hx)
  · intro m x hm hx
    rw [show (shiftList b (d .right)).out = shiftChain b (d .right).out from rfl] at hm ⊢
    rw [shiftChain_some] at hm
    rw [chainPos_shift b _ _ hm]
    exact ENNReal.mul_lt_top nt.lt_top (M.seam.2.1 m x hm hx)
  · intro m m' x y hm hm' hx hy
    rw [show (shiftList b (d .left)).out = shiftChain b (d .left).out from rfl,
      shiftChain_some] at hm
    rw [show (shiftList b (d .right)).out = shiftChain b (d .right).out from rfl,
      shiftChain_some] at hm'
    show _ ↔ chainPos 2 (shiftChain b (d .left).out) _ _ _ = chainPos 2 (shiftChain b (d .right).out) _ _ _
    rw [chainPos_shift b _ _ hm, chainPos_shift b _ _ hm', ENNReal.mul_right_inj ne nt]
    exact M.seam.2.2 m m' x y hm hm' hx hy
  · intro s m l g e l1 h1 c1 hr B hB hm
    obtain ⟨l', g', he, rfl⟩ := old s m l g e
    obtain ⟨hi, -, rfl, -⟩ := P291.raw_some hr
    have k := M.outer s m l' g' he 0 h (fun _ => c)
      (by rw [show (d s).idx m = 0 from hi]; exact h0) B hB hm
    show bank 2 (shift g' b) s B = lenM 2 (shift h b) _
    rw [bank_shift, lenM_shift', Measure.smul_apply, Measure.smul_apply, k]
    rfl
  · intro i l h1 c1 hr
    obtain ⟨-, -, rfl, rfl⟩ := P291.raw_some hr
    obtain ⟨k1, k2⟩ := M.contact 0 0 h (fun _ => c) h0
    refine ⟨?_, P285.Good.shift k2 b⟩
    show lenM 2 (shift h b) c.realTrace = 0
    rw [lenM_shift', Measure.smul_apply, smul_eq_mul, show lenM 2 h c.realTrace = 0 from k1, mul_zero]
  · intro i l h1 c1 hr
    obtain ⟨-, -, -, rfl⟩ := P291.raw_some hr
    exact M.null 0 0 h (fun _ => c) h0
  · intro s m l g e l1 h1 c1 hr B hB hm
    obtain ⟨l', g', he, rfl⟩ := old s m l g e
    obtain ⟨hi, -, rfl, -⟩ := P291.raw_some hr
    have hk : ((d s).out m).isSome := by rw [he]; rfl
    have hf := P291.piece_conf ((hl s).piece m hk)
    have eg : g' = chg 2 hWin (localCoord ((d s).piece m).F) h := by
      rw [← (hl s).fld m hk, fieldAt_eq he]
    show S41.area 2 (shift g' b) B = S41.area 2 (shift h b) _
    rw [eg, ← S08J.chg_shift hf h b, P291.area_two, P291.area_two]
    exact critical_area_values (P291.ag_shift.2 H) hf hm hB
  · intro i l h1 c1 hr
    obtain ⟨-, -, rfl, rfl⟩ := P291.raw_some hr
    obtain ⟨k1, k2, k3⟩ := M.lost 0 0 h (fun _ => c) h0
    have mt : MeasurableSet c.finiteTrace :=
      ((Lib.N9_8.isClosed_trace c).preimage OnePoint.continuous_coe).measurableSet
    refine ⟨?_, ?_, ?_⟩
    · show S41.area 2 (shift h b) c.finiteTrace = 0
      rw [area_shift H b mt, show S41.area 2 h c.finiteTrace = 0 from k1, mul_zero]
    · show 0 < S41.area 2 (shift h b) univ
      rw [area_shift H b MeasurableSet.univ]
      exact ENNReal.mul_pos (fac_ne _) k2.ne'
    · show S41.area 2 (shift h b) univ < ⊤
      rw [area_shift H b MeasurableSet.univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top k3
  · intro s m l g e t
    obtain ⟨l', g', he, rfl⟩ := old s m l g e
    obtain ⟨k1, k2⟩ := M.diffuse s m l' g' he t
    rw [bank_shift]
    refine ⟨fun x => ?_, fun B hB hO hn => ?_⟩
    · rw [Measure.smul_apply, smul_eq_mul, k1 x, mul_zero]
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos ne (k2 B hB hO hn).ne'

/-- **A good cut stays good** when a constant is added to the field. -/
theorem goodCut_shift {h : HField} {c : Curve} (H : P47.CriticalGood h) (hg : GoodCut 2 (h, c)) (b : ℝ) :
    GoodCut 2 (shift h b, c) := by
  obtain ⟨d, hd⟩ := hg.2.2.1
  refine ⟨hg.1, hg.2.1, ⟨fun s => shiftList b (d s), fun s => shiftList_of (p := (h, c)) (hd s) b⟩, fun d' hd' => ?_⟩
  exact ⟨P289.allPieces ⟨hg.1, hg.2.1⟩ hd', by
    have := match_shift H hg b (cut_unshift hd')
    simpa only [unshift] using this⟩

/-! ## Nodes -/

/-- Every field in one list of a good cut obeys the dilation rule. No total length is needed. -/
theorem list_dil {h : HField} {c : Curve} (hg : GoodCut 2 (h, c)) {s : Side} {e : CutData}
    (he : Lists 2 (Cut.raw (h, c)) s e) {k : ℕ} (hk : (e.out k).isSome) : P282.Dil 2 (fieldAt e.out k) := by
  obtain ⟨d, hd⟩ := hg.2.2.1
  have hl := P291.lst ⟨hg.1, hg.2.1⟩ ((hg.2.2.2 d hd).2.null 0 0 h _ (P291.raw_zero (h, c))) he
  rw [hl.fld k hk]
  exact goodCut_any_piece_dil hg (hl.piece k hk)

theorem good_chords {h : HField} {c : Curve} (hg : GoodCut 2 (h, c)) : MoT.S13M.Chords (Cut.raw (h, c)) := by
  intro i l h' c' hi
  obtain ⟨-, -, -, rfl⟩ := P291.raw_some hi
  exact ⟨hg.1, hg.2.1⟩

theorem piece_shift {v w : Node} {s t : Side} {c : Curve} {b : ℝ} (hw : w.duo = shiftDuo b v.duo)
    (hg : GoodCut 2 (v.duo.1, c))
    (hd : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (Cut.raw (v.duo.1, c)) ∧ Numbered t d) (k : ℕ) :
    (w.piece s t c k).map nodeData = (v.piece s t c k).map (shiftData b ∘ nodeData) := by
  obtain ⟨h1, h2⟩ := cutList_spec hd
  exact piece_data_shift hw h1 h2 (fun _ hk => list_dil hg h1 hk) (good_chords hg) k

theorem goodNode_shift {s : Side} {n : ℕ} {v w : Node} {b : ℝ} (hw : w.duo = shiftDuo b v.duo)
    (hv : GoodNode s n v) (H : P47.CriticalGood v.duo.1) : GoodNode s n w := by
  have h1 : w.duo.1 = shift v.duo.1 b := (congrArg Prod.fst hw : w.duo.1 = (shiftDuo b v.duo).1)
  have h2 : w.duo.2 = v.duo.2 := (congrArg Prod.snd hw : w.duo.2 = (shiftDuo b v.duo).2)
  have hs : ∀ t, (∃ d : CutData, d.Of 2 half (walls (sideOf t))
      (Cut.raw (v.duo.1, nodeLine s n v.duo.2)) ∧ Numbered s.opp d) →
      ∀ k, (w.piece t s.opp (nodeLine s n w.duo.2) k).isSome =
        (v.piece t s.opp (nodeLine s n v.duo.2) k).isSome := fun t ht k => by
    have e := congrArg Option.isSome (piece_shift hw hv.cut ht k)
    simpa only [Option.isSome_map, h2] using e
  have hL : ∀ t, (∃ d : CutData, d.Of 2 half (walls (sideOf t))
      (Cut.raw (v.duo.1, nodeLine s n v.duo.2)) ∧ Numbered s.opp d) →
      ∃ d : CutData, d.Of 2 half (walls (sideOf t))
        (Cut.raw (w.duo.1, nodeLine s n w.duo.2)) ∧ Numbered s.opp d := fun t ⟨d, hd, hn⟩ => by
    rw [h1, h2]
    exact ⟨shiftList b d, shiftList_of hd b, numbered_shift hn b⟩
  refine ⟨?_, hL s hv.old, fun hn => hL s.opp (hv.trunk hn), fun hn => ?_, ?_, ?_⟩
  · rw [h1, h2]; exact goodCut_shift H hv.cut b
  · simp only [hs s hv.old]; exact hv.one hn
  · by_cases hn : n = 0
    · have := hv.many
      simp only [ite_eq_left hn] at this ⊢
      simpa only [hs s hv.old] using this
    · have := hv.many
      simp only [ite_eq_right hn] at this ⊢
      simpa only [hs s.opp (hv.trunk hn)] using this
  · rw [h1]; exact P285.Good.shift hv.lens b

theorem bead_shift {x : Duo} (hg : NodesGood x) (b : ℝ) (s : Side) (σ : List ℕ) :
    (bead s (shiftDuo b x) σ).map nodeData = (bead s x σ).map (shiftData b ∘ nodeData) := by
  induction σ with
  | nil => simp [bead, nodeData, shiftData, shiftDuo]
  | cons k σ ih =>
    cases hb : bead s x σ with
    | none =>
      have hz : bead s (shiftDuo b x) σ = none := by
        simpa only [hb, Option.map_none, Option.map_eq_none_iff] using ih
      simp [bead, hb, hz]
    | some v =>
      obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.1 (by simpa only [hb, Option.map_some] using ih)
      have he' : w.duo = shiftDuo b v.duo := congrArg Prod.snd he
      have h2 : w.duo.2 = v.duo.2 := (congrArg Prod.snd he' : w.duo.2 = (shiftDuo b v.duo).2)
      have hv := hg s σ v hb
      simp only [bead, hb, hw, Option.bind_some, h2]
      refine piece_shift he' hv.cut ?_ k
      by_cases hσ : σ = []
      · rw [ite_eq_left hσ]; exact hv.old
      · rw [ite_eq_right hσ]; exact hv.trunk (by simpa using hσ)

theorem bead_critical {x : Duo} (H : P47.CriticalGood x.1) {s : Side} {σ : List ℕ} {v : Node}
    (hv : bead s x σ = some v) : P47.CriticalGood v.duo.1 := by
  have h := bead_charted s x σ hv
  rw [h.field]
  exact critical_good_chg H h.conf

/-- **All nodes stay good** when a constant is added to the quantum field. -/
theorem nodesGood_shift {x : Duo} (H : P47.CriticalGood x.1) (hg : NodesGood x) (b : ℝ) :
    NodesGood (shiftDuo b x) := by
  intro s σ w hw
  have he := bead_shift hg b s σ
  rw [hw, Option.map_some] at he
  obtain ⟨v, hv, hd⟩ := Option.map_eq_some_iff.1 he.symm
  exact goodNode_shift (congrArg Prod.snd hd).symm (hg s σ v hv) (bead_critical H hv)

end CriticalFK.P728
#print axioms CriticalFK.P728.nodesGood_shift
