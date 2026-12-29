import CriticalFK.P469ScaleNest

/-! The local cut data needed for homogeneity, including representatives
obtained by a dilation of the ambient half-plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13M

structure ScaleReady (x : Duo) : Prop where
  lists : IsCut 2 (Cut.raw (x.1, line x.2)) (fun s => initialList s x)
  numbered : ∀ s, Numbered s.opp (initialList s x)
  chords : Chords (Cut.raw (x.1, line x.2))
  fields : ∀ s k, ((initialList s x).out k).isSome →
    P282.Dil 2 (fieldAt (initialList s x).out k)
  good : ∀ s σ, σ ≠ [] → ∀ v, bead s x σ = some v → GoodNode s σ.length v
  fills : ∀ s, S42.Fills (nestLens s x)

theorem goodNode_of_duo_eq {s : Side} {n : ℕ} {v w : Node}
    (h : v.duo = w.duo) (hv : GoodNode s n v) : GoodNode s n w := by
  rcases v with ⟨l, x, f⟩
  rcases w with ⟨m, y, g⟩
  dsimp only at h
  subst y
  refine ⟨hv.cut, hv.old, hv.trunk, ?_, ?_, hv.lens⟩
  · simpa only [Node.piece, Option.isSome_map] using hv.one
  · simpa only [Node.piece, Option.isSome_map] using hv.many

theorem ScaleReady.of_good {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : ∀ s, S42.Fills (nestLens s x)) (ht : trunkLen .left x < ⊤) :
    ScaleReady x := by
  have h0 := fun s => hg s [] ⟨0, x, id⟩ rfl
  have hc : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (h0 .left).cut
  refine ⟨(initialList_spec h0).1, (initialList_spec h0).2, ?_,
    initial_fields_dil hg ht, fun s σ _ v hv => hg s σ v hv, hF⟩
  intro i l h curves hi
  obtain ⟨_, _, _, rfl⟩ := P291.raw_some hi
  exact ⟨hc.1, hc.2.1⟩

theorem ScaleReady.dil_of_good {x : Duo} {a : ℝ} (ha : 0 < a)
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : ∀ s, S42.Fills (nestLens s x)) (ht : trunkLen .left x < ⊤)
    (hroot : P282.Dil 2 x.1)
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) :
    ScaleReady (dilDuo a x) := by
  have h0 := fun s => hg s [] ⟨0, x, id⟩ rfl
  have hc : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (h0 .left).cut
  have hd := initial_fields_dil hg ht
  have hs (s : Side) :
      Lists 2 (Cut.raw ((dilDuo a x).1, line (dilDuo a x).2)) s
        (initialList s (dilDuo a x)) ∧ Numbered s.opp (initialList s (dilDuo a x)) := by
    obtain ⟨τ, hτ⟩ := move_list ha s ((initialList_spec h0).1 s)
    apply cutList_spec
    refine ⟨MoT.S15A51.moveList ((a : ℂ)⁻¹) τ (initialList s x), ?_, (initialList_spec h0).2 s⟩
    rw [hl]
    exact hτ
  refine ⟨fun s => (hs s).1, fun s => (hs s).2, ?_, ?_, ?_, ?_⟩
  · rw [hl]
    exact moveCut_chords ha hc.1 hc.2.1
  · intro s k hk
    have he := (initialList_dil ha h0 hd hl s).1
    rw [he] at hk ⊢
    exact hd s k hk
  · intro s σ hσ v hv
    have he := bead_data_eq (first_bead_data_dil ha h0 hd hl s) σ hσ
    rw [hv, Option.map_some] at he
    obtain ⟨w, hw, hdata⟩ := Option.map_eq_some_iff.1 he.symm
    exact goodNode_of_duo_eq (congrArg Prod.snd hdata) (hg s σ w hw)
  · intro s
    rw [nestLens_dil_of_good ha hg ht hroot hl s]
    exact hF s

theorem ScaleReady.node_fields {x : Duo} (h : ScaleReady x)
    {s : Side} {σ : List ℕ} {v : Node} (hσ : σ ≠ []) (hb : bead s x σ = some v) :
    ∀ k, ((nodeLists s σ.length v s.opp).out k).isSome →
      P282.Dil 2 (fieldAt (nodeLists s σ.length v s.opp).out k) := by
  have hn : σ.length ≠ 0 := by simpa using hσ
  have hv := h.good s σ hσ v hb
  have hf := node_trunk_finite hσ hb hv (h.fills s)
    (fun k w hw => ((h.good s (k :: σ) (List.cons_ne_nil _ _) w hw).lens s).2)
  intro k hk
  apply piece_length_dil hv.cut (nodeLists_spec hv hn).1 hf s.opp hk
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  let w : Node := ⟨p.1, (p.2, psiIn ((nodeLists s σ.length v s.opp).piece k) v.duo.2),
    v.chart ∘ ((nodeLists s σ.length v s.opp).piece k).F⟩
  have hw : bead s x (k :: σ) = some w := by
    simp only [bead, hb, Option.bind_some, hσ, ite_false]
    change ((nodeLists s σ.length v s.opp).out k).map _ = _
    rw [hp]
    rfl
  intro t
  rw [MoT.S13V.fieldAt_eq hp]
  exact ((h.good s (k :: σ) (List.cons_ne_nil _ _) w hw).lens t).2

theorem ScaleReady.bead_shift {x : Duo} (h : ScaleReady x)
    (c : ℝ) (s : Side) (σ : List ℕ) :
    (bead s (shiftDuo c x) σ).map nodeData =
      (bead s x σ).map (shiftData c ∘ nodeData) := by
  induction σ with
  | nil => simp [bead, nodeData, shiftData, shiftDuo]
  | cons k σ ih =>
    cases hb : bead s x σ with
    | none =>
      have hz : bead s (shiftDuo c x) σ = none := by
        simpa only [hb, Option.map_none, Option.map_eq_none_iff] using ih
      simp [bead, hb, hz]
    | some v =>
      obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.1 (by
        simpa only [hb, Option.map_some] using ih)
      have he' : w.duo = shiftDuo c v.duo := congrArg Prod.snd he
      simp only [bead, hb, hw, Option.bind_some]
      have haux : w.duo.2 = v.duo.2 := by
        simpa only [shiftDuo] using congrArg Prod.snd he'
      rw [haux]
      by_cases hσ : σ = []
      · subst σ
        have hv0 : v = ⟨0, x, id⟩ := Option.some.inj hb.symm
        subst v
        exact piece_data_shift he' (h.lists s) (h.numbered s) (h.fields s) h.chords k
      · simp only [ite_eq_right hσ]
        have hn : σ.length ≠ 0 := by simpa using hσ
        have hv := h.good s σ hσ v hb
        have hc : Chords (Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2)) := by
          intro i l h curves hi
          obtain ⟨_, _, _, rfl⟩ := P291.raw_some hi
          exact ⟨hv.cut.1, hv.cut.2.1⟩
        exact piece_data_shift he' ((nodeLists_spec hv hn).1 s.opp)
          ((nodeLists_spec hv hn).2 s.opp) (h.node_fields hσ hb) hc k

theorem ScaleReady.trunk_shift {x : Duo} (h : ScaleReady x) (c : ℝ) (s : Side) :
    trunkLen s (shiftDuo c x) = ENNReal.ofReal (Real.exp c) * trunkLen s x := by
  unfold trunkLen
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have he := congrArg (fun v => v.elim 0 fun p => len 2 s.opp p.2.1)
    (h.bead_shift c s [k])
  simp only [Option.elim_map, Function.comp_def, nodeData, shiftData, shiftDuo] at he
  dsimp only [shiftDuo]
  rw [he]
  cases bead s x [k] with
  | none => simp
  | some v => simp only [Option.elim_some, P285.len_shift]; norm_num

theorem ScaleReady.nests_shift {x : Duo} (h : ScaleReady x) (c : ℝ) (s : Side) :
    nestLens s (shiftDuo c x) = scaleNest (Real.exp c) (nestLens s x) := by
  funext σ
  by_cases hσ : σ = []
  · subst σ
    simp only [nestLens, scaleNest]
    rw [h.trunk_shift]
    change some (0, ((len 2 s (shift x.1 c)).toReal, _)) = _
    rw [P285.len_shift]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]
    norm_num
    exact Or.inl (Real.exp_pos c).le
  · have he := congrArg (Option.map fun p : ℝ × Duo =>
        (p.1, ((len 2 s p.2.1).toReal, (len 2 s.opp p.2.1).toReal)))
      (h.bead_shift c s σ)
    simp only [Option.map_map, Function.comp_def, nodeData, shiftData, shiftDuo,
      P285.len_shift] at he
    norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le] at he
    simpa only [nestLens, hσ, ite_false, scaleNest, Option.map_map,
      Function.comp_def, shiftDuo] using he

end CriticalFK.P469

#print axioms CriticalFK.P469.ScaleReady.dil_of_good
#print axioms CriticalFK.P469.ScaleReady.nests_shift
