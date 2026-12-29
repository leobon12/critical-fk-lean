import CriticalFK.P469ScaleList
import CriticalFK.P469NestCov

/-! Homogeneity of the actual nested lengths in trunk-length time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13M

theorem node_trunk_finite {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v)
    (hG : GoodNode s σ.length v) (hF : S42.Fills (nestLens s x))
    (hfin : ∀ k w, bead s x (k :: σ) = some w → len 2 s w.duo.1 < ⊤) :
    ∀ t, chainLen 2 t.opp (nodeLists s σ.length v t).out < ⊤ := by
  have hn : σ.length ≠ 0 := by simpa using hσ
  have hp : nestLens s x σ = some
      (v.label, ((len 2 s v.duo.1).toReal, (len 2 s.opp v.duo.1).toReal)) := by
    simp [nestLens, hσ, hb]
  have hf : chainLen 2 s (nodeLists s σ.length v s.opp).out < ⊤ := by
    rw [← nest_row_outer hσ hb hfin]
    exact hF.outer σ _ hp
  have he := goodCut_trunk_eq hG.cut (nodeLists_spec hG hn).1 s
  intro t
  rcases P291.side_or t s with rfl | rfl
  · exact he ▸ hf
  · cases s <;> exact hf

/-- Dilation covariance for each field of a noninitial row. -/
theorem node_trunk_fields_dil {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v)
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : S42.Fills (nestLens s x)) :
    ∀ k, ((nodeLists s σ.length v s.opp).out k).isSome →
      P282.Dil 2 (fieldAt (nodeLists s σ.length v s.opp).out k) := by
  have hn : σ.length ≠ 0 := by simpa using hσ
  have hv := hg s σ v hb
  have hf := node_trunk_finite hσ hb hv hF
    (fun k w hw => ((hg s (k :: σ) w hw).lens s).2)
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
  exact ((hg s (k :: σ) w hw).lens t).2

def shiftDuo (c : ℝ) (x : Duo) : Duo := (shift x.1 c, x.2)

def shiftData (c : ℝ) (p : ℝ × Duo) : ℝ × Duo :=
  (Real.exp c * p.1, shiftDuo c p.2)

theorem piece_data_shift {v w : Node} {s t : Side} {curve : Curve} {c : ℝ}
    (hw : w.duo = shiftDuo c v.duo)
    (hd : Lists 2 (Cut.raw (v.duo.1, curve)) s (cutList s t v.duo curve))
    (hn : Numbered t (cutList s t v.duo curve))
    (hf : ∀ k, ((cutList s t v.duo curve).out k).isSome →
      P282.Dil 2 (fieldAt (cutList s t v.duo curve).out k))
    (hc : Chords (Cut.raw (v.duo.1, curve))) (k : ℕ) :
    (w.piece s t curve k).map nodeData =
      (v.piece s t curve k).map (shiftData c ∘ nodeData) := by
  obtain ⟨he, hp⟩ := cutList_shift hd hn hf hc c
  simp only [Node.piece, Option.map_map, hw, shiftDuo]
  rw [he]
  cases hk : (cutList s t v.duo curve).out k with
  | none => simp [shiftChain, hk]
  | some p =>
    simp only [shiftChain, hk, Option.map_some, nodeData, Function.comp_apply,
      shiftData, shiftDuo]
    rw [(hp k (by simp [hk])).2]

theorem bead_data_shift {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : ∀ s, S42.Fills (nestLens s x)) (ht : trunkLen .left x < ⊤)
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
      have hv := hg s σ v hb
      have hc : Chords (Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2)) := by
        intro i l h curves hi
        obtain ⟨_, _, _, rfl⟩ := P291.raw_some hi
        exact ⟨hv.cut.1, hv.cut.2.1⟩
      simp only [bead, hb, hw, Option.bind_some]
      have haux : w.duo.2 = v.duo.2 := by
        simpa only [shiftDuo] using congrArg Prod.snd he'
      rw [haux]
      by_cases hσ : σ = []
      · subst σ
        have hv0 : v = ⟨0, x, id⟩ := Option.some.inj hb.symm
        subst v
        have h0 := fun t => hg t [] ⟨0, x, id⟩ rfl
        exact piece_data_shift he' ((initialList_spec h0).1 s)
          ((initialList_spec h0).2 s) (initial_fields_dil hg ht s) hc k
      · simp only [ite_eq_right hσ]
        have hn : σ.length ≠ 0 := by simpa using hσ
        exact piece_data_shift he' ((nodeLists_spec hv hn).1 s.opp)
          ((nodeLists_spec hv hn).2 s.opp) (node_trunk_fields_dil hσ hb hg (hF s)) hc k

def scaleNest (a : ℝ) (N : S42.Nest) : S42.Nest :=
  fun σ => (N σ).map fun p => (a * p.1, (a * p.2.1, a * p.2.2))

theorem trunkLen_shift {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : ∀ s, S42.Fills (nestLens s x)) (ht : trunkLen .left x < ⊤)
    (c : ℝ) (s : Side) :
    trunkLen s (shiftDuo c x) = ENNReal.ofReal (Real.exp c) * trunkLen s x := by
  unfold trunkLen
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have he := congrArg (fun v => v.elim 0 fun p => len 2 s.opp p.2.1)
    (bead_data_shift hg hF ht c s [k])
  simp only [Option.elim_map, Function.comp_def, nodeData, shiftData, shiftDuo] at he
  dsimp only [shiftDuo]
  rw [he]
  cases bead s x [k] with
  | none => simp
  | some v => simp only [Option.elim_some, P285.len_shift]; norm_num

theorem nestLens_shift {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hF : ∀ s, S42.Fills (nestLens s x)) (ht : trunkLen .left x < ⊤)
    (c : ℝ) (s : Side) :
    nestLens s (shiftDuo c x) = scaleNest (Real.exp c) (nestLens s x) := by
  funext σ
  by_cases hσ : σ = []
  · subst σ
    simp only [nestLens, scaleNest]
    rw [trunkLen_shift hg hF ht]
    change some (0, ((len 2 s (shift x.1 c)).toReal, _)) = _
    rw [P285.len_shift]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]
    norm_num
    exact Or.inl (Real.exp_pos c).le
  · have he := congrArg (Option.map fun p : ℝ × Duo =>
        (p.1, ((len 2 s p.2.1).toReal, (len 2 s.opp p.2.1).toReal)))
      (bead_data_shift hg hF ht c s σ)
    simp only [Option.map_map, Function.comp_def, nodeData, shiftData, shiftDuo,
      P285.len_shift] at he
    norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le] at he
    simpa only [nestLens, hσ, ite_false, scaleNest, Option.map_map,
      Function.comp_def, shiftDuo] using he

end CriticalFK.P469

#print axioms CriticalFK.P469.nestLens_shift
