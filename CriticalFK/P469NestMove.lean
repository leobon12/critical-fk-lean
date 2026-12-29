import CriticalFK.P469ListMove
import CriticalFK.P469DilMeasure

/-! The nested length data are unchanged by an ambient dilation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

/-- The coordinates of a node used by every subsequent cut. -/
def nodeData (v : Node) : ℝ × Duo := (v.label, v.duo)

theorem piece_data {v w : Node} (h : v.duo = w.duo) (s t : Side) (n k : ℕ) :
    (v.piece s t (nodeLine s n v.duo.2) k).map nodeData =
      (w.piece s t (nodeLine s n w.duo.2) k).map nodeData := by
  simp only [Node.piece, Option.map_map, Function.comp_def, nodeData, h]

theorem piece_data_any {v w : Node} (h : v.duo = w.duo) (s t : Side) (c : Curve) (k : ℕ) :
    (v.piece s t c k).map nodeData = (w.piece s t c k).map nodeData := by
  simp only [Node.piece, Option.map_map, Function.comp_def, nodeData, h]

theorem bind_piece_data {v w : Option Node} (h : v.map nodeData = w.map nodeData)
    (s t u : Side) (n k : ℕ) :
    (v.bind fun v => v.piece s t (nodeLine u n v.duo.2) k).map nodeData =
      (w.bind fun w => w.piece s t (nodeLine u n w.duo.2) k).map nodeData := by
  cases v with
  | none => cases w <;> simp_all
  | some v =>
    cases w with
    | none => simp_all
    | some w =>
      have hd : v.duo = w.duo := congrArg Prod.snd (Option.some.inj h)
      simpa only [Option.bind_some, hd] using piece_data_any hd s t
        (nodeLine u n v.duo.2) k

/-- Agreement of the first generation propagates to all nonroot beads. -/
theorem bead_data_eq {x y : Duo} {s : Side}
    (h : ∀ k, (bead s x [k]).map nodeData = (bead s y [k]).map nodeData) :
    ∀ σ, σ ≠ [] → (bead s x σ).map nodeData = (bead s y σ).map nodeData := by
  intro σ
  induction σ with
  | nil => simp
  | cons k σ ih =>
    intro _
    cases σ with
    | nil => exact h k
    | cons j σ =>
      simp only [bead, List.cons_ne_nil, ite_false]
      exact bind_piece_data (ih (List.cons_ne_nil _ _)) s.opp s.opp s _ k

theorem initialList_dil {x : Duo} {a : ℝ} (ha : 0 < a)
    (hg : ∀ s, GoodNode s 0 ⟨0, x, id⟩)
    (hD : ∀ s k, ((initialList s x).out k).isSome →
      P282.Dil 2 (fieldAt (initialList s x).out k))
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) (s : Side) :
    (initialList s (dilDuo a x)).out = (initialList s x).out ∧
      ∀ k, ((initialList s x).out k).isSome →
        psiIn ((initialList s (dilDuo a x)).piece k) (dilDuo a x).2 =
          psiIn ((initialList s x).piece k) x.2 := by
  have hc : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (hg s).cut
  obtain ⟨he, hp⟩ := cutList_moved ha ((initialList_spec hg).1 s)
    ((initialList_spec hg).2 s) (hD s) (moveCut_chords ha hc.1 hc.2.1)
  refine ⟨?_, ?_⟩
  · simpa only [initialList, hl] using he
  · intro k hk
    simpa only [initialList, hl] using (hp k hk).2

theorem first_bead_data_dil {x : Duo} {a : ℝ} (ha : 0 < a)
    (hg : ∀ s, GoodNode s 0 ⟨0, x, id⟩)
    (hD : ∀ s k, ((initialList s x).out k).isSome →
      P282.Dil 2 (fieldAt (initialList s x).out k))
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹)))
    (s : Side) (k : ℕ) :
    (bead s (dilDuo a x) [k]).map nodeData = (bead s x [k]).map nodeData := by
  obtain ⟨he, hp⟩ := initialList_dil ha hg hD hl s
  rw [bead_single, bead_single, he]
  cases hk : (initialList s x).out k with
  | none => rfl
  | some p =>
    simp only [Option.map_some, nodeData]
    rw [hp k (by simp [hk])]

theorem len_dil_of_cov {h : HField} (hD : P282.Dil 2 h) {a : ℝ} (ha : 0 < a) (s : Side) :
    len 2 s (chg 2 hWin (mulChart a) h) = len 2 s h := by
  unfold len
  have hs : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)
  rw [hD a ha, Measure.map_apply (measurable_const_mul _) hs]
  congr 1
  ext x
  change 0 < s.sign * (a⁻¹ * x) ↔ 0 < s.sign * x
  rw [mul_left_comm, mul_pos_iff_of_pos_left (inv_pos.2 ha)]

theorem trunkLen_of_bead_data {x y : Duo} {s : Side}
    (h : ∀ k, (bead s x [k]).map nodeData = (bead s y [k]).map nodeData) :
    trunkLen s x = trunkLen s y := by
  unfold trunkLen
  apply tsum_congr
  intro k
  have he := congrArg (fun v => v.elim 0 fun p => len 2 s.opp p.2.1) (h k)
  simpa only [Option.elim_map, Function.comp_def, nodeData] using he

theorem nestLens_of_bead_data {x y : Duo} {s : Side}
    (hl : len 2 s x.1 = len 2 s y.1)
    (h : ∀ σ, σ ≠ [] → (bead s x σ).map nodeData = (bead s y σ).map nodeData) :
    nestLens s x = nestLens s y := by
  have ht := trunkLen_of_bead_data (fun k => h [k] (by simp))
  funext σ
  by_cases hσ : σ = []
  · simp [nestLens, hσ, hl, ht]
  · have he := congrArg (Option.map fun p : ℝ × Duo =>
        (p.1, ((len 2 s p.2.1).toReal, (len 2 s.opp p.2.1).toReal))) (h σ hσ)
    simpa only [nestLens, hσ, ite_false, Option.map_map, Function.comp_def, nodeData] using he

theorem nestLens_dil {x : Duo} {a : ℝ} (ha : 0 < a)
    (hg : ∀ s, GoodNode s 0 ⟨0, x, id⟩) (hroot : P282.Dil 2 x.1)
    (hD : ∀ s k, ((initialList s x).out k).isSome →
      P282.Dil 2 (fieldAt (initialList s x).out k))
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) (s : Side) :
    nestLens s (dilDuo a x) = nestLens s x := by
  exact nestLens_of_bead_data (len_dil_of_cov hroot ha s)
    (bead_data_eq (first_bead_data_dil ha hg hD hl s))

end CriticalFK.P469

#print axioms CriticalFK.P469.nestLens_dil
