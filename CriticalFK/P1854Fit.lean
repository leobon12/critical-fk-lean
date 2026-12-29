import CriticalFK.P1854Cells

/-! P1854: **the exploration data fit scene and tapes** (`fits_of`): the charts come from a second pair of tapes and the turned scene, source and targets
are the points with the numbers `outB`, so they are the points of the pair of fans. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open K13 (depth)
open S04 (boundaryLabel boundaryCircle)
variable {S : Scene} {τ τ' : Tapes} {A : Adr} {n : ℕ} {t : ℝ}

/-- Another map with the same values on the closed disk. -/
theorem rims_congr {ν ν' : Measure ℂ} {E₁ E E' : ℂ → Sph} (R : P1853.Rims ν ν' E₁ E') (h : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, E₁ z = E z) : P1853.Rims ν ν' E E' := by
  have hc : ∀ z ∈ boundaryCircle, E₁ z = E z := fun z hz => h z (P1863.circle_closed hz)
  refine ⟨R.good, R.good', (image_congr hc).symm.trans R.circle, R.inj.congr hc, fun x hx y hy x' hx' y' hy' ex ey => ?_⟩
  exact R.arcs x hx y hy x' hx' y' hy' ((hc x hx).trans ex) ((hc y hy).trans ey)

/-- The base of the data, for the chart of one caller. -/
def pairBase (S : Scene) (τ : Tapes) : S11.ComparisonBase := (K13.alone (K13.withBase (baseOf S τ))).1

/-- **The birth at A and the chart of its caller**, taken from any scene with the same field: same lengths, same areas. -/
theorem pick_same {S₁ : Scene} (e₁ : S₁.1 = S.1) (hN : NodesAt S τ) (hb : BornAt S τ A) (h : Cell S τ A n) (h' : ∃ B, BornAt S₁ τ' B ∧ Cell S₁ τ' B n)
    (hg : P1863.GoodDisk (pick S₁ τ' n).disk) :
    P1853.Rims (diskAt S τ A).2.2 (pick S₁ τ' n).disk.2.2 (emb S τ A) (pick S₁ τ' n).embed ∧
    ∀ B B' : Set ℂ, B ⊆ Metric.ball 0 1 → B' ⊆ Metric.ball 0 1 → emb S τ A '' B = (pick S₁ τ' n).embed '' B' →
      ((diskAt S τ A).2.1 : Measure ℂ) B = ((pick S₁ τ' n).disk.2.1 : Measure ℂ) B' := by
  have v' : S11.ValidQuantumChart depth (pairBase S₁ τ') 0 n := pick_valid h' (fun _ _ => 0) pole
  have hD : (S11.slotCaller depth (oneBase S (chartAt S τ A)) 0 n).node.domain = (S11.slotCaller depth (pairBase S₁ τ') 0 n).node.domain := by
    show (K13.caller S.bare n).node.domain = (K13.caller S₁.bare n).node.domain
    unfold Scene.bare Scene.slice Scene.field Scene.real Scene.wall Scene.face
    rw [e₁]
  have hL : (oneBase S (chartAt S τ A)).liouville 0 = (pairBase S₁ τ').liouville 0 := by
    show S.real = S₁.real
    unfold Scene.real Scene.face; rw [e₁]
  obtain ⟨h1, h2⟩ := chart_same (cell_valid h) v' hD hL (born_good hN hb).1 hg
  have he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (chartAt S τ A).embed z = emb S τ A z := fun z hz => cell_embed h hz
  refine ⟨rims_congr h1 he, fun B B' hB hB' e => h2 B B' hB hB' ?_⟩
  exact (image_congr fun z hz => he z (Metric.ball_subset_closedBall (hB hz))).trans e

theorem len_ne (h : P1863.GoodDisk (diskAt S τ A)) : 0 < lenAt S τ A ^ 2 := by
  refine lt_of_le_of_ne (sq_nonneg _) fun e => ?_
  have h1 := h.pos
  unfold diskAt at h1
  rw [← e] at h1
  have h2 : ((S08.scaleDisk 0 (giftAt S τ A).disk.1).2.2 : Measure ℂ) = 0 := by
    show ((S04.finiteVersion (ENNReal.ofReal (Real.sqrt 0) • ((giftAt S τ A).disk.1.2.2 : Measure ℂ)) : FiniteMeasure ℂ) : Measure ℂ) = 0
    rw [Real.sqrt_zero, ENNReal.ofReal_zero, zero_smul, P91.finiteVersion_coe]
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- **The point with the turned number** in the chart is the point with the label u from the closing point. -/
theorem point_same (hd : P1863.GoodDisk (diskAt S τ A)) (hr : (giftAt S τ A).disk.2 ∈ boundaryCircle) {Q : S11.QuantumChart}
    (hi : InjOn Q.embed (closure IGBlueprint.D))
    (R : P1853.Rims (diskAt S τ A).2.2 Q.disk.2.2 (emb S τ A) Q.embed) (u : ℝ) :
    Q.embed (boundaryLabel Q.disk.2.2 1 (Int.fract (S04.lengthTurn Q.disk.2.2 1 (Q.inverse (emb S τ A (giftAt S τ A).disk.2)) + u))) =
      emb S τ A (boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 u) := by
  obtain ⟨y, hy, e⟩ := R.partner hr
  obtain ⟨l, hl, H⟩ := R.good'
  have h1 : Q.inverse (emb S τ A (giftAt S τ A).disk.2) = y := by
    rw [e]; exact hi.leftInvOn_invFunOn (K13.circle_mem_closure hy)
  rw [h1, P91.label_fract, ← P468.label_add hl H P1853.one_mem, P468.label_coord hl H P1853.one_mem hy, ← R.label hr hy e u]
  unfold diskAt
  rw [P495.scaleDisk_length_label (len_ne hd)]

/-- **The data fit.** -/
theorem fits_of {x : Numbers} (hS : Shape S) (hN : NodesAt S τ) (hC' : CallersAt (S.turn t) τ')
    (hx : ∀ A n, number S τ A = some n → x n = twist (touchLabel S τ (S.turn t) τ' A) ((τ A.1).1 A.2))
    (hg : ∀ n, K13.Met S.bare n → P1863.GoodDisk (pick (S.turn t) τ' n).disk)
    (hr : ∀ n, K13.Met S.bare n → (pick (S.turn t) τ' n).Pulls 0 (K13.caller S.bare n).node.field (S11.unitScalar depth (pairBase (S.turn t) τ') 0 n))
    (hn : let D := dataOf (S.turn t) τ' x pole
      ∀ n k, K13.Met D.1 n → P231.GoodNode ((K13.caller D.1 n).node.mean * S10.heightGap)
        (((K13.quantum D.1 n).disk,K13.source D.1 n),K13.target D.1 n k) (S11.unitScalar depth (K13.alone D.1).1 0 n)) :
    DataFits S τ (dataOf (S.turn t) τ' x (rootPoint S false)) := by
  have onto : ∀ n, K13.Met S.bare n → ∃ B, BornAt (S.turn t) τ' B ∧ Cell (S.turn t) τ' B n := hC'.onto
  have val : ∀ n, K13.Met S.bare n → InjOn (pick (S.turn t) τ' n).embed (closure IGBlueprint.D) := fun n hn =>
    (pick_valid (onto n hn) (fun _ _ => 0) pole).2.1
  have ends : ∀ A n, BornAt S τ A → Named S τ A n → ∀ i u, x n i = Int.fract (touchLabel S τ (S.turn t) τ' A + u) →
      boundaryLabel (pick (S.turn t) τ' n).disk.2.2 1 (x n i) ∈ boundaryCircle ∧
      (pick (S.turn t) τ' n).embed (boundaryLabel (pick (S.turn t) τ' n).disk.2.2 1 (x n i)) =
        emb S τ A (boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 u) := by
    intro A n hb h i u e
    have m := h.toCell.bare
    obtain ⟨b1, b2⟩ := born_good hN hb
    have R := (pick_same (S := S) (S₁ := S.turn t) rfl hN hb h.toCell (onto n m) (hg n m)).1
    refine ⟨P91.label_mem _ P1853.one_mem _, ?_⟩
    have ht : touchLabel S τ (S.turn t) τ' A = S04.lengthTurn (pick (S.turn t) τ' n).disk.2.2 1
        ((pick (S.turn t) τ' n).inverse (emb S τ A (giftAt S τ A).disk.2)) := by
      unfold touchLabel; rw [number_named hb h]
    rw [e, ht]
    exact point_same b1 b2 (val n m) R u
  have rim : ∀ A n, BornAt S τ A → Named S τ A n → P1853.GoodRim (pick (S.turn t) τ' n).disk.2.2 := fun A n _ h => good_rim (hg n h.toCell.bare)
  refine ⟨rfl, rfl, rfl, fun n m => pick_valid (onto n m) _ _, fun n m => hr n m, fun n k m => hn n k m, ?_, ?_, ?_, ?_, ?_⟩
  · intro A n hb h
    exact (pick_same (S := S) (S₁ := S.turn t) rfl hN hb h.toCell (onto n h.toCell.bare) (hg n h.toCell.bare)).1
  · intro A n hb h
    exact (pick_same (S := S) (S₁ := S.turn t) rfl hN hb h.toCell (onto n h.toCell.bare) (hg n h.toCell.bare)).2
  · intro A n hb h
    have e : K13.source (dataOf (S.turn t) τ' x (rootPoint S false)).1 n = boundaryLabel (pick (S.turn t) τ' n).disk.2.2 1 (x n 0) :=
      congrArg Prod.fst (ite_eq_left (rim A n hb h) : endsOf (pick (S.turn t) τ' n).disk.2.2 (x n) = _)
    rw [e]
    refine ends A n hb h 0 _ ?_
    rw [hx A n (number_named hb h)]; rfl
  · intro A n j hb h
    have e : K13.target (dataOf (S.turn t) τ' x (rootPoint S false)).1 n j = boundaryLabel (pick (S.turn t) τ' n).disk.2.2 1 (x n (j+1)) :=
      congrFun (congrArg Prod.snd (ite_eq_left (rim A n hb h) : endsOf (pick (S.turn t) τ' n).disk.2.2 (x n) = _)) j
    rw [e]
    refine ends A n hb h (j+1) _ ?_
    rw [hx A n (number_named hb h), ← add_assoc]; rfl
  · intro b
    cases b with
    | false => rfl
    | true =>
      have h0 := hS.weld 0
      rw [neg_zero, P114.label_zero, P114.label_zero] at h0
      exact h0

end CriticalFK.P1854
