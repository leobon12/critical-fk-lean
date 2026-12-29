import CriticalFK.P1377Plan
import CriticalFK.P1376

/-! P1481: `P1377.Gap3`. A valid face or chunk request reads a slice of the ring of one fixed
primary face, for almost every pair of fans and for all marks. The good sample, the passage from
chronological names to primary addresses and the child number are taken from P1376. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1481
open S08 I01 P1153 P1376

/-- The ring of a real face step is not the empty default panel. -/
theorem panel_outer {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {a}
    (h : IsPeelEvent x z a) {s runs} (hs : a.step = .face s runs) :
    (facePanel x z a).outer = runs.length := by
  obtain ⟨-, -, -, -, h⟩ := h
  rcases a with ⟨st, ins, C, E⟩
  dsimp only at hs
  subst hs
  cases ins <;> try contradiction
  obtain ⟨-, -, hF, -⟩ := h
  obtain ⟨hpos, -, -, e, hA, hD, hE, -⟩ := hF
  have hex : ∃ e, FacePanelIdentification x z s runs C E.disk e := ⟨e, hA, hD, hE⟩
  simp only [facePanel, dite_eq_left hex]

/-- The two ends of the slice, as fractions of the ring. -/
def ends (m : MosaicMarks) : MosaicRequest → ℝ × ℝ
  | .chunk _ _ t u => (mosaicTime m t, mosaicTime m u)
  | _ => (0, 1)

/-- Caller and cutoff of a face selector. -/
def FaceLike (r : MosaicRequest) (n : S12.Address) (κ : ℚ) : Prop :=
  r = .face n κ ∨ ∃ t u, r = .chunk n κ t u

theorem jump_isFace {x : PalmSample} {n : S12.Address} {P : ℝ} {κ : ℚ} {k : ℕ} {e}
    (hk : k ∈ mosaicJumpIndices x n P κ true) (he : (mosaicTrace x n)[k]? = some e) :
    ∃ s runs, e.step = .face s runs := by
  have h := (List.mem_filter.mp hk).2
  rw [he] at h
  cases hs : e.step with
  | bridge s j => simp [hs] at h
  | face s runs => exact ⟨s, runs, rfl⟩

/-- What a valid face or chunk piece reads. -/
theorem face_read {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ}
    {r : MosaicRequest} {n : S12.Address} {κ : ℚ} (hr : FaceLike r n κ)
    (h : (readMosaicPiece x P q m i r).Valid P q m) :
    0 < κ ∧ (∃ c, mosaicCaller x n = some c) ∧
    (0 ≤ (ends m r).1 ∧ (ends m r).1 < (ends m r).2 ∧ (ends m r).2 ≤ 1) ∧
    ∃ k z e s runs, (mosaicJumpIndices x n P κ true)[m.2[i]?.getD 0]? = some k ∧
      mosaicState x n k = some z ∧ (mosaicTrace x n)[k]? = some e ∧ e.step = .face s runs ∧
      (facePanel x.2.1 z e).outer = runs.length ∧
      (readMosaicPiece x P q m i r).panel = facePanel x.2.1 z e ∧
      (readMosaicPiece x P q m i r).cell = (facePanel x.2.1 z e).slice
        ⌊((facePanel x.2.1 z e).outer : ℝ) * (ends m r).1⌋₊
        ⌊((facePanel x.2.1 z e).outer : ℝ) * (ends m r).2⌋₊ := by
  have main : ∀ {k e}, mosaicJump x n P κ true (m.2[i]?.getD 0) = some (k, e) →
      (mosaicState x n k).isSome → (∃ c, mosaicCaller x n = some c) ∧ ∃ z s runs,
        (mosaicJumpIndices x n P κ true)[m.2[i]?.getD 0]? = some k ∧
        mosaicState x n k = some z ∧ (mosaicTrace x n)[k]? = some e ∧ e.step = .face s runs ∧
        (facePanel x.2.1 z e).outer = runs.length := by
    intro k e hj h1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨k', h3, h4⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨e', h5, h6⟩ := Option.bind_eq_some_iff.mp h4
    cases Option.some.inj h6
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨z', h7, h8⟩ := P872.step_data hc h5
    cases hz.symm.trans h7
    obtain ⟨s, runs, hs⟩ := jump_isFace (List.mem_of_getElem? h3) h5
    exact ⟨⟨c, hc⟩, z, s, runs, h3, hz, h5, hs, panel_outer h8.1 hs⟩
  rcases hr with rfl | ⟨t, u, rfl⟩
  · unfold readMosaicPiece at h ⊢
    dsimp only [MosaicRequest.address] at h ⊢
    cases hj : mosaicJump x n P κ true (m.2[i]?.getD 0) with
    | none =>
      rw [hj] at h
      exact absurd h.2.1 (by simp)
    | some je =>
      obtain ⟨k, e⟩ := je
      rw [hj] at h
      obtain ⟨-, h1, -, h2, -⟩ := h
      dsimp only at h1 h2 ⊢
      obtain ⟨hc, z, s, runs, a1, a2, a3, a4, a5⟩ := main hj h1
      refine ⟨h2, hc, by simp [ends], k, z, e, s, runs, a1, a2, a3, a4, a5, ?_, ?_⟩
      · simp [MosaicPiece.panel, a2]
      simp [MosaicPiece.cell, MosaicPiece.panel, a2, ends]
  · unfold readMosaicPiece at h ⊢
    dsimp only [MosaicRequest.address] at h ⊢
    cases hj : mosaicJump x n P κ true (m.2[i]?.getD 0) with
    | none =>
      rw [hj] at h
      exact absurd h.2.1 (by simp)
    | some je =>
      obtain ⟨k, e⟩ := je
      rw [hj] at h
      obtain ⟨-, h1, -, h2, -, -, -, -, h3, h4, h5, -⟩ := h
      dsimp only at h1 h2 h3 h4 h5 ⊢
      obtain ⟨hc, z, s, runs, a1, a2, a3, a4, a5⟩ := main hj h1
      refine ⟨h2, hc, ⟨h3, ?_, h4⟩, k, z, e, s, runs, a1, a2, a3, a4, a5, ?_, ?_⟩
      · by_contra hn
        exact absurd h5 (not_lt.mpr (Nat.floor_le_floor
          (mul_le_mul_of_nonneg_left (not_lt.mp hn) (Nat.cast_nonneg _))))
      · simp [MosaicPiece.panel, a2]
      · rw [a5]
        simp [MosaicPiece.cell, MosaicPiece.panel, a2, a4, ends]

theorem faceLike_of_kind {r : MosaicRequest} (h : P1179.observationKind r = 4) :
    ∃ n κ, FaceLike r n κ := by
  cases r <;> simp [P1179.observationKind] at h
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr ⟨_, _, rfl⟩⟩

/-- The panel which one position reads, with the empty default. -/
def readPanel (p : PrimaryData Unit) (h : ℕ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) :
    P1377.FacePanels p :=
  fun j => (readMosaicPiece (p.finite j ()) (p.scale j) (mosaicRequests h) m i r).panel

/-- The outer length against the size of the step. -/
theorem outer_near {P δ g : ℝ} (hP : 0 < P) {s : F14.Side} {runs : List ℕ}
    (h1 : abs ((stepSize (.face s runs) : ℝ) / P - g) ≤ δ)
    (h2 : |(runs.length : ℝ) - runs.sum| < δ * P) : abs ((runs.length : ℝ) / P - g) ≤ 2 * δ := by
  simp only [stepSize, Nat.cast_max] at h1
  have h3 := abs_lt.mp h2
  have h4 : (max (runs.length : ℝ) runs.sum) / P ≤ runs.length / P + δ := by
    rw [div_add' _ _ _ hP.ne', div_le_div_iff_of_pos_right hP]
    exact max_le (by nlinarith [abs_nonneg ((runs.length : ℝ) - runs.sum)]) (by linarith)
  have h5 : (runs.length : ℝ) / P ≤ (max (runs.length : ℝ) runs.sum) / P :=
    div_le_div_of_nonneg_right (le_max_left _ _) hP.le
  have h6 := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith

/-- **Face selectors at a good sample.** No exceptional marks are needed. -/
theorem faces_resolved {p : PrimaryData Unit} (g : Good p ()) : P1377.FacesResolved p := by
  intro h m hv i r hr hk
  obtain ⟨n, κ, hF⟩ := faceLike_of_kind hk
  have hread := hv.mono fun j hj =>
    face_read hF (hj _ (List.mem_of_getElem? (P1179.pieces_get (x := p.finite j ()) (P := p.scale j) (m := m) hr)))
  obtain ⟨hκ, -, hends, -⟩ := hread.exists.choose_spec
  obtain ⟨a, v, ha, hf⟩ := follow g n (hread.mono fun j h => h.2.1)
  obtain ⟨J, ε₀, C⟩ := ctx g ha hκ fun τ _ => (g.free a v ha κ hκ τ).1
  obtain ⟨τ, hτ, ht1, ht2⟩ := jump_time C (f := true) (r := m.2[i]?.getD 0) (by
    refine (hread.and hf).frequently.mono ?_
    rintro j ⟨⟨-, -, -, k, z, e, s, runs, h1, -⟩, h2⟩
    rw [← P1311.jumps_same h2, h1]; rfl)
  obtain ⟨b, hb⟩ := kid g ha hκ C hτ
  rw [ht1, ht2] at hb
  have hτ' := ((C.sep ε₀ le_rfl).mem τ).1 hτ
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  have hsame : ∀ {j : ℕ}, mosaicCaller (p.finite j ()) n = finiteCaller (p.finite j ()) a →
      mosaicTrace (p.finite j ()) n = requestTrace (p.finite j ()) a := fun h => by
    simp only [mosaicTrace, requestTrace, h]
  refine ⟨a, P873.child a b, readPanel p h m i r, (ends m r).1, (ends m r).2,
    ⟨⟨|G (path v) τ|, hκ'.trans hτ'.2, ?_⟩, ?_⟩, hends.1, hends.2.1, hends.2.2, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε' : 0 < min ε₀ (ε / 4) := lt_min C.pos (by positivity)
    filter_upwards [hread, hf, C.ev _ hε', g.ring a (ε / 4) (by positivity),
      g.scale.eventually_gt_atTop 0]
      with j ⟨_, _, _, k, z, e, s, runs, q1, q2, q3, q4, q5, q6, _⟩ h3 ⟨R, M⟩ h5 hP
    rw [P1311.jumps_same h3] at q1
    rw [hsame h3] at q3
    obtain ⟨τ', r1, r2, r3, r4⟩ := of_rank M (C.sep _ (min_le_left _ _)) hP q1
    obtain rfl := rk_inj r1 hτ (r3.trans ht1.symm) (r4.trans ht2.symm)
    have h6 := (M.size r2 q3).trans (min_le_right _ _)
    rw [q4] at h6
    have h7 := outer_near hP h6 (h5 e (List.mem_of_getElem? q3) s runs q4)
    have h8 : (readPanel p h m i r j).outer = runs.length := by unfold readPanel; rw [q6, q5]
    rw [Real.dist_eq, h8]
    linarith
  · filter_upwards [hread, hf, hb]
      with j ⟨_, _, _, k, z, e, s, runs, q1, q2, q3, q4, q5, q6, _⟩ h3 ⟨k', e', c, r1, r2, r3, r4⟩
    rw [P1311.jumps_same h3] at q1
    rw [hsame h3] at q3
    cases q1.symm.trans r1
    cases q3.symm.trans r2
    refine ⟨k, z, e, c, s, runs, r3, ?_, q3, q4, r4, q6⟩
    simpa only [mosaicState, requestState, h3] using q2
  · filter_upwards [hread] with j ⟨_, _, _, k, z, e, s, runs, _, _, _, _, _, q6, q7⟩
    unfold P1179.observationCell P1377.faceSlice
    rw [P1179.pieces_get hr, Option.map_some, Option.getD_some, q7]
    unfold readPanel
    rw [q6]

/-- **Chronological face selectors have fixed primary parents and children.** -/
theorem Gap3_of : CriticalFK.P1377.Gap3 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [typical_ae hΦ] with q hq
  intro P x e H L hS hM hR
  exact faces_resolved (good_of h0 hq hS hM hR)

end CriticalFK.P1481
#print axioms CriticalFK.P1481.Gap3_of
