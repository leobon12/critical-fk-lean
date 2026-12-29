import CriticalFK.P1698Sequence
import CriticalFK.P660Moduli

/-! P1698: the four moduli of `I01.ExplorationMesh` at one sample. (Text of P660Mesh and P660Moduli, adapted to `LTerm`.) -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1698
open S48 I01 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- `P660.Traced` for `LTerm`. -/
def LTraced (Φ : FanSpace T Z) (X : Extra Z) (B : ℝ → ℝ → I01.PalmSample → Prop) (P : ℕ → ℝ) (x : ℕ → I01.PalmSample) (q : ℝ × (Bool → Z))
    (E : Bool → ST3.Sphere ≃ₜ ST3.Sphere) (H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST3.Sphere) : Prop :=
  (∀ side, GoodFan Φ (q.2 side)) ∧ (∀ ε > 0, ∀ᶠ j in atTop, B ε (P j) (x j)) ∧ ∃ v : ℕ → P191.CutCode × (Bool → I01.Seeds),
    (∀ side, Tendsto (fun j => ((codeDisk (v j).1 side).1 : ℝ) / P j) atTop (𝓝 q.1)) ∧
    ∀ η > 0, ∀ᶠ j in atTop, LTerm Φ X q.2 E (x j, v j) η (H j)

/-- The frames of a term of the sequence. -/
theorem term_glued {X : Extra Z} {Φ : FanSpace T Z} {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {η η' δ : ℝ} (g1 : η' ≤ η)
    (hE : ∀ side u v, dist u v < δ → dist (E side u) (E side v) < η) (g2 : η' ≤ δ) {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)}
    {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (hw : ∀ side, 0 < (codeDisk w.1 side).1)
    (h : LTerm Φ X zz E (x, w) η' H) : ∃ F : ∀ side, Frame (codeDisk w.1 side), Glued η x w E F H ∧
      ∀ side, ∃ d : ℕ, 1 / η' ≤ d ∧ ∃ ε, 0 < ε ∧ ε ≤ η' ∧ BoundaryNear ε (F side) (Φ.rooted (zz side) []) ∧
        CallersNear Φ none d ε (codeDisk w.1 side, w.2 side) (F side) (zz side) ∧ X d ε (codeDisk w.1 side, w.2 side) (F side) (zz side) := by
  obtain ⟨b, m, e, F, h2, h3, h4, h5⟩ := h
  refine ⟨F, ⟨b, m, e, h2, h3, fun side => ⟨hw side, (h4 side).1⟩, fun side t p q hp hq => ?_, h5.mono g1⟩, fun side => ?_⟩
  · obtain ⟨-, d, -, ε, -, hε, hS, -⟩ := h4 side
    exact hE side _ _ (((hS.2 t).resolve_right InsideOne.empty p q hp hq).trans_le (hε.trans g2))
  · obtain ⟨-, d, hd, ε, hε0, hε, hS, hC, hX⟩ := h4 side
    exact ⟨d, hd, ε, hε0, hε, hS.1, hC, hX⟩

/-- As fine as wanted. -/
theorem term_fine {C : FineClause} {κ : ℝ} (hκ : Transfer κ) {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {zz : Bool → Z}
    (hz : ∀ side, GoodFan Φ (zz side)) {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {η : ℝ} (hη : 0 < η) (side : Bool) (a : List ℕ) (n : ℕ) :
    ∃ η' > 0, ∀ (x : PalmSample) (w : P191.CutCode × (Bool → Seeds)) (H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere),
      (∀ side, 0 < (codeDisk w.1 side).1) → LTerm Φ (FineAt C Φ s) zz E (x, w) η' H →
      Fine C κ η Φ s zz E x H side a n ∧
      ∃ F : ∀ side, Frame (codeDisk w.1 side), Glued η x w E F H ∧ BoundaryNear η (F false) (Φ.rooted (zz false) []) := by
  choose δ hδ hE using fun side => uniform (f := E side) hη
  have hsp : 0 < Φ.size (zz side) a := (hz side).2.1 a
  have hM : (0 : ℝ) < (a.length : ℝ) + a.sum + n + 1 := by positivity
  have h00 := hδ false
  have h01 := hδ true
  obtain ⟨η', h0, h1⟩ := exists_between (show 0 < min η (min (min (δ false) (δ true)) (min (Φ.size (zz side) a) (1 / ((a.length : ℝ) + a.sum + n + 1)))) from
    lt_min hη (lt_min (lt_min h00 h01) (lt_min hsp (by positivity))))
  obtain ⟨g1, h1⟩ := lt_min_iff.1 h1
  obtain ⟨g2, h1⟩ := lt_min_iff.1 h1
  obtain ⟨g4, g5⟩ := lt_min_iff.1 h1
  have g6 : (a.length : ℝ) + a.sum + n + 1 < 1 / η' := by
    rw [lt_div_iff₀ h0]; rwa [lt_div_iff₀ hM, mul_comm] at g5
  refine ⟨η', h0, fun x w H hw h => ?_⟩
  obtain ⟨F, hG, hF⟩ := term_glued g1.le (δ := min (δ false) (δ true)) (fun side u v h => by
    cases side
    · exact hE false u v (h.trans_le (min_le_left _ _))
    · exact hE true u v (h.trans_le (min_le_right _ _))) g2.le hw h
  refine ⟨?_, F, hG, ?_⟩
  · obtain ⟨d, hd, ε, hε0, hε, -, hC, hX⟩ := hF side
    have hηε : 1 / η' ≤ 1 / ε := one_div_le_one_div_of_le hε0 hε
    have p1 := Nat.cast_nonneg (α := ℝ) a.length
    have p2 := Nat.cast_nonneg (α := ℝ) a.sum
    have p3 := Nat.cast_nonneg (α := ℝ) n
    refine glued_fine hκ hG side (hε.trans g4.le) ?_ (fun i hi => ?_) (by linarith) hC hX
    · have : (a.length : ℝ) < d := by linarith
      exact_mod_cast this
    · have : (i : ℝ) ≤ a.sum := by exact_mod_cast List.le_sum_of_mem hi
      linarith
  · obtain ⟨d, -, ε, -, hε, hB, -⟩ := hF false
    exact fun i s t ht p hp => (hB i s t ht p hp).trans_le (hε.trans g1.le)

section one
variable {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {B : ℝ → ℝ → PalmSample → Prop} {L : PrimaryLimit}

/-- The common part of the three estimates: near a caller everything holds up to `ε`, with the perimeter and the clock of the caller. -/
theorem fine_eventually {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1)
    (hT : LTraced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H) (side : Bool) (a : List ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, (∀ u v, dist u v < 1 / ((n : ℝ) + 1) → dist (E side u) (E side v) < ε / 3) ∧
      ∀ᶠ j in atTop, Fine AllFine κ (ε / (3 * κ)) Φ s q.2 E (x j) (H j) side a n := by
  obtain ⟨δ, hδ, hE⟩ := uniform (f := E side) (show 0 < ε / 3 by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun u v h => hE u v (h.trans hn), ?_⟩
  obtain ⟨hz, -, v, hv, hT⟩ := hT
  obtain ⟨η', h1, h2⟩ := term_fine (C := AllFine) (s := s) (E := E) hκ hz (show 0 < ε / (3 * κ) by positivity) side a n
  have hpos : ∀ side, ∀ᶠ j in atTop, 0 < (codeDisk (v j).1 side).1 := fun side => by
    filter_upwards [(hv side).eventually (lt_mem_nhds hr), hP.eventually_gt_atTop 0] with j h3 h4
    by_contra h
    have : (codeDisk (v j).1 side).1 = 0 := by omega
    rw [this, Nat.cast_zero, zero_div] at h3
    exact lt_irrefl _ h3
  filter_upwards [hT η' h1, hpos false, hpos true] with j h3 h4 h5
  exact (h2 (x j) (v j) (H j) (fun side => by cases side; exacts [h4, h5]) h3).1

theorem sweep_mesh {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1) (hs : ∀ side a n, 0 < s (q.2 side) a n)
    (hT : LTraced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H) :
    SweepMesh (oneData P x H L) () := by
  intro A ε hε
  rw [← P661.sideAddress_sideOf A]
  generalize (P661.sideOf A).1 = side
  generalize (P661.sideOf A).2 = a
  obtain ⟨n, h1, h2⟩ := fine_eventually hκ0 hκ hP hr hT hp side a hε
  have hR : 0 < q.1 * Φ.size (q.2 side) a := mul_pos hr ((hT.1 side).2.1 a)
  have h3 := perAt_tendsto hp side a
  have h2k : ∀ᶠ j in atTop, 2 ≤ perAt (x j) (sideAddress side a) := large_of_ratio hP hR h3 2
  have h4 := P661.clock_ratio hP h2k h3
  set R := q.1 * Φ.size (q.2 side) a with hRd
  have hs0 := hs side a n
  refine ⟨s (q.2 side) a n * R / 2, by positivity, ?_⟩
  have h5 : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 R) → ∀ᶠ j in atTop, R / 2 < f j := fun h => h.eventually (lt_mem_nhds (half_lt_self hR))
  filter_upwards [h2, h5 h3, h5 h4, hP.eventually_gt_atTop 1] with j ⟨k', x', c, c', g, g1, g2, g3, g4, g5⟩ g6 g7 g8 l r hlr hst
  have hP0 : 0 < P j := by linarith
  have hT0 : 0 < F05.peelingTime (P j) := by
    have := Real.log_pos g8; have := Real.pi_pos; unfold F05.peelingTime; positivity
  rw [perAt_eq g1, g2, lt_div_iff₀ hP0] at g6
  rw [perAt_eq g1, g2, lt_div_iff₀ hT0] at g7
  change Small ε (H j '' exploredCell (x j) (sideAddress side a) l r)
  rw [explored_eq g1]
  have h6 : Small (1 / ((n : ℝ) + 1)) (g '' takenCell x' c' l r) := by
    refine g5.2.1 l r (hlr.trans ?_) fun i e hl hi he => ?_
    · change _ * F05.peelingTime (P j) ≤ _
      nlinarith
    · have h7 : (callerSteps (x j).2.1 c)[i]? = some e.step := by rw [g3]; unfold callerSteps; rw [List.getElem?_map, he]; rfl
      unfold callerSteps at h7
      rw [List.getElem?_map, Option.map_eq_some_iff] at h7
      obtain ⟨e', h8, h9⟩ := h7
      have h10 := hst i e' hl hi (by change (requestTrace (x j) (sideAddress side a))[i]? = _; rw [trace_eq g1]; exact h8)
      rw [h9] at h10
      refine h10.trans ?_
      change _ * P j ≤ _
      nlinarith
  have h7 := (g4.1 l r).small (E := E side) h1 h6
  rwa [show κ * (ε / (3 * κ)) = ε / 3 by field_simp, show ε / 3 + 2 * (ε / 3) = ε by ring] at h7

theorem end_mesh {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1) (hs : ∀ side a n, 0 < s (q.2 side) a n)
    (hT : LTraced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H)
    (hτ : ∀ side a, 0 < (Φ.path (q.2 side) a).1.toReal)
    (hL : ∀ side a v, L.tree (sideAddress side a) = .inr v →
      v.2.2.2.2.1 = ENNReal.ofReal (q.1 * Φ.size (q.2 side) a * (Φ.path (q.2 side) a).1.toReal)) :
    EndMesh (oneData P x H L) () := by
  intro A ε hε
  rw [← P661.sideAddress_sideOf A]
  generalize (P661.sideOf A).1 = side
  generalize (P661.sideOf A).2 = a
  intro v hv
  rw [hL side a v hv]
  obtain ⟨n, h1, h2⟩ := fine_eventually hκ0 hκ hP hr hT hp side a hε
  have hR : 0 < q.1 * Φ.size (q.2 side) a := mul_pos hr ((hT.1 side).2.1 a)
  have h3 := perAt_tendsto hp side a
  have h2k : ∀ᶠ j in atTop, 2 ≤ perAt (x j) (sideAddress side a) := large_of_ratio hP hR h3 2
  have h4 := P661.clock_ratio hP h2k h3
  set R := q.1 * Φ.size (q.2 side) a with hRd
  set τ := (Φ.path (q.2 side) a).1.toReal with hτd
  have hs0 := hs side a n
  have hτ0 : 0 < τ := hτ side a
  set σ := min (s (q.2 side) a n) τ with hσ
  have hσ0 : 0 < σ := lt_min hs0 hτ0
  have hσ1 : σ ≤ τ := min_le_right _ _
  have hσ2 : σ ≤ s (q.2 side) a n := min_le_left _ _
  refine ⟨ENNReal.ofReal_ne_top, R * (τ - σ / 2), by nlinarith, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith), ?_⟩
  have h5 : ∀ᶠ j in atTop, (τ - σ) * (F05.peelingTime (perAt (x j) (sideAddress side a)) / F05.peelingTime (P j)) < R * (τ - σ / 2) :=
    (h4.const_mul (τ - σ)).eventually (gt_mem_nhds (by nlinarith))
  filter_upwards [h2, h5, hP.eventually_gt_atTop 1] with j ⟨k', x', c, c', g, g1, g2, g3, g4, g5⟩ g7 g8 l z hl hz
  have hT0 : 0 < F05.peelingTime (P j) := by
    have := Real.log_pos g8; have := Real.pi_pos; unfold F05.peelingTime; positivity
  rw [perAt_eq g1, g2, ← mul_div_assoc, div_lt_iff₀ hT0] at g7
  have hTc : 0 ≤ F05.peelingTime (c'.disk.filling.1 : ℝ) := by
    unfold F05.peelingTime; positivity
  change requestState (x j) (sideAddress side a) l = some z at hz
  rw [state_eq g1] at hz
  obtain ⟨z', h6, h7, -⟩ := g4.2 l z hz
  have h8 : Small (1 / ((n : ℝ) + 1)) (g '' z'.disk.cell) := by
    refine g5.2.2 l z' ?_ h6
    have h9 : R * (τ - σ / 2) * F05.peelingTime (P j) ≤ l := hl
    nlinarith
  have h9 := h7.small (E := E side) h1 h8
  rwa [show κ * (ε / (3 * κ)) = ε / 3 by field_simp, show ε / 3 + 2 * (ε / 3) = ε by ring] at h9

theorem ring_faces {κ : ℝ} (hκ0 : 0 < κ) (hκ : Transfer κ) (hP : Tendsto P atTop atTop) (hr : 0 < q.1) (hs : ∀ side a n, 0 < s (q.2 side) a n)
    (hT : LTraced Φ (FineAt AllFine Φ s) B P x q E H) (hp : PlacedAt Φ P x q (fun side => shutOf (E side)) H) {ε : ℝ} (hε : 0 < ε)
    (A : S12.Address) : ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ (l : ℕ) z e,
      requestState (x j) A l = some z → (requestTrace (x j) A)[l]? = some e →
      ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P j → Small ε (H j '' (facePanel (x j).2.1 z e).slice lo hi) := by
  rw [← P661.sideAddress_sideOf A]
  generalize (P661.sideOf A).1 = side
  generalize (P661.sideOf A).2 = a
  obtain ⟨n, h1, h2⟩ := fine_eventually hκ0 hκ hP hr hT hp side a hε
  have hR : 0 < q.1 * Φ.size (q.2 side) a := mul_pos hr ((hT.1 side).2.1 a)
  have h3 := perAt_tendsto hp side a
  set R := q.1 * Φ.size (q.2 side) a with hRd
  have hs0 := hs side a n
  refine ⟨s (q.2 side) a n * R / 2, by positivity, ?_⟩
  filter_upwards [h2, h3.eventually (lt_mem_nhds (half_lt_self hR)), hP.eventually_gt_atTop 0] with j ⟨k', x', c, c', g, g1, g2, g3, g4, g5⟩ g6 hP0
    l z e hz he lo hi hlh
  rw [perAt_eq g1, g2, lt_div_iff₀ hP0] at g6
  rw [state_eq g1] at hz
  rw [trace_eq g1] at he
  obtain ⟨z', h6, -, h7⟩ := g4.2 l z hz
  obtain ⟨e', h8, h9⟩ := h7 e he
  have h10 := (h9 lo hi).small (E := E side) h1 (g5.1 l z' e' h6 h8 lo hi (hlh.trans (by nlinarith)))
  rwa [show κ * (ε / (3 * κ)) = ε / 3 by field_simp, show ε / 3 + 2 * (ε / 3) = ε by ring] at h10

theorem ring_central {κ κ' : ℝ} (hκ : Transfer κ) (hκ0 : 0 < κ') (hκ' : CentralTransfer κ') (h0 : Φ.start = none) (hP : Tendsto P atTop atTop)
    (hr : 0 < q.1) (hT : LTraced Φ (FineAt AllFine Φ s) B P x q E H) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P j → Small ε (H j '' (centralPanel (x j)).slice lo hi) := by
  obtain ⟨hz, -, v, hv, hT⟩ := hT
  set y := Φ.rooted (q.2 false) [] with hyd
  have hy : RegularDisk y := by rw [hyd, rooted_eq h0]; exact P495.rerootDisk_regular (hz false).1 _
  obtain ⟨δ, hδ, hlab⟩ := label_uniform hy (E false) (show 0 < ε / 5 by positivity)
  obtain ⟨δ', hδ', hE⟩ := uniform (f := E false) (show 0 < ε / 5 by positivity)
  set η := min δ' (ε / (5 * κ')) with hηd
  have hη : 0 < η := lt_min hδ' (by positivity)
  obtain ⟨η', h1, h2⟩ := term_fine (C := AllFine) (s := s) (E := E) hκ hz hη false [] 0
  have hpos : ∀ side, ∀ᶠ j in atTop, 0 < (codeDisk (v j).1 side).1 := fun side => large_of_ratio hP hr (hv side) 1
  have hinv : Tendsto (fun j => (P j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hP
  have h8 : Tendsto (fun j => (δ * q.1 / 2 + 4 * (P j)⁻¹) / (((codeDisk (v j).1 false).1 : ℝ) / P j)) atTop (𝓝 ((δ * q.1 / 2 + 4 * 0) / q.1)) :=
    ((hinv.const_mul 4).const_add _).div (hv false) hr.ne'
  have h9 : (δ * q.1 / 2 + 4 * 0) / q.1 < δ := by rw [div_lt_iff₀ hr]; nlinarith
  refine ⟨δ * q.1 / 2, by positivity, ?_⟩
  filter_upwards [hT η' h1, hpos false, hpos true, h8.eventually (gt_mem_nhds h9), hP.eventually_gt_atTop 0] with j h3 h4 h5 h6 hP0 lo hi hlh
  obtain ⟨-, F, hG, hBd⟩ := h2 (x j) (v j) (H j) (fun side => by cases side; exacts [h4, h5]) h3
  obtain ⟨σ, i₀, hσ, hC⟩ := hκ' η (x j) (v j) E F (H j) hG
  set k := (codeDisk (v j).1 false).1 with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h4
  have hκη : κ' * η ≤ ε / 5 := by
    calc κ' * η ≤ κ' * (ε / (5 * κ')) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ0.le
      _ = ε / 5 := by field_simp
  -- one point: near the label of its base
  have key : ∀ p ∈ (centralPanel (x j)).slice lo hi, ∃ (n : ℕ) (d : ℤ), lo ≤ n ∧ n < hi ∧ |d| ≤ 2 ∧
      dist (H j p) (E false (OnePoint.some (y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k)))) < 2 * (ε / 5) := by
    intro p hp
    obtain ⟨n, d, w, a1, a2, a3, i, b, t, r, a4, a5, a6, a7⟩ := hC lo hi p hp
    refine ⟨n, d, a1, a2, a3, ?_⟩
    have a8 := hE _ _ ((hBd i b t a5 r a6).trans_le (min_le_left _ _))
    have a9 : y.label ((i : ℝ) / k) = y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k) := by
      refine Eq.trans (congrArg y.label ?_) (label_shift y _ w)
      have : (i : ℝ) = ((σ * n + i₀ + d : ℤ) : ℝ) + w * k := by exact_mod_cast a4
      rw [this, add_div, mul_div_assoc, div_self hk0.ne', mul_one]
    rw [← hyd, a9] at a8
    linarith [dist_triangle (H j p) (E false (F false |>.place (spot (F false).cap t r))) (E false (OnePoint.some (y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k))))]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩
  obtain ⟨n, d, a1, a2, a3, a4⟩ := key p hp
  obtain ⟨n', d', b1, b2, b3, b4⟩ := key p' hp'
  have a5 : |((σ * n + i₀ + d : ℤ) : ℝ) / k - ((σ * n' + i₀ + d' : ℤ) : ℝ) / k| < δ := by
    rw [← sub_div, abs_div, abs_of_pos hk0]
    refine lt_of_le_of_lt ?_ h6
    rw [← div_div_eq_mul_div, div_div_eq_mul_div]
    have c1 : |((σ * n + i₀ + d : ℤ) : ℝ) - ((σ * n' + i₀ + d' : ℤ) : ℝ)| ≤ δ * q.1 / 2 * P j + 4 := by
      have e1 : ((σ * n + i₀ + d : ℤ) : ℝ) - ((σ * n' + i₀ + d' : ℤ) : ℝ) = σ * ((n : ℝ) - n') + (d - d') := by push_cast; ring
      have e2 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
      have e3 : |((n : ℝ) - n')| ≤ (hi : ℝ) - lo := by
        have := (Nat.cast_le (α := ℝ)).2 a1; have := (Nat.cast_le (α := ℝ)).2 b1
        have := (Nat.cast_lt (α := ℝ)).2 a2; have := (Nat.cast_lt (α := ℝ)).2 b2
        rw [abs_le]; constructor <;> linarith
      have e4 : |(d : ℝ)| ≤ 2 := by exact_mod_cast a3
      have e5 : |(d' : ℝ)| ≤ 2 := by exact_mod_cast b3
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (by linarith)))
      rw [abs_mul, e2, one_mul]; exact e3.trans hlh
    calc _ ≤ (δ * q.1 / 2 * P j + 4) / k := by gcongr
      _ = _ := by field_simp
  have a6 := hlab _ _ a5
  have := dist_triangle4 (H j p) (E false (OnePoint.some (y.label (((σ * n + i₀ + d : ℤ) : ℝ) / k))))
    (E false (OnePoint.some (y.label (((σ * n' + i₀ + d' : ℤ) : ℝ) / k)))) (H j p')
  rw [dist_comm] at b4
  linarith

end one
end CriticalFK.P1698
