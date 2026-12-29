import CriticalFK.P705Sides
import CriticalFK.P357Sign
import CriticalFK.P209Limit
import CriticalFK.P201Loops
import CriticalFK.P705Paint

/-! P705: around every bounded set there are whole walls of both parities ("colours and even heights both alternate",
p.142). So for almost every sample both values of "the wall is blue at 0" are attained by loops which split 0 from ∞, and
every sample keeps its colours for one admissible central loop and changes them for another one. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01 ST3 S10

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

theorem heightGap_pos : 0 < heightGap := by unfold heightGap; positivity

/-- The mean on a side is 0 modulo 4 in units of the height gap. -/
def Zero4 (c : ℝ) : Prop := ∃ k : ℤ, c = 4 * k * heightGap

theorem zero4_int (a : ℤ) : Zero4 (a * heightGap) ↔ a % 4 = 0 := by
  have h0 := heightGap_pos
  constructor
  · rintro ⟨k, hk⟩
    have : (a:ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; exact mul_right_cancel₀ h0.ne' hk
    have := Int.cast_injective this
    omega
  · intro h
    refine ⟨a / 4, ?_⟩
    have : a = 4 * (a / 4) := by omega
    have h1 := congrArg (fun z : ℤ => (z:ℝ) * heightGap) this
    simpa using h1

/-- Walls of the first kind have even data on their sides. -/
theorem datum_even {W : S10.Wall} (hW : WallParity false W) (s : Side) : ∃ a : ℤ, W.datum s = (2 * a : ℤ) * heightGap := by
  have h : W.level % 2 = 1 := by simpa [WallParity] using hW
  cases s
  · refine ⟨(W.level - 1) / 2, ?_⟩
    rw [show 2 * ((W.level - 1) / 2) = W.level - 1 by omega]
    simp only [Wall.datum, sideHeight, integerHeight, Side.sign]
    push_cast; ring
  · refine ⟨(W.level + 1) / 2, ?_⟩
    rw [show 2 * ((W.level + 1) / 2) = W.level + 1 by omega]
    simp only [Wall.datum, sideHeight, integerHeight, Side.sign]
    push_cast; ring

/-- Whole walls around every bounded set. -/
def Exhausted (J : AuxiliaryField) : Prop := ∀ n : ℕ, ∃ (R : ℕ) (W : S10.Wall) (b : Bool),
  S16.WholeWallAround (0,J) (Metric.closedBall 0 n) ⟨Metric.ball 0 R,Metric.isOpen_ball⟩ W b

theorem ae_exhausted (hX : I01.WholeWallExhaustion) : ∀ᵐ J ∂auxiliaryLaw, Exhausted J := by
  refine ae_all_iff.2 fun n => ?_
  have h2 := hX 0 (Metric.closedBall 0 n) Metric.isBounded_closedBall
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' h2 fun R => measure_mono fun J hJ ⟨W, b, hW⟩ => ?_) bot_le
  exact hJ ⟨R, W, b, hW⟩

theorem around {J : AuxiliaryField} (h : Exhausted J) (n : ℕ) : ∃ (R : ℕ) (W : S10.Wall) (s : Side), Occurs (walls false J) W ∧
    W.Valid ∧ pole ∉ closure (W.side s) ∧ closure (W.side s) ∪ W.loop.trace ⊆ pt '' Metric.ball (0:ℂ) R ∧
      pt '' Metric.closedBall (0:ℂ) n ⊆ W.side s := by
  obtain ⟨R, W, b, h1, h2, h3, h4, δ, hδ, h5⟩ := h n
  refine ⟨R, W, _, h1, h2, h3, h4, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h5 z hz ⟨z, Metric.mem_closedBall_self hδ.le, rfl⟩

/-- **Both parities.** Around every ball there is a wall with datum 0 modulo 4 inside, and one without. -/
theorem parity_pair {J : AuxiliaryField} (hJ : P209.Nice J) (hM : P357.More false J) (hE : Exhausted J) (n : ℕ) (b : Prop) :
    ∃ (W : S10.Wall) (s : Side), Occurs (walls false J) W ∧ pole ∉ W.side s ∧ pt '' Metric.closedBall (0:ℂ) n ⊆ W.side s ∧
      (Zero4 (W.datum s) ↔ b) := by
  have hS := hJ.valid false
  obtain ⟨R, W1, s1, a1, a2, a3, a4, a5⟩ := around hE n
  obtain ⟨-, W2, s2, b1, b2, b3, -, b5⟩ := around hE (max R n)
  have hp2 : pole ∉ W2.side s2 := fun h => b3 (subset_closure h)
  have h12 : closure (W1.side s1) ∪ W1.loop.trace ⊆ W2.side s2 := by
    refine a4.trans (Subset.trans (image_mono ?_) b5)
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by exact_mod_cast le_max_left R n))
  have hn2 : pt '' Metric.closedBall (0:ℂ) n ⊆ W2.side s2 :=
    Subset.trans (image_mono (Metric.closedBall_subset_closedBall (by exact_mod_cast le_max_right R n))) b5
  have hne : W1.loop ≠ W2.loop := fun h => by
    obtain ⟨x, hx⟩ := (P209.simple_trace_nontrivial a2.1).nonempty
    exact P209.side_sub W2 s2 (h12 (Or.inr hx)) (h ▸ hx)
  obtain ⟨X, v, hX, hXs⟩ := P209.exists_edge hS b1 (t := s2) (V := W1) (u := s1)
    ⟨a1, hne, subset_closure.trans (subset_union_left.trans h12)⟩
  have hpX : pole ∉ X.side v := fun h => hp2 (hX.1.2.2 h)
  have hg := P357.sign_rule hJ hM b1 hp2 hX
  obtain ⟨j, hj⟩ := (P209.gap_spec hJ b1 hX.1.1).1
  have hd := P357.datum_opp X v
  obtain ⟨a, ha⟩ := datum_even (hS.1 W2 b1).2.1 s2
  have e1 : X.datum v.opp = ((2 * a - 4 * j : ℤ):ℝ) * heightGap := by
    rw [hj, ha] at hg
    unfold commonPeriod at hg
    push_cast at hg ⊢
    linarith
  have key : Zero4 (X.datum v) ↔ ¬ Zero4 (W2.datum s2) := by
    rw [ha, zero4_int]
    rcases hd with h | h
    · rw [h, e1, show ((2 * a - 4 * j : ℤ):ℝ) * heightGap + P357.g2 = ((2 * a - 4 * j + 2 : ℤ):ℝ) * heightGap by
        unfold P357.g2; push_cast; ring, zero4_int]
      omega
    · rw [h, e1, show ((2 * a - 4 * j : ℤ):ℝ) * heightGap - P357.g2 = ((2 * a - 4 * j - 2 : ℤ):ℝ) * heightGap by
        unfold P357.g2; push_cast; ring, zero4_int]
      omega
  by_cases h : Zero4 (W2.datum s2) ↔ b
  · exact ⟨W2, s2, b1, hp2, hn2, h⟩
  · exact ⟨X, v, hX.1.1, hpX, a5.trans hXs, by rw [key]; tauto⟩

/-- "Blue at 0" is read on the wall itself. -/
theorem wallBlue_iff {x : WallSample} (hS : ValidSystem false x.2) {V : S10.Wall} (hV : Occurs x.2 V) {s : Side}
    {p : ST1.Sphere} (h : p ∈ V.side s) : wallBlue V.loop p x ↔ Zero4 (V.datum s) := by
  obtain ⟨m, hm⟩ := hV
  have e : selectedWall x.2 m = V := by simp [selectedWall, hm]
  constructor
  · rintro ⟨n, h1, h2, t, h3, k, hk⟩
    obtain ⟨V', hV'⟩ := Option.isSome_iff_exists.1 h1
    have e' : selectedWall x.2 n = V' := by simp [selectedWall, hV']
    rw [e'] at h2 h3 hk
    have hnm := hS.2.1 n m V' V hV' hm h2
    subst hnm
    obtain rfl : V' = V := Option.some.inj (hV'.symm.trans hm)
    have hd := (P209.sides (hS.1 V' ⟨n, hm⟩).1 s).disj
    have : t = s := by
      by_contra hts
      have : t = s.opp := by cases t <;> cases s <;> simp_all [Side.opp]
      exact disjoint_left.1 hd h (this ▸ h3)
    exact ⟨k, this ▸ hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨m, by simp [hm], by rw [e], s, by rwa [e], k, by rw [e]; exact hk⟩

theorem side_component {V : S10.Wall} (hV : V.Valid) {s : Side} {p : ST1.Sphere} (h : p ∈ V.side s) :
    connectedComponentIn V.loop.traceᶜ p = V.side s := (P209.sides hV s).compA h

theorem not_component {V : S10.Wall} (hV : V.Valid) {s : Side} {p q : ST1.Sphere} (h : p ∈ V.side s) (hq : q ∉ V.side s) :
    p ∉ connectedComponentIn V.loop.traceᶜ q := fun h1 => by
  have h2 := connectedComponentIn_eq h1
  have hqt : q ∈ V.loop.traceᶜ := by
    by_contra hc
    rw [connectedComponentIn_eq_empty hc] at h1
    exact h1
  exact hq (side_component hV h ▸ h2 ▸ mem_connectedComponentIn hqt)

/-- For almost every sample of walls and every point Q (it will be the image of ∞): both answers to "the blue sides of
wall and map agree" occur on loops which split 0 from ∞. -/
theorem walls_both (h6 : S10.P6_1) (hX : I01.WholeWallExhaustion) : ∀ᵐ x ∂preliminaryLaw false,
    ∀ (Q : ST1.Sphere) (b : Prop), ∃ i : Occurrence (unmarked x.2), Splits (occurrenceLoop i) ∧
      ((wallBlue (occurrenceLoop i) (pt 0) x ↔ pt 0 ∉ connectedComponentIn (occurrenceLoop i).traceᶜ Q) ↔ b) := by
  obtain ⟨-, haux, hen, -⟩ := (h6.1 false).1
  have h1 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J ∧ P357.More false J ∧ Exhausted J :=
    (P209.ae_nice P201.U6_1a_new h6.1 h6.2.1 h6.2.2.2.1).and
      ((P357.ae_more P201.U6_1a_new h6.1 h6.2.1 false).and (ae_exhausted hX))
  rw [← haux] at h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, (h6.2.1 false).1.2.1, hen] with x ⟨a1, a2, a3⟩ h4 h5 Q b
  obtain ⟨n, c, hc⟩ : ∃ (n : ℕ) (c : Prop), ∀ (V : S10.Wall) (s : Side), V.Valid → pole ∉ V.side s →
      pt '' Metric.closedBall (0:ℂ) n ⊆ V.side s → (pt 0 ∉ connectedComponentIn V.loop.traceᶜ Q ↔ c) := by
    have h0 (n : ℕ) : pt 0 ∈ pt '' Metric.closedBall (0:ℂ) n := ⟨0, by simp, rfl⟩
    induction Q using OnePoint.rec with
    | infty => exact ⟨0, True, fun V s hV hp hs => iff_true_intro (not_component hV (hs (h0 0)) hp)⟩
    | coe q =>
      obtain ⟨n, hn⟩ := exists_nat_ge ‖q‖
      refine ⟨n, False, fun V s hV hp hs => iff_false_intro (not_not.2 ?_)⟩
      have h2 : (q : ST1.Sphere) ∈ V.side s := hs ⟨q, by simpa using hn, rfl⟩
      rw [side_component hV h2]
      exact hs (h0 n)
  obtain ⟨W, s, b1, b2, b3, b4⟩ := parity_pair a1 a2 a3 n (c ↔ b)
  obtain ⟨V, hV, hWV⟩ := h4.2 W b1
  have hVv := (h5.1.1 V hV).1
  rw [← P208.sameWall_side hWV] at b2 b3
  rw [← P208.sameWall_datum hWV] at b4
  have h0 : pt 0 ∈ V.side s := b3 ⟨0, by simp, rfl⟩
  have hd : 0 < V.loop.diameter :=
    Metric.diam_pos (P209.simple_trace_nontrivial hVv.1) (P170.trace_isClosed _).isCompact.isBounded
  let L : NonconstantLoop := ⟨V.loop, hd⟩
  have h6 : 0 < (unmarked x.2).multiplicity L := by
    have h7 := h5.2 L
    have h8 : 0 < ({n | ∃ W', x.2 n = some W' ∧ W'.loop = L.val} : Set ℕ).encard := by
      obtain ⟨n, hn⟩ := hV
      exact encard_pos.2 ⟨n, V, hn, rfl⟩
    rw [← h7] at h8
    exact_mod_cast h8
  refine ⟨⟨(L, 0), h6⟩, ?_, ?_⟩
  · change pt 0 ∈ (V.loop.trace ∪ connectedComponentIn V.loop.traceᶜ (OnePoint.infty : ST3.Sphere))ᶜ
    rintro (h | h)
    · exact P209.side_sub V s h0 h
    · exact not_component hVv h0 b2 h
  · change (wallBlue V.loop (pt 0) x ↔ pt 0 ∉ connectedComponentIn V.loop.traceᶜ Q) ↔ b
    rw [wallBlue_iff h5.1 hV h0, b4, hc V s hVv b2 b3]
    tauto

/-- For almost every sample and field both colourings are given by admissible central loops. -/
def BothColours : Prop := ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks y), ∀ b : Prop,
  ∃ i : Occurrence y.1.2, OrdinaryEnds (y,occurrenceLoop i,false) ∧
    ((wallBlue ((occurrenceLoop i).map (gaugeMap .marks y)) (gaugeMap .marks y (y.2 0)) w ↔
      markBlue (y,occurrenceLoop i,false)) ↔ b)

/-- A property of the wall sample passes to the companion kernel, together with its loops. -/
theorem companion_ae (hK : FieldCompanionExtension) (hU : S10.U6_1b) {p : WallSample → Prop}
    (hp : ∀ᵐ x ∂preliminaryLaw false, p x) :
    ∀ᵐ t ∂baseLaw, ∀ᵐ w ∂fieldCompanionKernel t, t.2 = unmarked w.2 ∧ p w := by
  have := hK.1
  have := (hU false).1.1
  have hu : Measurable fun w : WallSample => unmarked w.2 := (hU false).1.2.2.2.1
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hm : Measurable fun z : ST2.State × WallSample => ((z.1, unmarked z.2.2), z.2) :=
    (measurable_fst.prodMk (hu.comp measurable_snd)).prodMk measurable_snd
  have h1 : ∀ᵐ q ∂baseLaw ⊗ₘ fieldCompanionKernel, q.1.2 = unmarked q.2.2 ∧ q.2 ∉ N := by
    rw [hK.2]
    refine (ae_map_iff hm.aemeasurable ((measurableSet_eq_fun measurable_fst.snd (hu.comp measurable_snd)).inter
      (measurable_snd hNm.compl))).2 ?_
    exact (Measure.quasiMeasurePreserving_snd.ae (measure_eq_zero_iff_ae_notMem.1 hN0)).mono fun _ h => ⟨rfl, h⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with t ht
  filter_upwards [ht] with w hw
  exact ⟨hw.1, by by_contra hc; exact hw.2 (hN hc)⟩

theorem BothColours_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hX : I01.WholeWallExhaustion) :
    BothColours := by
  have hK := P513.FieldCompanionExtension_of hC h6.1
  have h1 := companion_ae hK h6.1 (walls_both h6 hX)
  rw [baseLaw, ← P513.normalized_law hC] at h1
  filter_upwards [ae_of_ae_map P513.measurable_normalized.aemeasurable h1, good_sample hC h9] with y h2 hy
  have hn := (ST2.normalizingMap_spec hy.1).2
  set f := S16.prescribedNormalization y.2 with hf
  have hg : gaugeMap .marks y = f := gaugeMap_marks y
  have h0 : f (y.2 0) = pt 0 := by
    rw [← hn 0]; exact (ST2.normalizingMap y.2).symm_apply_apply _
  have ht : gaugeTarget .marks y = P513.normalized y := by simp [gaugeTarget, P513.normalized]
  rw [ht, hg, h0]
  filter_upwards [h2] with w ⟨h3, h4⟩ b
  have h5 := h4 (f OnePoint.infty) b
  rw [← h3] at h5
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Occurrence (mapCollection f y.1.2), Splits (occurrenceLoop j) ∧
    ((wallBlue (occurrenceLoop j) (pt 0) w ↔
      pt 0 ∉ connectedComponentIn (occurrenceLoop j).traceᶜ (f OnePoint.infty)) ↔ b) := h5
  obtain ⟨e, he⟩ := mapCollection_spec f y.1.2
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [he i] at hj1 hj2
  refine ⟨i, (ends_iff hy _).2 hj1, ?_⟩
  obtain ⟨-, k2, k3, -⟩ := hy.2 i
  have hb : markBlue (y,occurrenceLoop i,false) ↔
      pt 0 ∉ connectedComponentIn ((occurrenceLoop i).map f).traceᶜ (f OnePoint.infty) := by
    change y.2 0 ∈ ((occurrenceLoop i).trace ∪ connectedComponentIn (occurrenceLoop i).traceᶜ (OnePoint.infty : ST3.Sphere))ᶜ ↔ _
    rw [P38.loop_map_trace, ← h0, ← image_compl_eq f.bijective, ← f.image_connectedComponentIn k2,
      f.injective.mem_set_image, mem_compl_iff, mem_union]
    tauto
  rw [hb]
  exact hj2

end CriticalFK.P705
