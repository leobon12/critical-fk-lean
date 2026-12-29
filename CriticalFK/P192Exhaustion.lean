import CriticalFK.P192Pieces
import CriticalFK.P192Placed
import CriticalFK.P192Resample
import CriticalFK.S09StatementsExactVolume

/-! P192: `S09.CountingExhaustion`. The premise itself places all large maps, so that no
uniformization theorem is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

variable {L : ST2.State × Loop → ℝ} {a b δ : ℕ → ℝ}

theorem new_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {κ : X → Measure Y}
    (hκ : Measurable κ) {S : Set Y} (hS : MeasurableSet S) :
    MeasurableSet {x | κ x S ≠ 0 ∧ κ x S ≠ ⊤} := by
  have h : Measurable (fun x => κ x S) := (Measure.measurable_coe hS).comp hκ
  exact (h (measurableSet_singleton 0)).compl.inter (h (measurableSet_singleton ⊤)).compl

/-- Almost every limiting sphere is in one of the pieces. -/
theorem Facts.mem_piece {y : SphereSample} (h : Facts L a b δ y) (hc : Cutoffs a b δ)
    (hL : Measurable L) : y ∈ ⋃ m, limPiece L a b δ m := by
  obtain ⟨i⟩ := h.loop
  obtain ⟨m, hm⟩ := (h.eventually hc i).exists
  have hex : ∃ m, limMark y (limSet L (a m) (b m) (δ m)) ≠ 0 := by
    refine ⟨m, ?_⟩
    rw [h.count hc hL m]
    exact_mod_cast (Set.ncard_ne_zero_of_mem hm (h.finite hc m))
  refine mem_iUnion.2 ⟨Nat.find hex, fun k hk => not_not.1 (Nat.find_min hex hk),
    Nat.find_spec hex, ?_⟩
  rw [h.count hc hL]
  exact ENNReal.natCast_ne_top _

/-- Comparison along the tail, for the unmarked spheres. -/
theorem tail_exhaustion (hc : Cutoffs a b δ) (hL : Measurable L)
    (hLm : ∀ᵐ z ∂sphereMarkedLaw, intrinsicLength z.1.1.1 z.2.1 = L (z.1.1.1, z.2.1))
    (hF : ∀ᵐ y ∂sphereSamplingLaw, Facts L a b δ y)
    (hG : ∀ m, GoodSubsequences (finiteWindowLaw (a m) (b m)) (sphereWindowLaw (a m) (b m))
      (fun _ x y => MarkedComparison x y)) :
    GoodSubsequences finiteSphereLaw sphereSamplingLaw (fun _ => TailComparison) := by
  have : IsProbabilityMeasure sphereSamplingLaw :=
    P191.sampling_probability (ST2.Pcrit : Measure ST2.State) (cle4Law : Measure LoopCollection)
  have h1 (m : ℕ) : MeasurableSet (finPiece a b δ m) :=
    (early_measurable measurable_finMark (fun k => measurableSet_finSet (a k) (b k) (δ k)) m).inter
      (new_measurable measurable_finMark (measurableSet_finSet (a m) (b m) (δ m)))
  have h2 (m : ℕ) : MeasurableSet (limPiece L a b δ m) :=
    (early_measurable measurable_limMark
      (fun k => measurableSet_limSet hL (a k) (b k) (δ k)) m).inter
      (new_measurable measurable_limMark (measurableSet_limSet hL (a m) (b m) (δ m)))
  have d1 : Pairwise (Function.onFun Disjoint (finPiece a b δ)) :=
    piece_disjoint finMark fun k => finSet (a k) (b k) (δ k)
  have d2 : Pairwise (Function.onFun Disjoint (limPiece L a b δ)) :=
    piece_disjoint limMark fun k => limSet L (a k) (b k) (δ k)
  refine glue tailComparison_tail (fun m => piece hc hL hLm hF m (hG m)) (fun n => ?_) ?_
  · rw [← Measure.restrict_iUnion d1 h1]
    exact Measure.restrict_le_self
  · rw [← Measure.restrict_iUnion d2 h2]
    exact Measure.restrict_eq_self_of_ae_mem (hF.mono fun y hy => hy.mem_piece hc hL)

/-- Some wide window has positive mass. -/
theorem exists_wide (hc : Cutoffs a b δ) (hF : ∀ᵐ y ∂sphereSamplingLaw, Facts L a b δ y) :
    ∃ m, a m ≤ 1 ∧ 5 * a m + 1 ≤ b m ∧ sphereWindowLaw (a m) (b m) univ ≠ 0 := by
  have : IsProbabilityMeasure sphereSamplingLaw :=
    P191.sampling_probability (ST2.Pcrit : Measure ST2.State) (cle4Law : Measure LoopCollection)
  by_contra hno
  push Not at hno
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hc.a_lim.eventually_le_const zero_lt_one).and
    (hc.b_lim.eventually_ge_atTop 6))
  have h0 (m : ℕ) (hm : N ≤ m) : ∀ᵐ z ∂sphereMarkedLaw,
      ¬ (a m ≤ intrinsicLength z.1.1.1 z.2.1 ∧ intrinsicLength z.1.1.1 z.2.1 ≤ b m) := by
    have h1 := hN m hm
    have h2 := hno m h1.1 (by linarith [h1.1, h1.2])
    rw [sphereWindowLaw, Measure.restrict_apply_univ] at h2
    exact measure_eq_zero_iff_ae_notMem.1 h2
  have h1 : ∀ᵐ z ∂sphereMarkedLaw, False := by
    filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 fun hm => h0 m hm, marked_of_sample hF,
      marked_is_loop] with z h2 h3 ⟨i, hi⟩
    obtain ⟨m, hm, hN⟩ := ((h3.eventually hc i).and (eventually_ge_atTop N)).exists
    refine h2 m hN ?_
    rw [← hi]
    exact ⟨hm.1, hm.2.1⟩
  have h2 := loops_of_marked (G := fun _ _ => False) h1
  obtain ⟨y, h3, h4⟩ := (h2.and hF).exists
  exact h3 h4.loop.some

/-- Counting exhaustion, with the correct length as an input. -/
theorem exhaustion_of_length (h1 : CriticalFK.S02.T1_1) (h2 : CriticalFK.S08.P5_9)
    (h3 : CriticalFK.S09.IntrinsicLengthCorrect) : CriticalFK.S09.CountingExhaustion := by
  intro hprem
  obtain ⟨a, b, δ, hc⟩ := exists_cutoffs h3
  obtain ⟨L, hL, hLs, hLm⟩ := h3.1
  have hF := facts_ae h1 h2 h3 hc hLs
  have hG (m : ℕ) := hprem (a m) (b m) (hc.a_pos m) (hc.lt m) (hc.null m)
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_wide hc hF
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_placeable (hc.a_pos m) hm1 hm2 (hG m) hm3)
  have hT := tail_exhaustion hc hL hLm hF hG
  refine ⟨hT.1, fun h0 r hr => ?_⟩
  obtain ⟨s, hs, Q, hQ, hleft, hright, hgood⟩ := hT.2 h0 r hr
  let Φ : (ℕ → FiniteSample) × SphereSample → (ℕ → FiniteSample) × SphereSample :=
    fun x => (fun j => x.1 (j + N), x.2)
  have hx (j : ℕ) : Measurable (fun x : (ℕ → FiniteSample) × SphereSample => x.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hΦ : Measurable Φ := (Measurable.of_eval fun j => hx (j + N)).prodMk measurable_snd
  refine ⟨fun j => s (j + N), fun i j hij => hs (by omega), Q.map Φ,
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hQ, fun j => ?_, ?_, ?_⟩
  · rw [Measure.map_map (hx j) hΦ]
    exact hleft (j + N)
  · rw [Measure.map_map measurable_snd hΦ]
    exact hright
  · have hsize (j : ℕ) : ∀ᵐ x ∂Q, ((x.1 j).1 : ℕ) = r (s j) + 1 := by
      have h := P191.finiteSphere_size (r (s j))
      have e : normalizedFinite (finiteSphereLaw (r (s j))) = finiteSphereLaw (r (s j)) := by
        rw [normalizedFinite, measure_univ, inv_one, one_smul]
      rw [← e, ← hleft j] at h
      exact ae_of_ae_map (hx j).aemeasurable h
    have hall (n : ℕ) (hn : N ≤ n) (w : FiniteSample) (hw : (w.1 : ℕ) = n + 1) :
        Placeable (ST1.representative w.2.1).1.val := by
      obtain ⟨k, c, p⟩ := w
      obtain rfl : k = ⟨n + 1, Nat.succ_pos n⟩ := PNat.eq hw
      exact hN n hn c
    refine (ae_map_push hΦ (P := fun x => TailComparison x.1 x.2 ∧
      ∀ j, Placeable (ST1.representative (x.1 j).2.1).1.val) ?_).mono fun x hx => hx.1.fill hx.2
    filter_upwards [hgood, ae_all_iff.2 hsize] with x h4 h5
    refine ⟨tailComparison_tail _ _ h4 (fun j => j + N) (tendsto_add_atTop_nat N) _
      (.of_forall fun _ => rfl), fun j => hall (r (s (j + N))) ?_ _ (h5 (j + N))⟩
    exact (Nat.le_add_left N j).trans ((hs.id_le _).trans (hr.id_le _))

#print axioms exhaustion_of_length
end CriticalFK.P192
