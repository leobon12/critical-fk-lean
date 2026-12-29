import CriticalFK.P1166Unsigned
import CriticalFK.P1166Disk

/-! From the unsigned identity on the side away from every rational point to
the signed identity on the side of the pole, by uniform labels. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

/-- On a valid pole-free wall the side of the pole is the side away from the
first rational point of the other side. -/
theorem outer_side {W : S10.Wall} (hW : W.Valid) {s : Side} (hp : pole ∈ W.side s) :
    pt (rationalPoint (insideIndex W.loop)) ∉ W.loop.trace ∧
      W.side s = offRegion W.loop (pt (rationalPoint (insideIndex W.loop))) := by
  have h := P209.sides hW s
  have hoff : offRegion W.loop pole = W.side s.opp := by
    unfold offRegion
    rw [h.compA hp, ← h.union, union_sdiff_left]
    exact h.disj.symm.sdiff_eq_left
  have hex : ∃ i : ℕ, pt (rationalPoint i) ∈ offRegion W.loop pole := by
    rw [hoff]
    have hr (r : ℚ × ℚ) : rationalPoint (Encodable.encode r) = (⟨r.1, r.2⟩ : ℂ) := by
      unfold rationalPoint
      rw [Encodable.encodek]
      apply Complex.ext <;> simp
    obtain ⟨r, t, h1, h2⟩ := P204.exists_rational_sides hW
    cases s
    · exact ⟨Encodable.encode t, by rw [hr]; exact h2⟩
    · exact ⟨Encodable.encode r, by rw [hr]; exact h1⟩
  have hm : pt (rationalPoint (insideIndex W.loop)) ∈ W.side s.opp := by
    rw [← hoff]
    exact Nat.sInf_mem hex
  refine ⟨disjoint_left.1 h.symm.disjA hm, ?_⟩
  unfold offRegion
  rw [h.symm.compA hm, ← h.union, union_sdiff_right]
  exact h.disj.sdiff_eq_left.symm

/-- The signed identity on the side of the pole. -/
theorem signed_outer {p : Bool} {Q : Measure WallSample} (hv : ∀ᵐ x ∂Q, ValidSystem p x.2)
    (hu : UniformLabels p Q) (hq : ∀ q : ℂ, UnsignedIdentity Q (pt q))
    {B : Set S10.Wall} (hB : MeasurableSet B) (hfin : wallCampbell Q (Prod.snd ⁻¹' B) < ∞)
    {s : Side} {χ : PlaneTest} (hs : SideSupport B s χ) (hp : ∀ W ∈ B, pole ∈ W.side s)
    {a : S10.Wall → ℂ} (ha : Measurable a) (ha1 : ∀ W, ‖a W‖ ≤ 1) :
    ∫ x in Prod.snd ⁻¹' B, a x.2 * ((loopChar χ (unmarked x.1.2) x.2.loop : ℂ) -
      zeroChar s χ x.2) ∂wallCampbell Q = 0 := by
  have hval := ae_wallCampbell_valid hv
  have hBm : MeasurableSet (Prod.snd ⁻¹' B : Set PalmSample) := hB.preimage measurable_snd
  let h : PalmSample → ℂ := fun x => a x.2 *
    ((loopChar χ (unmarked x.1.2) x.2.loop : ℂ) - zeroChar s χ x.2)
  have hhm : Measurable h := (ha.comp measurable_snd).mul
    ((Complex.measurable_ofReal.comp ((measurable_loopChar χ).comp measurable_unsign)).sub
      ((measurable_zeroChar s χ).comp measurable_snd))
  have hi : IntegrableOn h (Prod.snd ⁻¹' B) (wallCampbell Q) := by
    have : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    refine (integrable_const (2 : ℝ)).mono' hhm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hval, ae_restrict_mem hBm] with x hx hxB
    rw [norm_mul]
    calc _ ≤ (1 : ℝ) * (1 + 1) := by
          refine mul_le_mul (ha1 _) ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
            (norm_nonneg _) zero_le_one
          · rw [Complex.norm_real]
            exact abs_loopChar _ _ _
          · exact norm_zeroChar hx (hs _ hxB)
      _ = 2 := by norm_num
  let C : ℕ → Set S10.Wall := fun n => match (Encodable.decode n : Option (Bool × Bool × ℕ)) with
    | none => ∅
    | some y => {W | W = labelled p y.1 y.2.1 W.loop ∧ insideIndex W.loop = y.2.2}
  have hloop : Measurable fun W : S10.Wall => W.loop := P206.measurable_wallCode.fst
  have hlab (e k : Bool) : MeasurableSet {W : S10.Wall | W = labelled p e k W.loop} := by
    let := P206.wall_standardBorel
    exact measurableSet_eq_fun measurable_id ((measurable_labelled p e k).comp hloop)
  have hC (n : ℕ) : MeasurableSet (C n) := by
    dsimp only [C]
    split
    · exact MeasurableSet.empty
    · exact (hlab _ _).inter ((measurable_insideIndex.comp hloop) (measurableSet_singleton _))
  refine integral_zero_of_cover (h := h) measurable_snd hB hi hC ?_ ?_
  · filter_upwards [hu.1] with x hx _
    obtain ⟨e, k, hek⟩ := hx
    refine ⟨Encodable.encode (e, k, insideIndex x.2.loop), ?_⟩
    dsimp only [C]
    rw [Encodable.encodek]
    exact ⟨hek, rfl⟩
  · intro n A hA hAB
    cases hn : (Encodable.decode n : Option (Bool × Bool × ℕ)) with
    | none =>
      have h0 : A = ∅ := by
        refine eq_empty_of_forall_notMem fun W hW => ?_
        have h1 := (hAB hW).2
        dsimp only [C] at h1
        rw [hn] at h1
        exact h1
      rw [h0]
      simp
    | some y =>
      obtain ⟨e, k, i⟩ := y
      have hAC (W) (hW : W ∈ A) : W = labelled p e k W.loop ∧ insideIndex W.loop = i := by
        have h1 := (hAB hW).2
        dsimp only [C] at h1
        rw [hn] at h1
        exact h1
      let q := rationalPoint i
      let E : Set ST3.Loop := {L | labelled p e k L ∈ A ∧ pt q ∉ L.trace ∧
        tsupport χ ⊆ pt ⁻¹' offRegion L (pt q)}
      have hE : MeasurableSet E := by
        refine (measurable_labelled p e k hA).inter (MeasurableSet.inter ?_ ?_)
        · exact (((measurable_id.prodMk measurable_const) P170.measurableSet_trace) :
            MeasurableSet {L : ST3.Loop | pt q ∈ L.trace}).compl
        · have h1 := measurable_offWall (pt q)
            (P206.measurableSet_side χ.hasCompactSupport .right)
          have he : {L : ST3.Loop | tsupport χ ⊆ pt ⁻¹' offRegion L (pt q)} =
              offWall (pt q) ⁻¹' {W | tsupport χ ⊆ points (sideWindow W .right)} := by
            ext L
            change _ ↔ tsupport χ ⊆ points (sideWindow (offWall (pt q) L) .right)
            rw [P206.points_side]
            rfl
          change MeasurableSet {L : ST3.Loop | tsupport χ ⊆ pt ⁻¹' offRegion L (pt q)}
          rw [he]
          exact h1
      let T : Set PalmSample := {x | x.2 = labelled p e k x.2.loop}
      have hT : MeasurableSet T := (hlab e k).preimage measurable_snd
      let U : PalmSample → ST3.LoopCollection × ST3.Loop := fun x => (unmarked x.1.2, x.2.loop)
      have hU : Measurable U := measurable_unsign
      have hset : (Prod.snd ⁻¹' A : Set PalmSample) =ᵐ[wallCampbell Q]
          (U ⁻¹' (Prod.snd ⁻¹' E) ∩ T : Set PalmSample) := by
        filter_upwards [hval] with x hx
        apply propext
        constructor
        · intro hxA
          have hxA' : x.2 ∈ A := hxA
          obtain ⟨h1, h2⟩ := hAC _ hxA'
          have h3 := outer_side hx (hp _ (hAB hxA').1)
          rw [h2] at h3
          refine ⟨⟨?_, h3.1, ?_⟩, h1⟩
          · change labelled p e k x.2.loop ∈ A
            rwa [← h1]
          · have h4 := hs _ (hAB hxA').1
            rwa [P206.points_side, h3.2] at h4
        · rintro ⟨h1, h2⟩
          have h3 : labelled p e k x.2.loop ∈ A := h1.1
          have h4 : x.2 = labelled p e k x.2.loop := h2
          change x.2 ∈ A
          rwa [h4]
      let g : ST3.LoopCollection × ST3.Loop → ℂ := fun x =>
        a (labelled p e k x.2) * offDefect χ (pt q) x
      have hg : Measurable g := ((ha.comp (measurable_labelled p e k)).comp measurable_snd).mul
        (measurable_offDefect χ _)
      have heq : ∫ x in Prod.snd ⁻¹' A, h x ∂wallCampbell Q =
          ∫ x in Prod.snd ⁻¹' A, g (U x) ∂wallCampbell Q := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hval, ae_restrict_mem (hA.preimage measurable_snd)]
          with x hx hxA
        have hxA' : x.2 ∈ A := hxA
        obtain ⟨h1, h2⟩ := hAC _ hxA'
        have h3 := outer_side hx (hp _ (hAB hxA').1)
        rw [h2] at h3
        have h4 : zeroChar s χ x.2 = offChar χ (pt q) x.2.loop := by
          unfold zeroChar offChar
          rw [P206.points_side, h3.2]
        dsimp only [h, g, U, offDefect]
        rw [h4, ← h1]
      have hmeas : ((wallCampbell Q).restrict T).map U = (1 / 4 : ℝ≥0∞) • loopPalm Q := hu.2 e k
      have hEm : MeasurableSet (Prod.snd ⁻¹' E : Set (ST3.LoopCollection × ST3.Loop)) :=
        hE.preimage measurable_snd
      have hmass : loopPalm Q (Prod.snd ⁻¹' E) < ∞ := by
        have h1 : (1 / 4 : ℝ≥0∞) * loopPalm Q (Prod.snd ⁻¹' E) < ∞ := by
          rw [← smul_eq_mul, ← Measure.smul_apply, ← hmeas, Measure.map_apply hU hEm,
            Measure.restrict_apply (hEm.preimage hU), ← measure_congr hset]
          exact (measure_mono (preimage_mono fun W hW => (hAB hW).1)).trans_lt hfin
        by_contra hc
        rw [not_lt_top_iff.1 hc, ENNReal.mul_top (by norm_num)] at h1
        exact h1.ne rfl
      rw [heq, setIntegral_congr_set hset, ← Measure.restrict_restrict (hEm.preimage hU),
        ← setIntegral_map hEm hg.aestronglyMeasurable hU.aemeasurable, hmeas,
        Measure.restrict_smul, integral_smul_measure,
        hq q χ E hE hmass (fun L hL => hL.2) (fun L => a (labelled p e k L))
          (ha.comp (measurable_labelled p e k)) (fun L => ha1 _), smul_zero]

end CriticalFK.P1166
