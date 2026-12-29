import CriticalFK.P2122Path
import CriticalFK.P2122Inf
import CriticalFK.P1693Dense
import CriticalFK.P881Base

/-! P2122: losses and gains of a sweep converge. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical NNReal
namespace CriticalFK.P2122
open I01 S08 P564 P965 P656 P1192 F14

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def sideKey (i : ℕ) : Side → S12.CoordinateKey | .left => .sweepLeft i | .right => .sweepRight i

/-- What the scales say about a sweep. -/
structure SweepRead (c : FiniteChartCode) (t : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (W : List RawMove) : Prop where
  path : (finiteScales c x P m).2.2 (sweepRank (mosaicRequests c.key.requests) t) = stepWordPath P W
  time : (finiteScales c x P m).2.1 (sweepRank (mosaicRequests c.key.requests) t) = (W.length : ℝ) / F05.peelingTime P
  inf : 1 < P → ∀ σ, BddBelow (range fun u => stepWordPath P W u (num σ)) ∧ (⨅ u, stepWordPath P W u (num σ)) = - ((lossAt c t σ x P m : ℝ) / P)
  change : ∀ σ, coordinate c (sideKey (sweepRank (mosaicRequests c.key.requests) t) σ) (finiteScales c x P m) =
    ((gainAt c t σ x P m : ℝ) - lossAt c t σ x P m) / P

theorem sweep_read (h : c.Realized x P m) {t a u v} (hr : requestAt c t = some (.sweep a u v)) : ∃ W, SweepRead c t x P m W := by
  have hg := P1192.pieces_get c x P m t
  rw [hr] at hg
  obtain ⟨p,hp,hq⟩ := Option.map_eq_some_iff.1 hg
  have hv := h.1.2.1 p (List.mem_of_getElem? hp)
  have hread := P1118.piece_get hp
  rw [hq] at hread
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨z',hz'⟩ := Option.isSome_iff_exists.1 hv.2.2.1
  have e1 : mosaicState x a p.first = some z := by rw [hread] at hz ⊢; exact hz
  have e2 : mosaicState x a p.last = some z' := by rw [hread] at hz' ⊢; exact hz'
  have h5 := hv.2.2.2
  rw [hq] at h5
  have hd : ∃ d, mosaicCaller x a = some d := by
    cases hc : mosaicCaller x a with
    | none => simp [mosaicState, hc] at e1
    | some d => exact ⟨d,rfl⟩
  have hl : p.last ≤ (mosaicTrace x a).length := P1374.state_length (Option.isSome_iff_exists.2 ⟨z',e2⟩)
  have hsw : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (sweepRank (mosaicRequests c.key.requests) t) = some p := by
    rw [P1159.sweep_piece hr rfl, ← hread]
  have hev : p.events = ((mosaicTrace x a).drop p.first).take (p.last-p.first) := by rw [hread]; rfl
  have hs : sweepRank (mosaicRequests c.key.requests) t < c.key.schema.sweeps := P1693.sweepRank_lt hr rfl
  have el : ∀ σ, lossAt c t σ x P m = loss x a p.first p.last σ := fun σ => by simp [lossAt, hp, hq, MosaicRequest.address]
  have eg : ∀ σ, gainAt c t σ x P m = gain x a p.first p.last σ := fun σ => by simp [gainAt, hp, hq, MosaicRequest.address]
  refine ⟨word x a p.first p.last,?_,?_,?_,?_⟩
  · change stepWordPath P ((actualSweep x P c.key.requests m _).map Prod.fst) = _
    rw [P1693.word_some hsw, hev, word, List.map_map]; rfl
  · have h1 : (finiteScales c x P m).2.1 (sweepRank (mosaicRequests c.key.requests) t) =
        (((((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (sweepRank (mosaicRequests c.key.requests) t)).map
          (fun p => p.last - p.first)).getD 0 : ℕ)) : ℝ) / F05.peelingTime P := by
      simp only [finiteScales, dite_eq_left hs]; rfl
    rw [h1, hsw]
    simp only [Option.map_some, Option.getD_some, word, List.length_map, List.length_take, List.length_drop]
    rw [min_eq_left (by omega)]
  · intro hP σ
    rw [el]
    exact word_inf hP hd h5.2.2.1.le hl σ
  · intro σ
    have hmem : sideKey (sweepRank (mosaicRequests c.key.requests) t) σ ∈ c.key.schema.first :=
      P881.key_mem (c := c) hr (by cases σ <;> simp [requestCoordinates, sideKey, P881.reqs]) (by cases σ <;> simp [sideKey])
    rw [coordinate_read hmem, el, eg]
    congr 1
    have L := low_le (x := x) (n := a) p.first p.last h5.2.2.1.le
    have f1 := side_of e1; have f2 := side_of e2
    have key : ((gain x a p.first p.last σ : ℕ) : ℝ) - (loss x a p.first p.last σ : ℕ) = ((sideLen x a p.last σ : ℤ) - sideLen x a p.first σ : ℤ) := by
      have := L σ
      unfold gain loss
      push_cast [Nat.cast_sub (L σ).1, Nat.cast_sub (L σ).2]; ring
    rw [key, f1, f2]
    cases σ
    · simp only [sideKey, mosaicFirstValue, hsw, Option.map_some, Option.getD_some, MosaicPiece.sideChange, hz, hz']; rfl
    · simp only [sideKey, mosaicFirstValue, hsw, Option.map_some, Option.getD_some, MosaicPiece.sideChange, hz, hz']; rfl

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

theorem index_tend : Tendsto (fun e : ℕ × (Ω × MosaicMarks) => e.1) (sure p c bound s) atTop := by
  intro V hV
  refine fun κ hκ => tendsto_const_nhds.congr' ?_
  filter_upwards [hV] with j hj
  have : {z : Ω × MosaicMarks | ¬ (j,z) ∈ (fun e : ℕ × (Ω × MosaicMarks) => e.1) ⁻¹' V} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz hj
  rw [this, measure_empty]

/-- Without keys everything converges. -/
theorem reads_bot (h : sure p c bound s = ⊥) (t : ℕ) : Reads p c bound s t :=
  ⟨0,0,fun σ => by rw [h]; exact ⟨tendsto_bot,tendsto_bot⟩⟩

/-- **Sweeps.** -/
theorem sweep_reads (h : IsBlockExtraction p F L) (hc : c.Separable) {t a u v} (hr : requestAt c t = some (.sweep a u v)) :
    Reads p c bound s t := by
  rcases (sure p c bound s).eq_or_neBot with hbot | hne
  · exact reads_bot hbot t
  have hS := scales_tend (bound := bound) (s := s) h hc
  have hR := (sure_iff p c bound s).2 (real_sure (bound := bound) (s := s) h hc)
  have hP1 : ∀ᶠ e in sure p c bound s, 1 < p.scale e.1 := index_tend.eventually (h.1.1.1.eventually_gt_atTop 1)
  set ρ := sweepRank (mosaicRequests c.key.requests) t with hρ
  have hpath : Tendsto (fun e : ℕ × (Ω × MosaicMarks) => (finiteScales c (p.finite e.1 e.2.1) (p.scale e.1) e.2.2).2.2 ρ) (sure p c bound s) (𝓝 (s.2.2 ρ)) :=
    (((continuous_apply ρ).comp (continuous_snd.comp continuous_snd)).tendsto s).comp hS
  have htime : Tendsto (fun e : ℕ × (Ω × MosaicMarks) => (finiteScales c (p.finite e.1 e.2.1) (p.scale e.1) e.2.2).2.1 ρ) (sure p c bound s) (𝓝 (s.2.1 ρ)) :=
    (((continuous_apply ρ).comp (continuous_fst.comp continuous_snd)).tendsto s).comp hS
  let N : ℝ≥0 := Real.toNNReal (s.2.1 ρ + 1)
  have hloss : ∀ σ, Tendsto (scaled p fun x P m => (lossAt c t σ x P m : ℝ)) (sure p c bound s) (𝓝 (-⨅ u, s.2.2 ρ u (num σ))) := by
    intro σ
    have h1 := (inf_limit hpath (N := N) (num σ) (by
      filter_upwards [hR, hP1, htime.eventually (gt_mem_nhds (lt_add_one _))] with e e1 e2 e3
      obtain ⟨W,hW⟩ := sweep_read e1 hr
      rw [hW.path]
      rw [hW.time] at e3
      exact ⟨(hW.inf e2 σ).1,fun u hu => word_stop e2 W (e3.le.trans (Real.le_coe_toNNReal _)) hu⟩)).neg
    refine h1.congr' ?_
    filter_upwards [hR, hP1] with e e1 e2
    obtain ⟨W,hW⟩ := sweep_read e1 hr
    rw [hW.path, (hW.inf e2 σ).2, neg_neg]; rfl
  refine ⟨fun σ => -⨅ u, s.2.2 ρ u (num σ),fun σ => coordinate c (sideKey ρ σ) s + -⨅ u, s.2.2 ρ u (num σ),fun σ => ⟨hloss σ,?_⟩⟩
  refine ((((coordinate_continuous c (sideKey ρ σ)).tendsto s).comp hS).add (hloss σ)).congr' ?_
  filter_upwards [hR] with e e1
  obtain ⟨W,hW⟩ := sweep_read e1 hr
  have h1 := hW.change σ
  rw [← hρ] at h1
  simp only [Function.comp, scaled]
  rw [h1]; ring
end

end CriticalFK.P2122
