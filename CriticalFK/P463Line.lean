import CriticalFK.P463Tour
import CriticalFK.P463Chart
import CriticalFK.S44StatementsLine

/-! P463: **`S44.Line_trace`** from `S44.CritMap_exists`, `S44.Q13_trunk`, `S44.Q13_loops`, `S44.Q13_chart`: the exploration in the disk draws the level line and runs
around the loops of the full layer which the line meets. Deterministic for each field with a tour (`tours_of`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open S44 (GoodMarks chordField IsTour InTour Met trunkAt contact ring filling loopLayer toHalf)
open S10 (heightGap)
open P110 (Mo MoS)

/-! ## The trace of the line -/

theorem trace_line {k : HField} (hs : (S44.line k).Simple) (hc : halfChord (S44.line k)) :
    (S44.line k).trace = insert pole (pt '' range (trunkAt k)) := by
  have hf : (S44.line k).run 1 = pole := hc.2.1
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hv : ∀ s ∈ Ico (0 : ℝ) 1, pt (value ((S44.line k).run s)) = (S44.line k).run s := fun s h => by
    have hne : (S44.line k).run s ≠ pole := fun e => h.2.ne (hs ⟨h.1, h.2.le⟩ i1 (e.trans hf.symm))
    generalize (S44.line k).run s = p at hne
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hne
    | coe z => rfl
  have hu : ∀ u : ℝ≥0, (u : ℝ) / (1 + u) ∈ Ico (0 : ℝ) 1 := fun u => by
    have h0 := u.coe_nonneg
    have h1 : (0 : ℝ) < 1 + u := by linarith
    exact ⟨div_nonneg h0 h1.le, by rw [div_lt_one h1]; linarith⟩
  apply Subset.antisymm
  · rintro _ ⟨s, h, rfl⟩
    rcases h.2.eq_or_lt with rfl | h1
    · exact Or.inl hf
    · right
      have h2 : 0 < 1 - s := by linarith
      refine ⟨_, ⟨(s / (1 - s)).toNNReal, rfl⟩, ?_⟩
      have e : ((s / (1 - s)).toNNReal : ℝ) / (1 + (s / (1 - s)).toNNReal) = s := by
        rw [Real.coe_toNNReal _ (div_nonneg h.1 h2.le)]; field_simp; ring
      unfold S44.trunkAt
      rw [e, hv s ⟨h.1, h1⟩]
  · rintro p (rfl | ⟨_, ⟨u, rfl⟩, rfl⟩)
    · exact ⟨1, i1, hf⟩
    · exact ⟨_, ⟨(hu u).1, (hu u).2.le⟩, (hv _ (hu u)).symm⟩

/-! ## The tours in the disk -/

/-- The two clauses of `S44.Q13_chart` for one input. -/
def InDisk (c : ℝ) (x y : ℂ) (J : Fld dWin) : Prop :=
  let f := S05.parentChart (S07.geometricMarks x y)
  let k := chordField (c * heightGap) x y J
  let A := S10.fullLayer dWin c J
  (S44.line k).map f = S10.branch dWin c (pt x) (pt y) J ∧
  {q : Set ℂ × ℝ | ∃ n, S10.CellIndex dWin (loopLayer k) n ∧ q = (localCoord f '' filling k n, (loopLayer k).label n + c * heightGap)} =
    {q | ∃ n, S10.CellIndex dWin A n ∧ q = (points (S10.cell dWin A n), A.label n)}

theorem tours_of {c : ℝ} {x y : ℂ} {J : Fld dWin} (hg : GoodMarks x y)
    (hT : IsTour (chordField (c * heightGap) x y J) (S44.crit (chordField (c * heightGap) x y J)))
    (hs : (S44.line (chordField (c * heightGap) x y J)).Simple) (hc : halfChord (S44.line (chordField (c * heightGap) x y J)))
    (L : Loops (chordField (c * heightGap) x y J)) (hD : InDisk c x y J) : S44.LoopTours c x y J := by
  have hm := P101.mid_im hg.1 hg.2.1 hg.2.2
  have hm1 := P101.mid_norm x y
  unfold S44.LoopTours
  rw [S44.geometry_eq _ x y J hg]
  unfold InDisk at hD
  generalize chordField (c * heightGap) x y J = k at hT hs hc L hD ⊢
  generalize S44.crit k = g at hT ⊢
  let F := Mo x (P101.mid x y)
  have hF : S05.parentTrace (S07.geometricMarks x y) g = fun t => F (g.full t) := funext fun t => chart_value hg (hT.full.2 t)
  obtain ⟨hB, hC⟩ := hD
  dsimp only at hB hC ⊢
  rw [hF]
  have hinj : InjOn F {z | 0 ≤ z.im} := P110.mo_inj hg.1 hm1 hm
  have hcont : ∀ z : ℂ, 0 ≤ z.im → ContinuousAt F z := fun z hz => (P110.mo_cont hm hz).continuousAt
  have hdiff : DifferentiableOn ℂ F {z | 0 ≤ z.im} := fun z hz => (P110.mo_cont hm hz).differentiableWithinAt
  have hy : P110.MoS x (P101.mid x y) pole = pt y := by rw [P110.moS_pole, P101.mid_sq hg.1 hg.2.1]
  have hle : points hWin ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show 0 < z.im from hz)
  -- the line
  have htr : (S10.branch dWin c (pt x) (pt y) J).trace = insert (pt y) (pt '' range fun u => F (trunkAt k u)) := by
    have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
    have hco : ContinuousOn (S05.parentChart (S07.geometricMarks x y)) (closure half) :=
      (P212.parentChart_spec (d := S07.geometricMarks x y) hg.1 hg.2.1 hg.2.2).1.2
    rw [← hB, IGBlueprint.Lib.N4_1.trace_map_compact hK hc.2.2 hco, image_congr (fun z hz => parent_eqOn hg (hc.2.2 hz)), trace_line hs hc,
      image_insert_eq, hy, image_image, ← range_comp, ← range_comp]
    rfl
  -- a loop of the half-plane
  have hrf : ∀ n, S10.CellIndex dWin (loopLayer k) n → frontier (F '' filling k n) = F '' ring k n := fun n hn => by
    obtain ⟨h1, h2⟩ := closure_filling L hn
    have ho : IsOpen (filling k n) := (ring_eq L hn).1
    let C : Window := ⟨filling k n, ho⟩
    have e : points C = filling k n := rfl
    have := (frontier_image (φ := F) (C := C) h2 (hdiff.continuousOn.mono (h1.trans hle)) (hdiff.mono (subset_closure.trans (h1.trans hle)))
      (hinj.mono (h1.trans hle))).2.2
    exact this
  have hfl : ∀ n, S10.CellIndex dWin (loopLayer k) n →
      localCoord (S05.parentChart (S07.geometricMarks x y)) '' filling k n = F '' filling k n := fun n hn =>
    image_congr fun z hz => chart_value hg (hle ((closure_filling L hn).1 (subset_closure hz)))
  have to_disk : ∀ n, S10.CellIndex dWin (loopLayer k) n → ∃ i, S10.CellIndex dWin (S10.fullLayer dWin c J) i ∧
      frontier (points (S10.cell dWin (S10.fullLayer dWin c J) i)) = F '' ring k n := fun n hn => by
    obtain ⟨i, hi, e⟩ := hC.le ⟨n, hn, rfl⟩
    have e1 := congrArg Prod.fst e
    simp only at e1
    exact ⟨i, hi, by rw [← e1, hfl n hn, hrf n hn]⟩
  have from_disk : ∀ i, S10.CellIndex dWin (S10.fullLayer dWin c J) i → ∃ n, S10.CellIndex dWin (loopLayer k) n ∧
      frontier (points (S10.cell dWin (S10.fullLayer dWin c J) i)) = F '' ring k n := fun i hi => by
    obtain ⟨n, hn, e⟩ := hC.ge ⟨i, hi, rfl⟩
    have e1 := congrArg Prod.fst e
    simp only at e1
    exact ⟨n, hn, by rw [e1, hfl n hn, hrf n hn]⟩
  refine ⟨?_, ?_, fun j a b hj => ?_, fun i hi => ?_⟩
  · -- the end
    have h1 : ContinuousWithinAt (MoS x (P101.mid x y)) (closure half) pole := by
      have := (P110.moS_chart hg.1 hm1 hm).1.2
      refine this pole ?_
      have h2 := hc.2.2 (mem_image_of_mem (S44.line k).run (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ unitInterval))
      rwa [show (S44.line k).run 1 = pole from hc.2.1] at h2
    have h2 : Tendsto (fun t => pt (g.full t)) atTop (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨hT.far, Eventually.of_forall fun t => IGBlueprint.Lib.N11_4Tfc.pt_cl.2 (hT.full.2 t)⟩
    have h3 := h1.tendsto.comp h2
    rw [hy] at h3
    exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 h3
  · -- the line
    rw [htr]
    congr 2
    have h1 := image_free hT
    calc (range fun u => F (trunkAt k u)) = F '' range (trunkAt k) := (range_comp F (trunkAt k))
      _ = F '' (g.full '' {t | InTour g t}ᶜ) := by rw [h1]
      _ = _ := by rw [image_image]; rfl
  · -- the excursions
    obtain ⟨n, hn, hS⟩ := hT.tours j a b hj
    have hhalf : ∀ t, g.full t ∈ {z : ℂ | 0 ≤ z.im} := hT.full.2
    have hfull : ∀ S : Set ℝ≥0, (fun t => F (g.full t)) '' S = F '' (g.full '' S) := fun S => (image_image _ _ _).symm
    refine ⟨⟨hS.lt, congrArg F hS.closed, fun s hs t ht e => hS.once hs ht (hinj (hhalf s) (hhalf t) e)⟩, ?_, ?_⟩
    · rw [hfull, hfull]
      exact (tour_new hT L hj hn hS).image hinj (image_subset_iff.2 fun t _ => hhalf t) (image_subset_iff.2 fun t _ => hhalf t)
    · obtain ⟨i, hi, e⟩ := to_disk n hn.1
      obtain ⟨u, hu⟩ := hn.2
      refine ⟨i, ⟨hi, pt (F (trunkAt k u)), ⟨_, by rw [e]; exact mem_image_of_mem _ hu, rfl⟩, ?_⟩, by rw [e, hfull, hS.onto]⟩
      rw [htr]; exact Or.inr ⟨_, ⟨u, rfl⟩, rfl⟩
  · -- every loop which is met
    obtain ⟨hi1, p, ⟨w, hw, rfl⟩, hp⟩ := hi
    obtain ⟨n, hn, e⟩ := from_disk i hi1
    rw [e] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz' := ring_half L hn hz
    rw [htr] at hp
    have hu : ∃ u, trunkAt k u = z := by
      rcases hp with hp | ⟨_, ⟨u, rfl⟩, hp⟩
      · exfalso
        have h1 : F z = y := OnePoint.coe_injective hp
        have h2 := P110.mo_lt hg.1 hm1 hm (show 0 < z.im from hz')
        have h3 : ‖y‖ = 1 := hg.2.1
        rw [← h1] at h3
        exact h2.ne h3
      · have h1 : F (trunkAt k u) = F z := OnePoint.coe_injective hp
        refine ⟨u, hinj ?_ (hle hz') h1⟩
        obtain ⟨t, h2, h3⟩ := free_time hT u
        have h4 : trunkAt k u = g.full t := by rw [(hT.off t h3).1, hT.trunk, h2]
        rw [h4]; exact hT.full.2 t
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨j, ⟨a, b, hj, hS⟩, -⟩ := hT.all n ⟨hn, u, hz⟩
    exact ⟨j, a, b, hj, by rw [e, ← hS.onto, image_image]⟩

/-! ## The theorem -/

/-- **`S44.Line_trace`.** -/
theorem Line_trace_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_loops) (h3 : CriticalFK.S44.Q13_chart) :
    CriticalFK.S44.Line_trace := by
  intro c ν hν hm
  have := levelLaw_prob (c * heightGap)
  have hL : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), Loops k := h2.2.mono fun k hk => ⟨fun n hn => (hk.2.1 n hn).2.2, hk.2.2.1⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm, h3 c ν ⟨hν, hm⟩, ae_chord (c * heightGap) ae_half,
    ae_chord (c * heightGap) hL, ae_chord (c * heightGap) (S44.crit_spec h1).2.2] with w hg hd hh hl ht
  have e : mk w.1 = (w.1.1, w.1.2) := ite_eq_left hg
  rw [e] at hh hl ht
  exact tours_of hg ht hh.1 hh.2 hl hd

end CriticalFK.P463
