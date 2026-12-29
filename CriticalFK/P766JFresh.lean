import CriticalFK.P766JAe
import CriticalFK.P155Right

/-! Copy of `P470Fresh` for the path `jumpReadout` (P766).
P470: the field in a disk which is cut off without a loop is free and independent of the exploration, as a law on the sample space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut pinchRun pinchChild J componentChart bornRegion birthTime isPositiveBirth rationalPoint)
open F04 (positiveQuadrant)
open P112 (Marks)
open P100 (Fine2)

/-- The `n`-th cut exists and is no loop. -/
def NCut (n : ℕ) (d : MarkedD) (g : Geometry) : Prop := ∃ ch, rawCut 2 d g n = some ch ∧ ch.positive = false
/-- The field in the `n`-th cut disk. -/
def kF (n : ℕ) (d : MarkedD) (g : Geometry) (J : Fld dWin) : Fld dWin := (rawCut 2 d g n).elim J fun ch => cutField J ch

/-- The marks alone decide on the cuts. -/
theorem cut_marks (D : S04.DiskState) (x y : ℂ) (g : Geometry) (n : ℕ) {ch : PinchDisk S05.D} (h : rawCut 2 ((D, x), y) g n = some ch) :
    ∃ ch', rawCut 2 (geometricMarks x y) g n = some ch' ∧ ch'.positive = ch.positive ∧ ch'.chart = ch.chart := by
  obtain ⟨a1, a2, a3⟩ := P100.raw_iff.1 h
  have r : bornRegion ((D, x), y) g = bornRegion (geometricMarks x y) g := by rw [P155.s_region (0, 0, 0) D]; rfl
  have b : birthTime ((D, x), y) g = birthTime (geometricMarks x y) g := by rw [P155.s_birth (0, 0, 0) D]; rfl
  have c : P100.Cuts ((D, x), y) g = P100.Cuts (geometricMarks x y) g := by rw [P155.s_cuts (0, 0, 0) D]; rfl
  refine ⟨P100.recd 2 (geometricMarks x y) g (rationalPoint n), P100.raw_iff.2 ⟨by rw [← c]; exact a1, by rw [← r]; exact a2, rfl⟩, ?_, ?_⟩
  · rw [a3]; show decide (isPositiveBirth g (birthTime (geometricMarks x y) g _).toNNReal) = decide (isPositiveBirth g (birthTime ((D, x), y) g _).toNNReal)
    rw [b]
  · rw [a3]; show componentChart (bornRegion (geometricMarks x y) g _) = componentChart (bornRegion ((D, x), y) g _); rw [r]

theorem meas_ppos : Measurable fun c : PinchDisk S05.D => c.positive := measurable_snd.snd.snd.fst.comp (comap_measurable _)

/-- Fixed marks: the statement of S44 for one cut. -/
theorem fresh_one (H : Q13_fresh) (d : MarkedD) (hd : Marks d) (n : ℕ) {B : Set Geometry} (hB : MeasurableSet B)
    (hs : ∀ᵐ J ∂levelLaw 0, geo 0 d.1.2 d.2 J ∈ B → NCut n d (geo 0 d.1.2 d.2 J)) (hm : Measurable (geo 0 d.1.2 d.2)) {C : Set (Fld dWin)} (hC : MeasurableSet C) :
    ∫⁻ J in geo 0 d.1.2 d.2 ⁻¹' B, C.indicator 1 (kF n d (geo 0 d.1.2 d.2 J) J) ∂levelLaw 0 = levelLaw 0 (geo 0 d.1.2 d.2 ⁻¹' B) * levelLaw 0 C := by
  obtain ⟨⟨D, x⟩, y⟩ := d
  have h := H 0 x y hd {n} B hB (hs.mono fun J hJ hb i hi => by
    obtain rfl : i = n := Finset.mem_singleton.1 hi
    obtain ⟨ch, h1, -⟩ := hJ hb
    obtain ⟨ch', h2, -⟩ := cut_marks D x y _ i h1
    exact Option.isSome_iff_exists.2 ⟨ch', h2⟩) (fun _ => C.indicator 1) (fun _ => measurable_one.indicator hC)
  simp only [Finset.prod_singleton] at h
  have hS : MeasurableSet (geo 0 x y ⁻¹' B) := hm hB
  have key : ∀ᵐ J ∂levelLaw 0, J ∈ geo 0 x y ⁻¹' B → ∃ ch, rawCut 2 (geometricMarks x y) (geo 0 x y J) n = some ch ∧
      kF n ((D, x), y) (geo 0 x y J) J = cutField J ch ∧ cutConst 0 ch = 0 := by
    filter_upwards [hs] with J hJ hb
    obtain ⟨ch, h1, h2⟩ := hJ hb
    obtain ⟨ch', k1, k2, k3⟩ := cut_marks D x y _ n h1
    refine ⟨ch', k1, ?_, ?_⟩
    · show (rawCut 2 ((D, x), y) (geo 0 x y J) n).elim J _ = _
      rw [h1]
      show cutField J ch = _
      unfold cutField; rw [k3]
    · unfold cutConst; rw [k2, h2]; rfl
  refine Eq.trans ?_ (h.trans ?_)
  · refine setLIntegral_congr_fun_ae hS ?_
    filter_upwards [key] with J hJ hb
    obtain ⟨ch, k1, k2, -⟩ := hJ hb
    show C.indicator 1 (kF n ((D, x), y) (geo 0 x y J) J) = (rawCut 2 (geometricMarks x y) (geo 0 x y J) n).elim 1 _
    rw [k1, k2]; rfl
  · rw [setLIntegral_congr_fun_ae (g := fun _ => levelLaw 0 C) hS ?_, setLIntegral_const, mul_comm]
    filter_upwards [key] with J hJ hb
    obtain ⟨ch, k1, -, k2⟩ := hJ hb
    show (rawCut 2 (geometricMarks x y) (geo 0 x y J) n).elim 1 _ = _
    rw [k1]
    show ∫⁻ k, C.indicator 1 k ∂levelLaw (cutConst 0 ch) = _
    rw [k2, lintegral_indicator_one hC]

/-- The law of the exploration for fixed marks. -/
theorem geo_law (H : Q13_transport) {x y : ℂ} (h : GoodMarks x y) : Measurable (geo 0 x y) ∧ (levelLaw 0).map (geo 0 x y) = critLaw := by
  obtain ⟨m, e⟩ := H.2.1 0 x y h
  have hc : geo 0 x y = S44.crit ∘ chordField 0 x y := funext fun J => S44.geometry_eq _ _ _ _ h
  refine ⟨by rw [hc]; exact S44.measurable_crit.comp m, ?_⟩
  rw [hc, ← Measure.map_map S44.measurable_crit m, e]; rfl

instance levelLaw_prob : IsProbabilityMeasure (levelLaw 0) := by unfold levelLaw; infer_instance

theorem Hyp.ae_law (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∀ᵐ p ∂S44.cutLaw z, Marks p.1 ∧ Fine2 p.2 := by
  have := J_prob hz
  have := critLaw_prob
  have h1 : ∀ᵐ g ∂critLaw, Fine2 g := S44.ae_critLaw (S44.fine_null critLaw) (H.fok.mono fun h hh => hh.fin)
  have h2 : ∀ᵐ p ∂(J 2 z).prod critLaw, Marks p.1 := Measure.quasiMeasurePreserving_fst.ae ((ae_dok hz).mono fun d hd => hd.marks)
  have h3 : ∀ᵐ p ∂(J 2 z).prod critLaw, Fine2 p.2 := Measure.quasiMeasurePreserving_snd.ae h1
  exact h2.and h3

/-- **The fresh field.** On the event that the `n`-th cut exists and is no loop, the pair (marked disk and exploration, field in the cut disk) has
a product law. -/
theorem Hyp.fresh_law (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (n : ℕ) :
    ∃ B : Set CutSample, MeasurableSet B ∧ (∀ᵐ p ∂S44.cutLaw z, p ∈ B ↔ NCut n p.1 p.2) ∧
      AEMeasurable (fun w : MarkedD × Fld dWin => kF n w.1 (gE w) w.2) ((sL z).restrict {w | NCut n w.1 (gE w)}) ∧
      ((sL z).restrict {w | NCut n w.1 (gE w)}).map (fun w => (S44.signedSample 0 w, kF n w.1 (gE w) w.2)) =
        ((S44.cutLaw z).restrict B).prod (levelLaw 0) := by
  have := J_prob hz
  have := critLaw_prob
  obtain ⟨hσ, hσl⟩ := H.trans.2.2 z hz 0
  have hR : AEMeasurable (S07.cutReadout 2) (S44.cutLaw z) := (H.read z hz).1
  obtain ⟨G, hGm, hGa, hG⟩ := P149.full_measurable_subset (hR.ae_eq_mk.and (H.ae_law hz))
  set R₀ := hR.mk _ with hR₀
  have hR₀m : Measurable R₀ := hR.measurable_mk
  set B : Set CutSample := G ∩ {p | ∃ c, (R₀ p).exploration.offspring n = some c ∧ c.positive = false} with hB
  have hBm : MeasurableSet B := by
    refine hGm.inter ?_
    have h1 : Measurable fun p => ((R₀ p).exploration.offspring n).elim true fun c => c.positive :=
      ((S06P1.measurable_elim _ meas_ppos).comp (P155.meas_offspring n)).comp hR₀m
    have h2 : {p | ∃ c, (R₀ p).exploration.offspring n = some c ∧ c.positive = false} =
        (fun p => ((R₀ p).exploration.offspring n).elim true fun c => c.positive) ⁻¹' {false} := by
      ext p
      rcases h3 : (R₀ p).exploration.offspring n with _ | c <;> simp [h3]
    rw [h2]; exact h1 (measurableSet_singleton _)
  have hoff : ∀ p ∈ G, (R₀ p).exploration.offspring n = (rawCut 2 p.1 p.2 n).map (pinchChild 2 p.1 p.2) := fun p hp => by
    rw [← (hG p hp).1]; rfl
  have hBN : ∀ p ∈ G, (p ∈ B ↔ NCut n p.1 p.2) := by
    intro p hp
    constructor
    · rintro ⟨-, c, h1, h2⟩
      rw [hoff p hp] at h1
      obtain ⟨ch, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨ch, h3, h2⟩
    · rintro ⟨ch, h1, h2⟩
      exact ⟨hp, pinchChild 2 p.1 p.2 ch, by rw [hoff p hp, h1]; rfl, h2⟩
  -- the chart is a measurable function of the exploration
  have hch : ∀ p ∈ B, ∃ ch, rawCut 2 p.1 p.2 n = some ch ∧ P155.chC n (R₀ p) = ch.chart ∧ Conf ch.chart dWin dWin := by
    intro p hp
    obtain ⟨ch, h1, -⟩ := (hBN p hp.1).1 hp
    refine ⟨ch, h1, ?_, ?_⟩
    · unfold P155.chC; rw [hoff p hp.1, h1]; rfl
    · obtain ⟨a1, -, a3⟩ := P100.raw_iff.1 h1
      rw [a3]
      exact P100.Cht.conf (a1.chart (hG p hp.1).2.1 (hG p hp.1).2.2.fair) a1.sub
  have hcf : ∀ p : B, Conf (P155.chC n (R₀ p.1)) dWin dWin := fun p => by
    obtain ⟨ch, -, h2, h3⟩ := hch p.1 p.2
    rw [h2]; exact h3
  have hk₀ : Measurable fun q : Fld dWin × B => pullAdd dWin (P155.chC n (R₀ q.2.1)) (fun _ => 0) q.1 :=
    N29_2.measurable_pullAdd_chartFamily (fun p : B => P155.chC n (R₀ p.1)) (fun _ _ => 0) (fun p => (hcf p).diff) (fun p => (hcf p).inj)
      (fun p => (hcf p).maps) (fun z _ => (P155.meas_chC n z).comp (hR₀m.comp measurable_subtype_coe)) (fun _ => continuousOn_const)
      (fun _ _ => measurable_const)
  set σ₀ := hσ.mk _ with hσ₀
  have hσ₀m : Measurable σ₀ := hσ.measurable_mk
  have hσe : S44.signedSample 0 =ᵐ[sL z] σ₀ := hσ.ae_eq_mk
  let K : MarkedD × Fld dWin → Fld dWin := fun w => if h : σ₀ w ∈ B then pullAdd dWin (P155.chC n (R₀ (σ₀ w))) (fun _ => 0) w.2 else w.2
  have hK : Measurable K := by
    refine Measurable.dite (s := {w | σ₀ w ∈ B}) (f := fun w => pullAdd dWin (P155.chC n (R₀ (σ₀ w.1))) (fun _ => 0) w.1.2) (g := fun w => w.1.2) ?_ ?_ (hσ₀m hBm)
    · exact hk₀.comp ((measurable_snd.comp measurable_subtype_coe).prodMk (Measurable.subtype_mk (h := fun w => w.2) (hσ₀m.comp measurable_subtype_coe)))
    · exact measurable_snd.comp measurable_subtype_coe
  have hae : ∀ᵐ w ∂sL z, σ₀ w = S44.signedSample 0 w ∧ (σ₀ w ∈ B ↔ NCut n w.1 (gE w)) ∧ (σ₀ w ∈ B → K w = kF n w.1 (gE w) w.2) := by
    have h1 : ∀ᵐ w ∂sL z, S44.signedSample 0 w ∈ G := by
      rw [← hσl] at hGa; exact ae_of_ae_map hσ hGa
    filter_upwards [hσe, h1] with w a b
    refine ⟨a.symm, by rw [← a]; exact hBN _ b, fun hw => ?_⟩
    obtain ⟨ch, k1, k2, -⟩ := hch _ hw
    show (if h : σ₀ w ∈ B then _ else _) = _
    rw [dite_eq_left hw, k2]
    rw [← a] at k1
    show _ = (rawCut 2 w.1 (gE w) n).elim w.2 fun ch => cutField w.2 ch
    rw [show rawCut 2 w.1 (gE w) n = some ch from k1]; rfl
  have hset : {w | NCut n w.1 (gE w)} =ᵐ[sL z] σ₀ ⁻¹' B := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hae] with w hw using hw.2.1.symm
  have hr : (sL z).restrict {w | NCut n w.1 (gE w)} = (sL z).restrict (σ₀ ⁻¹' B) := Measure.restrict_congr_set hset
  have hKe : ∀ᵐ w ∂(sL z).restrict (σ₀ ⁻¹' B), K w = kF n w.1 (gE w) w.2 := by
    refine (ae_restrict_iff' (hσ₀m hBm)).2 ?_
    filter_upwards [hae] with w hw using hw.2.2
  refine ⟨B, hBm, hGa.mono fun p hp => hBN p hp, ?_, ?_⟩
  · rw [hr]; exact ⟨K, hK, hKe.mono fun w hw => hw.symm⟩
  rw [hr, Measure.map_congr (g := fun w => (σ₀ w, K w))]
  swap
  · filter_upwards [hKe, ae_restrict_of_ae hσe] with w a b
    show (_, _) = (_, _)
    rw [a, b]
  symm
  have : IsProbabilityMeasure (S44.cutLaw z) := by unfold S44.cutLaw; infer_instance
  refine Measure.prod_eq fun A C hA hC => ?_
  rw [Measure.map_apply (hσ₀m.prodMk hK) (hA.prod hC), Measure.restrict_apply ((hσ₀m.prodMk hK) (hA.prod hC)), Measure.restrict_apply hA]
  -- disintegration over the marked disk
  have hE : MeasurableSet ((fun w => (σ₀ w, K w)) ⁻¹' A ×ˢ C ∩ σ₀ ⁻¹' B) := ((hσ₀m.prodMk hK) (hA.prod hC)).inter (hσ₀m hBm)
  have hAB := hA.inter hBm
  show ((J 2 z).prod (levelLaw 0)) _ = ((J 2 z).prod critLaw) (A ∩ B) * _
  rw [Measure.prod_apply hE, Measure.prod_apply hAB, ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine lintegral_congr_ae ?_
  have h1 := Measure.ae_ae_of_ae_prod hae
  filter_upwards [h1, ae_dok hz] with d h2 hd
  obtain ⟨m1, m2⟩ := geo_law H.trans (hd.marks : GoodMarks d.1.2 d.2)
  have hBd : MeasurableSet (Prod.mk d ⁻¹' (A ∩ B)) := measurable_prodMk_left hAB
  have h3 := fresh_one H.fresh d hd.marks n hBd (by
    filter_upwards [h2] with J hJ hb
    refine hJ.2.1.1 ?_
    rw [hJ.1]; exact hb.2) m1 hC
  have h4 : critLaw (Prod.mk d ⁻¹' (A ∩ B)) = levelLaw 0 (geo 0 d.1.2 d.2 ⁻¹' (Prod.mk d ⁻¹' (A ∩ B))) := by
    rw [← m2, Measure.map_apply m1 hBd]
  rw [h4, ← h3]
  have hE' : MeasurableSet (Prod.mk d ⁻¹' ((fun w => (σ₀ w, K w)) ⁻¹' A ×ˢ C ∩ σ₀ ⁻¹' B)) := measurable_prodMk_left hE
  rw [← lintegral_indicator_one hE', ← lintegral_indicator (m1 hBd)]
  refine lintegral_congr_ae ?_
  filter_upwards [h2] with J hJ
  obtain ⟨a, b, c⟩ := hJ
  have a' : σ₀ (d, J) = (d, geo 0 d.1.2 d.2 J) := a
  by_cases k : (d, geo 0 d.1.2 d.2 J) ∈ A ∩ B
  · have k1 : σ₀ (d, J) ∈ B := by rw [a']; exact k.2
    rw [indicator_of_mem (show J ∈ geo 0 d.1.2 d.2 ⁻¹' (Prod.mk d ⁻¹' (A ∩ B)) from k)]
    have k2 := c k1
    change K (d, J) = kF n d (geo 0 d.1.2 d.2 J) J at k2
    rw [← k2]
    by_cases k3 : K (d, J) ∈ C
    · rw [indicator_of_mem k3, indicator_of_mem]
      · rfl
      · refine ⟨⟨?_, k3⟩, k1⟩
        show σ₀ (d, J) ∈ A
        rw [a']; exact k.1
    · rw [indicator_of_notMem k3, indicator_of_notMem]
      exact fun h => k3 h.1.2
  · rw [indicator_of_notMem (show J ∉ geo 0 d.1.2 d.2 ⁻¹' (Prod.mk d ⁻¹' (A ∩ B)) from k), indicator_of_notMem]
    rintro ⟨⟨k1, -⟩, k2⟩
    change σ₀ (d, J) ∈ A at k1
    change σ₀ (d, J) ∈ B at k2
    rw [a'] at k1 k2
    exact k ⟨k1, k2⟩

end CriticalFK.P766.J
