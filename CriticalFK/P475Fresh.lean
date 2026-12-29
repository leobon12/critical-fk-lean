import CriticalFK.P475Kid
import CriticalFK.P201Core

/-! P475, part 7: **the law of one child.** For marked disks with any law with good marks and an independent free field with constant `b`: on
every event `B` of disk and geometry on which the child number `n` exists and has the constant `b'`, the pair (rooted disk of the child, field of the child) is a product, and the
second factor is the free field with constant `b'`. From `S44.Q13_fresh`, `S44.Q13_transport`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S44 (levelLaw geo critLaw signedSample)
open S07 (geometricMarks)

theorem ae_pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) {μ : Measure X} {ν : Measure Y}
    (e : μ.map f = ν) {p : Y → Prop} (h : ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂μ, p (f x) := by
  subst e; exact ae_of_ae_map hf.aemeasurable h

theorem ae_cast {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (e : μ = ν) {p : X → Prop} (h : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x := by
  subst e; exact h

theorem level_prob (b : ℝ) : IsProbabilityMeasure (levelLaw b) :=
  P201.gff_prob (U := dWin) (by rw [P131.points_dWin]; exact Metric.isBounded_ball) b

/-- `rawCut` reads only the marks, as far as chart, side and sign are concerned (as `P465.cut_marks`). -/
theorem raw_marks (d : MarkedD) {g : Geometry} {i : ℕ} {ch : PinchDisk S05.D} (e : rawCut 2 d g i = some ch) :
    ∃ ch', rawCut 2 (geometricMarks d.1.2 d.2) g i = some ch' ∧ ch'.time = ch.time ∧ ch'.chart = ch.chart ∧ ch'.side = ch.side ∧
      ch'.positive = ch.positive := by
  unfold rawCut at e ⊢
  simp only at e ⊢
  split at e
  · rename_i hh
    obtain rfl := Option.some.inj e
    exact ⟨_, ite_eq_left hh, rfl, rfl, rfl, rfl⟩
  · cases e

theorem sample_meas (H : S44.Q13_transport) (c : ℝ) : Measurable (signedSample c) := by
  have mG : Measurable fun r : S07.SignedRecord => r.geometry := (comap_measurable _).fst
  exact measurable_fst.prodMk (mG.comp (H.1.comp (measurable_const.prodMk (measurable_fst.fst.snd.prodMk
    (measurable_fst.snd.prodMk measurable_snd)))))

theorem geo_law (H : S44.Q13_transport) (c : ℝ) {x y : ℂ} (h : S44.GoodMarks x y) :
    Measurable (geo c x y) ∧ (levelLaw c).map (geo c x y) = critLaw := by
  have e : geo c x y = S44.crit ∘ S44.chordField c x y := funext fun J => S44.geometry_eq c _ _ J h
  refine ⟨by rw [e]; exact S44.measurable_crit.comp (H.2.1 c _ _ h).1, ?_⟩
  rw [e, ← Measure.map_map S44.measurable_crit (H.2.1 c _ _ h).1, (H.2.1 c _ _ h).2]; rfl

theorem sample_law (H : S44.Q13_transport) (c : ℝ) (κ : Measure MarkedD) [SFinite κ] (hκ : ∀ᵐ d ∂κ, P112.Marks d) :
    (κ.prod (levelLaw c)).map (signedSample c) = κ.prod critLaw := by
  have := level_prob c
  have := S44.critLaw_prob
  ext B hB
  rw [Measure.map_apply (sample_meas H c) hB, Measure.prod_apply ((sample_meas H c) hB), Measure.prod_apply hB]
  refine lintegral_congr_ae (hκ.mono fun d hd => ?_)
  obtain ⟨m, e⟩ := geo_law H c (x := d.1.2) (y := d.2) hd
  show _ = critLaw _
  rw [← e, Measure.map_apply m (measurable_prodMk_left hB)]
  rfl

/-- The child number `n` exists and its constant is `b'`. -/
def Data.E {n : ℕ} {M : Measure Cs} (D : Data n M) (b b' : ℝ) : Set Cs := {p | p ∈ D.V ∧ b + D.k p = b'}

theorem Data.mE {n : ℕ} {M : Measure Cs} (D : Data n M) (b b' : ℝ) : MeasurableSet (D.E b b') :=
  D.mV.inter (measurableSet_eq_fun (measurable_const.add D.mc) measurable_const)

/-- The field of the child, on the samples (marked disk, field). -/
def Data.fld {n : ℕ} {M : Measure Cs} (D : Data n M) (b : ℝ) (w : MarkedD × Fld dWin) : Fld dWin := D.T (w.2, signedSample b w)

theorem Data.mfld {n : ℕ} {M : Measure Cs} (D : Data n M) (H : S44.Q13_transport) (b : ℝ) : Measurable (D.fld b) :=
  comp_pair D.mT measurable_snd (sample_meas H b)

/-! ## The law, with everything which is known before -/

section Past
variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {m : Ω → MarkedD} {n : ℕ} {M : Measure Cs}

/-- What is known after the exploration: the past `ω` with the marked disk `m ω`, and the geometry. -/
def smp (m : Ω → MarkedD) (b : ℝ) (w : Ω × Fld dWin) : Ω × Geometry := (w.1, (signedSample b (m w.1, w.2)).2)

theorem meas_in (mm : Measurable m) : Measurable fun w : Ω × Fld dWin => (m w.1, w.2) := (mm.comp measurable_fst).prodMk measurable_snd

theorem meas_smp (H : S44.Q13_transport) (mm : Measurable m) (b : ℝ) : Measurable (smp m b) :=
  measurable_fst.prodMk (measurable_snd.comp ((sample_meas H b).comp (meas_in mm)))

theorem kid_rect (H : S44.Q13_transport) (hf : S44.Q13_fresh) (mm : Measurable m) (hκ : ∀ᵐ ω ∂κ, P112.Marks (m ω))
    (hM : (κ.map m).prod critLaw = M) (D : Data n M) (b b' : ℝ) {K : Set (Ω × Geometry)} (mK : MeasurableSet K)
    (hK : ∀ q ∈ K, (m q.1, q.2) ∈ D.E b b') {C : Set (Fld dWin)} (mC : MeasurableSet C) :
    (κ.prod (levelLaw b)) {w | smp m b w ∈ K ∧ D.fld b (m w.1, w.2) ∈ C} =
      (κ.prod (levelLaw b)) {w | smp m b w ∈ K} * levelLaw b' C := by
  have := level_prob b
  have := S44.critLaw_prob
  have ms := meas_smp H mm b
  have m1 : MeasurableSet {w : Ω × Fld dWin | smp m b w ∈ K} := ms mK
  have mf : Measurable fun w : Ω × Fld dWin => D.fld b (m w.1, w.2) := (D.mfld H b).comp (meas_in mm)
  have m2 : MeasurableSet {w : Ω × Fld dWin | D.fld b (m w.1, w.2) ∈ C} := mf mC
  have m12 : MeasurableSet {w : Ω × Fld dWin | smp m b w ∈ K ∧ D.fld b (m w.1, w.2) ∈ C} := m1.inter m2
  rw [Measure.prod_apply m12, Measure.prod_apply m1, ← lintegral_mul_const _ (measurable_measure_prodMk_left m1)]
  refine lintegral_congr_ae ?_
  have hsp := ae_cast hM D.spec
  filter_upwards [hκ, ae_of_ae_map mm.aemeasurable (Measure.ae_ae_of_ae_prod hsp)] with ω hd hs
  set d := m ω with hdd
  obtain ⟨mg, eg⟩ := geo_law H b (x := d.1.2) (y := d.2) hd
  have hs := ae_pull mg eg hs
  set B : Set Geometry := {g | (ω, g) ∈ K} with hB
  have mB' : MeasurableSet B := measurable_prodMk_left mK
  have key : ∀ᵐ J ∂levelLaw b, geo b d.1.2 d.2 J ∈ B → ∃ ch, rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) n = some ch ∧
      S44.cutConst b ch = b' ∧ S44.cutField J ch = D.fld b (d, J) := by
    filter_upwards [hs] with J hJ hg
    have hE := hK _ hg
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hJ.1.2 hE.1)
    obtain ⟨a1, -, a3⟩ := hJ.2 x hx
    obtain ⟨ch, c0, -, c2, c3, c4⟩ := raw_marks d hx
    refine ⟨ch, c0, ?_, ?_⟩
    · rw [← hE.2, ← a1 b]; unfold S44.cutConst; rw [c3, c4]
    · unfold S44.cutField; rw [c2]; exact (a3 J).symm
  have hF := hf b d.1.2 d.2 hd {n} B mB' (by
    filter_upwards [key] with J hJ hg i hi
    obtain ⟨ch, h, -⟩ := hJ hg
    rw [Finset.mem_singleton.1 hi]
    show (rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) n).isSome
    rw [h]; rfl) (fun _ => C.indicator 1) (fun _ => measurable_one.indicator mC)
  simp only [Finset.prod_singleton] at hF
  have mP := mg mB'
  have m3 : MeasurableSet {J : Fld dWin | D.fld b (d, J) ∈ C} := measurable_prodMk_left (x := ω) m2
  have e1 : ∫⁻ J in geo b d.1.2 d.2 ⁻¹' B, (rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) n).elim 1
      (fun ch => C.indicator 1 (S44.cutField J ch)) ∂levelLaw b = levelLaw b ({J | D.fld b (d, J) ∈ C} ∩ geo b d.1.2 d.2 ⁻¹' B) := by
    rw [← Measure.restrict_apply m3, ← lintegral_indicator_one m3]
    refine lintegral_congr_ae ((ae_restrict_iff' mP).2 (key.mono fun J hJ hg => ?_))
    obtain ⟨ch, h1, -, h3⟩ := hJ hg
    simp only [h1, Option.elim_some, h3]
    rfl
  have e2 : ∫⁻ J in geo b d.1.2 d.2 ⁻¹' B, (rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) n).elim 1
      (fun ch => ∫⁻ k, C.indicator 1 k ∂levelLaw (S44.cutConst b ch)) ∂levelLaw b = levelLaw b (geo b d.1.2 d.2 ⁻¹' B) * levelLaw b' C := by
    rw [mul_comm, ← setLIntegral_const]
    refine lintegral_congr_ae ((ae_restrict_iff' mP).2 (key.mono fun J hJ hg => ?_))
    obtain ⟨ch, h1, h2, -⟩ := hJ hg
    simp only [h1, Option.elim_some, h2]
    exact lintegral_indicator_one mC
  have e3 := e1.symm.trans (hF.trans e2)
  rw [inter_comm] at e3
  exact e3

/-- **The law of one child, given everything which is known before.** -/
theorem past_law (H : S44.Q13_transport) (hf : S44.Q13_fresh) [IsFiniteMeasure κ] (mm : Measurable m) (hκ : ∀ᵐ ω ∂κ, P112.Marks (m ω))
    (hM : (κ.map m).prod critLaw = M) (D : Data n M) (b b' : ℝ) {K : Set (Ω × Geometry)} (mK : MeasurableSet K)
    (hK : ∀ q ∈ K, (m q.1, q.2) ∈ D.E b b') :
    ((κ.prod (levelLaw b)).restrict (smp m b ⁻¹' K)).map (fun w => (smp m b w, D.fld b (m w.1, w.2))) =
      (((κ.prod (levelLaw b)).restrict (smp m b ⁻¹' K)).map (smp m b)).prod (levelLaw b') := by
  have := level_prob b
  have := level_prob b'
  have ms := meas_smp H mm b
  have mf : Measurable fun w : Ω × Fld dWin => D.fld b (m w.1, w.2) := (D.mfld H b).comp (meas_in mm)
  symm
  refine Measure.prod_eq fun A C mA mC => ?_
  rw [Measure.map_apply (ms.prodMk mf) (mA.prod mC), Measure.map_apply ms mA,
    Measure.restrict_apply ((ms.prodMk mf) (mA.prod mC)), Measure.restrict_apply (ms mA)]
  have h := kid_rect H hf mm hκ hM D b b' (mA.inter mK) (fun q hq => hK q hq.2) mC
  have e1 : (fun w => (smp m b w, D.fld b (m w.1, w.2))) ⁻¹' (A ×ˢ C) ∩ smp m b ⁻¹' K =
      {w | smp m b w ∈ A ∩ K ∧ D.fld b (m w.1, w.2) ∈ C} := by
    ext w; constructor
    · rintro ⟨⟨a, c⟩, e⟩; exact ⟨⟨a, e⟩, c⟩
    · rintro ⟨⟨a, e⟩, c⟩; exact ⟨⟨a, c⟩, e⟩
  rw [e1]; exact h

end Past

variable {κ : Measure MarkedD} [IsFiniteMeasure κ] {n : ℕ}

/-- **The law of one child.** -/
theorem kid_law (H : S44.Q13_transport) (hf : S44.Q13_fresh) (hκ : ∀ᵐ d ∂κ, P112.Marks d) (D : Data n (κ.prod critLaw)) (b b' : ℝ)
    {K : Set Cs} (mK : MeasurableSet K) (hK : K ⊆ D.E b b') :
    ((κ.prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map (fun w => (D.h (signedSample b w), D.fld b w)) =
      (((κ.prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map fun w => D.h (signedSample b w)).prod (levelLaw b') := by
  have := level_prob b
  have := level_prob b'
  have ms := sample_meas H b
  have h := past_law H hf (κ := κ) (m := id) measurable_id hκ (by rw [Measure.map_id]) D b b' (K := K) mK hK
  have h2 := congrArg (Measure.map (Prod.map D.h id)) h
  have mf := D.mfld H b
  have e1 : ((κ.prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map (fun w => D.h (signedSample b w)) =
      (((κ.prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map (signedSample b)).map D.h := (Measure.map_map D.mh ms).symm
  have e2 := Measure.map_prod_map (((κ.prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map (signedSample b)) (levelLaw b') D.mh measurable_id
  rw [Measure.map_id] at e2
  rw [e1, e2]
  refine Eq.trans ?_ h2
  exact (Measure.map_map (D.mh.prodMap measurable_id) (ms.prodMk mf)).symm

end CriticalFK.P475
