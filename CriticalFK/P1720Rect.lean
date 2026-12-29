import CriticalFK.P1720Gen

/-! P1720, part 3: `P475.kid_rect` for finitely many cuts together. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1720
open S05
open P475 (Data Cs smp meas_smp meas_in level_prob geo_law ae_cast ae_pull raw_marks)
open S44 (levelLaw geo critLaw signedSample)
open S07 (geometricMarks)

variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {m : Ω → MarkedD} {M : Measure Cs}

/-- **The fields of finitely many cuts are independent free fields**, on events of the past and of the geometry on which these cuts exist and have
the constants `b' i`. -/
theorem joint_rect (H : S44.Q13_transport) (hf : S44.Q13_fresh) (mm : Measurable m) (hκ : ∀ᵐ ω ∂κ, P112.Marks (m ω))
    (hM : (κ.map m).prod critLaw = M) (D : ∀ i, Data i M) (b : ℝ) (S : Finset ℕ) (b' : ℕ → ℝ) {K : Set (Ω × Geometry)} (mK : MeasurableSet K)
    (hK : ∀ q ∈ K, ∀ i ∈ S, (m q.1, q.2) ∈ (D i).E b (b' i)) {C : ℕ → Set (Fld dWin)} (mC : ∀ i, MeasurableSet (C i)) :
    (κ.prod (levelLaw b)) {w | smp m b w ∈ K ∧ ∀ i ∈ S, (D i).fld b (m w.1, w.2) ∈ C i} =
      (κ.prod (levelLaw b)) {w | smp m b w ∈ K} * ∏ i ∈ S, levelLaw (b' i) (C i) := by
  have := level_prob b
  have := S44.critLaw_prob
  have ms := meas_smp H mm b
  have m1 : MeasurableSet {w : Ω × Fld dWin | smp m b w ∈ K} := ms mK
  have m2 : MeasurableSet {w : Ω × Fld dWin | ∀ i ∈ S, (D i).fld b (m w.1, w.2) ∈ C i} := by
    have e : {w : Ω × Fld dWin | ∀ i ∈ S, (D i).fld b (m w.1, w.2) ∈ C i} = ⋂ i ∈ S, {w | (D i).fld b (m w.1, w.2) ∈ C i} := by
      ext w; simp
    rw [e]
    exact S.measurableSet_biInter fun i _ => (((D i).mfld H b).comp (meas_in mm)) (mC i)
  have m12 : MeasurableSet {w : Ω × Fld dWin | smp m b w ∈ K ∧ ∀ i ∈ S, (D i).fld b (m w.1, w.2) ∈ C i} := m1.inter m2
  rw [Measure.prod_apply m12, Measure.prod_apply m1, ← lintegral_mul_const _ (measurable_measure_prodMk_left m1)]
  refine lintegral_congr_ae ?_
  have hsp : ∀ᵐ p ∂(κ.map m).prod critLaw, ∀ i, _ := ae_cast hM (ae_all_iff.2 fun i => (D i).spec)
  filter_upwards [hκ, ae_of_ae_map mm.aemeasurable (Measure.ae_ae_of_ae_prod hsp)] with ω hd hs
  set d := m ω with hdd
  obtain ⟨mg, eg⟩ := geo_law H b (x := d.1.2) (y := d.2) hd
  have hs := ae_pull mg eg hs
  set B : Set Geometry := {g | (ω, g) ∈ K} with hB
  have mB' : MeasurableSet B := measurable_prodMk_left mK
  have key : ∀ᵐ J ∂levelLaw b, geo b d.1.2 d.2 J ∈ B → ∀ i ∈ S, ∃ ch, rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) i = some ch ∧
      S44.cutConst b ch = b' i ∧ S44.cutField J ch = (D i).fld b (d, J) := by
    filter_upwards [hs] with J hJ hg i hi
    have hE := hK _ hg i hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hJ i).1.2 hE.1)
    obtain ⟨a1, -, a3⟩ := (hJ i).2 x hx
    obtain ⟨ch, c0, -, c2, c3, c4⟩ := raw_marks d hx
    refine ⟨ch, c0, ?_, ?_⟩
    · rw [← hE.2, ← a1 b]; unfold S44.cutConst; rw [c3, c4]
    · unfold S44.cutField; rw [c2]; exact (a3 J).symm
  have hF := hf b d.1.2 d.2 hd S B mB' (by
    filter_upwards [key] with J hJ hg i hi
    obtain ⟨ch, h, -⟩ := hJ hg i hi
    show (rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) i).isSome
    rw [h]; rfl) (fun i => (C i).indicator 1) (fun i => measurable_one.indicator (mC i))
  have mP := mg mB'
  have m3 : MeasurableSet {J : Fld dWin | ∀ i ∈ S, (D i).fld b (d, J) ∈ C i} := measurable_prodMk_left (x := ω) m2
  have e1 : ∫⁻ J in geo b d.1.2 d.2 ⁻¹' B, ∏ i ∈ S, (rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) i).elim 1
      (fun ch => (C i).indicator 1 (S44.cutField J ch)) ∂levelLaw b =
      levelLaw b ({J | ∀ i ∈ S, (D i).fld b (d, J) ∈ C i} ∩ geo b d.1.2 d.2 ⁻¹' B) := by
    rw [← Measure.restrict_apply m3, ← lintegral_indicator_one m3]
    refine lintegral_congr_ae ((ae_restrict_iff' mP).2 (key.mono fun J hJ hg => ?_))
    have h1 : ∀ i ∈ S, (rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) i).elim (1 : ℝ≥0∞) (fun ch => (C i).indicator 1 (S44.cutField J ch)) =
        if (D i).fld b (d, J) ∈ C i then 1 else 0 := fun i hi => by
      obtain ⟨ch, h1, -, h3⟩ := hJ hg i hi
      rw [h1, Option.elim_some, h3, indicator_apply]; rfl
    show ∏ i ∈ S, _ = _
    rw [Finset.prod_congr rfl h1, indicator_apply]
    by_cases hA : ∀ i ∈ S, (D i).fld b (d, J) ∈ C i
    · rw [ite_eq_left (show J ∈ {J | ∀ i ∈ S, (D i).fld b (d, J) ∈ C i} from hA)]
      exact Finset.prod_eq_one fun i hi => ite_eq_left (hA i hi)
    · rw [ite_eq_right (show J ∉ {J | ∀ i ∈ S, (D i).fld b (d, J) ∈ C i} from hA)]
      push Not at hA
      obtain ⟨i, hi, h⟩ := hA
      exact Finset.prod_eq_zero hi (ite_eq_right h)
  have e2 : ∫⁻ J in geo b d.1.2 d.2 ⁻¹' B, ∏ i ∈ S, (rawCut 2 (geometricMarks d.1.2 d.2) (geo b d.1.2 d.2 J) i).elim 1
      (fun ch => ∫⁻ k, (C i).indicator 1 k ∂levelLaw (S44.cutConst b ch)) ∂levelLaw b =
      levelLaw b (geo b d.1.2 d.2 ⁻¹' B) * ∏ i ∈ S, levelLaw (b' i) (C i) := by
    rw [mul_comm, ← setLIntegral_const]
    refine lintegral_congr_ae ((ae_restrict_iff' mP).2 (key.mono fun J hJ hg => ?_))
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨ch, h1, h2, -⟩ := hJ hg i hi
    simp only [h1, Option.elim_some, h2]
    exact lintegral_indicator_one (mC i)
  have e3 := e1.symm.trans (hF.trans e2)
  rw [inter_comm] at e3
  exact e3

end CriticalFK.P1720
