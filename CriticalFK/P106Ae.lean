import CriticalFK.P106Gen

/-! P106: the generating-trace property holds for almost every branch. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)

/-- A base point of the remaining domain. -/
def bp (g : Geometry) (s : ℝ≥0) : ℂ := fwdMapInv (Wr g) s Complex.I
theorem I_mem : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
theorem bp_mem (g : Geometry) (s : ℝ≥0) : bp g s ∈ DW g s := (conf g s).2.mapsTo I_mem

theorem filling_iff (g : Geometry) (s : ℝ≥0) :
    InteractingSLE.IsFilling (fwdHull (Wr g) s) (En g '' Icc 0 s) ↔
      MoT.S05M2.cpt (win (OW g s)) (bp g s) = win (DW g s) := by
  have hp1 : points (win (OW g s)) = OW g s := (OW_open g s).interior_eq
  have hp2 : points (win (DW g s)) = DW g s := (DW_open g s).interior_eq
  have hc : points (MoT.S05M2.cpt (win (OW g s)) (bp g s)) =
      connectedComponentIn (OW g s) (bp g s) := by
    show connectedComponentIn (points (win (OW g s))) _ = _
    rw [hp1]
  constructor
  · rintro ⟨⟨z, hz, he⟩, -⟩
    refine TopologicalSpace.Opens.ext ?_
    show points _ = points _
    rw [hc, hp2]
    have hb : bp g s ∈ connectedComponentIn (OW g s) z := by
      show _ ∈ connectedComponentIn (H \ _) z
      rw [he]; exact bp_mem g s
    rw [← connectedComponentIn_eq hb]; exact he
  · intro h
    refine ⟨⟨bp g s, bp_mem g s, ?_⟩, fun hb => ?_⟩
    · have := congrArg points h
      rw [hc, hp2] at this
      exact this
    · obtain ⟨R, hR⟩ := (hb.union (InteractingSLE.isBounded_fwdHull (Wr_cont g) s)).subset_closedBall 0
      have h1 : ((|R| + 1 : ℝ) : ℂ) * Complex.I ∈ H := by
        show 0 < (((|R| + 1 : ℝ) : ℂ) * Complex.I).im
        simp; positivity
      have h2 : ((|R| + 1 : ℝ) : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) R := by
        refine hR ?_
        by_cases hk : ((|R| + 1 : ℝ) : ℂ) * Complex.I ∈ fwdHull (Wr g) s
        · exact Or.inr hk
        · exact Or.inl ⟨h1, hk⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
      linarith [le_abs_self R]

theorem gen_iff (g : Geometry) : Gen g ↔ Ok g ∧ ¬ ∃ s : ℝ≥0,
    MoT.S05M2.cpt (win (OW g s)) (bp g s) ≠ win (DW g s) := by
  constructor
  · intro h
    have hok : Ok g := ⟨h.tame, h.full0, h.cont, h.zero⟩
    refine ⟨hok, ?_⟩
    rintro ⟨s, hs⟩
    refine hs ((filling_iff g s).1 ?_)
    rw [Wr_eq hok, En_eq hok]
    exact h.gen.2.2 s ENNReal.coe_lt_top
  · rintro ⟨hok, h⟩
    refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, hok.2.1, hok.1.1.continuousOn, fun s _ => ?_⟩
    have := (filling_iff g s).2 (by_contra fun hn => h ⟨s, hn⟩)
    rw [Wr_eq hok, En_eq hok] at this
    exact this

theorem nullMeasurableSet_gen (μ : Measure Geometry) [SFinite μ] :
    NullMeasurableSet {g | Gen g} μ := by
  have hE : MeasurableSet {p : Geometry × ℝ≥0 |
      MoT.S05M2.cpt (win (OW p.1 p.2)) (bp p.1 p.2) ≠ win (DW p.1 p.2)} := by
    refine (measurableSet_eq_win ?_ (DW_meas measurable_fst measurable_snd)).compl
    exact MoT.S05M2.measurable_cpt.comp ((OW_meas measurable_fst measurable_snd).prodMk
      (minv_meas measurable_fst measurable_snd measurable_const fun _ => I_mem))
  have h := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hE
  have he : {g | Gen g} = {g | Ok g} ∩ {g : Geometry | ∃ s : ℝ≥0, (g, s) ∈ {p : Geometry × ℝ≥0 |
      MoT.S05M2.cpt (win (OW p.1 p.2)) (bp p.1 p.2) ≠ win (DW p.1 p.2)}}ᶜ := by
    ext g; exact gen_iff g
  rw [he]
  exact measurableSet_ok.nullMeasurableSet.inter h.compl

/-- Almost every branch is a Loewner chain with its generating trace. -/
theorem ae_gen (h : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ g ∂branchLaw (kappa γ), Gen g := by
  have ht := P103.ae_tame h hγ
  obtain ⟨hB, hpr, hm, hb, -⟩ := h.2.2 γ hγ
  have hn := nullMeasurableSet_gen (branchLaw (kappa γ))
  have hP := hB.1
  have h0 : ∀ᵐ b ∂branchSampleLaw (kappa γ), b.1 0 = 0 := by
    have hc : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
    have : SFinite fairSigns := by unfold fairSigns; infer_instance
    exact Measure.quasiMeasurePreserving_fst.ae (hB.2.1.mono fun w hw => hw.1)
  rw [ae_iff]
  show branchLaw (kappa γ) {g | Gen g}ᶜ = 0
  have hn' : NullMeasurableSet {g | Gen g}ᶜ ((branchSampleLaw (kappa γ)).map (branchGeometry (kappa γ))) := hn.compl
  unfold branchLaw
  rw [Measure.map_apply₀ hm hn']
  have ht' : ∀ᵐ b ∂branchSampleLaw (kappa γ), P103.Tame (branchGeometry (kappa γ) b) := by
    unfold branchLaw at ht
    exact ae_of_ae_map hm ht
  have hall : ∀ᵐ b ∂branchSampleLaw (kappa γ), Gen (branchGeometry (kappa γ) b) := by
    filter_upwards [hb, h0, ht'] with b hb hb0 hbt
    exact ⟨hbt, hb.2.2.2.1.1, P103.driver_continuous hb.2.2.2.1, P103.driver_zero _ hb0, hb.2.2.2.1⟩
  exact ae_iff.1 hall

end CriticalFK.P106
