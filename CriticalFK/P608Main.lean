import CriticalFK.P608Cells
import CriticalFK.P608Jumps

/-! P608: transferring the strict square moment to the geometric disk tree. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P608
open S44
open S07 hiding Side

lemma goodNodes_ae (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v := by
  filter_upwards [P467.tree_ok c1 c2] with x hx s σ v hv
  have he := P467.bead_mb hx s σ
  rw [hv] at he
  exact (hx s σ (P467.nd v) he.symm).goodNode

def lengthPair (x : Duo) : S07.Side → ℝ :=
  fun s => (S41.len 2 (ofSide7 s) x.1).toReal

lemma wholeLen_pair {x : Duo}
    (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) (v : CornerPath) :
    S49.wholeLen x = mixPerim (lengthPair x, v) := by
  have hl := (hg .left [] ⟨0, x, id⟩ rfl).lens
  simp only [S49.wholeLen, mixPerim, lengthPair, ofSide7]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hl .left).2.ne, ENNReal.ofReal_toReal (hl .right).2.ne]
  exact add_comm _ _

/-- Assembly from the geometric cuts and the recursive-family path law.
The extra upstream inputs are discharged in `P608Inputs`. -/
theorem success_from_laws (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2)
    (h12 : CriticalFK.S42.Q12_pair) (hF : CriticalFK.S44.Q14_family) :
    CriticalFK.S49.E2_success := by
  obtain ⟨c, Q, B, hm, hQ, hB, hfam, -⟩ := hF
  obtain ⟨V, hV, ⟨k, hk, hkfin, hmap⟩, hpath⟩ :=
    h12 Duo inferInstance S41.n1 S41.n3 c Q B duoLaw
      (fun s x => (S41.len 2 (ofSide7 s) x.1).toReal)
      (fun x => (trunkLen .left x).toReal) (fun s x => nestLens (ofSide7 s) x)
      hm hQ hB hfam
  let A : Duo → MixPoint := fun x => (lengthPair x, V x)
  change AEMeasurable A duoLaw at hV
  change duoLaw.map A = k • S42.cornerMix at hmap
  have hj : ∀ᵐ x ∂duoLaw, JumpsInside (V x) := by
    refine ae_of_ae_map (p := fun q : MixPoint => JumpsInside q.2) hV ?_
    rw [hmap]
    exact Measure.ae_smul_measure cornerMix_jumpsInside k
  have hg := goodNodes_ae c1 c2
  have hper : ∀ᵐ x ∂duoLaw, S49.wholeLen x = mixPerim (A x) :=
    hg.mono fun x hx => wholeLen_pair hx (V x)
  have hbound : ∀ᵐ x ∂duoLaw, S49.zeroSquares x ≤ offspringPower false 2 (V x) := by
    filter_upwards [hg, hpath, hj] with x hx hp hj
    have hN : ∀ s, S42.Fills (nestLens s x) ∧
        S42.Traces (nestLens s x) (S42.trunkPath (V x) (side7 s)) := by
      intro s
      have ht := hp.2.2 (side7 s)
      have he : ofSide7 (side7 s) = s := by cases s <;> rfl
      rw [he] at ht
      exact ⟨ht.1, ht.2.2⟩
    exact (zeroSquares_le_oddSquares hx (fun s => (hN s).1)).trans
      (oddSquares_le_offspring (fun s => (hN s).1) (fun s => (hN s).2) hj)
  let r := negativeMean 2
  have hr : r < 1 := negative_square_mean
  have hrfin : r ≠ ⊤ := (hr.trans ENNReal.one_lt_top).ne
  have hrreal : r.toReal < 1 := by
    exact (ENNReal.toReal_lt_toReal hrfin ENNReal.one_ne_top).2 hr
  refine ⟨1 - r.toReal, sub_pos.2 hrreal, sub_le_self _ ENNReal.toReal_nonneg,
    zeroSquares_aemeasurable c1 c2, ?_⟩
  intro f hf
  have hn : Measurable fun q : MixPoint => f (mixPerim q) * offspringPower false 2 q.2 :=
    (hf.comp measurable_mixPerim).mul ((P156.measurable_offspring false 2).comp measurable_snd)
  have hd : Measurable fun q : MixPoint => f (mixPerim q) * mixPerim q ^ 2 :=
    (hf.comp measurable_mixPerim).mul (measurable_mixPerim.pow_const 2)
  have en : ∫⁻ x, f (S49.wholeLen x) * offspringPower false 2 (V x) ∂duoLaw =
      k * ∫⁻ q, f (mixPerim q) * offspringPower false 2 q.2 ∂S42.cornerMix := by
    calc _ = ∫⁻ x, f (mixPerim (A x)) * offspringPower false 2 (A x).2 ∂duoLaw :=
          lintegral_congr_ae (hper.mono fun x hx => by rw [hx])
      _ = _ := by
        rw [← lintegral_map' hn.aemeasurable hV, hmap, lintegral_smul_measure, smul_eq_mul]
  have ed : ∫⁻ x, f (S49.wholeLen x) * S49.wholeLen x ^ 2 ∂duoLaw =
      k * ∫⁻ q, f (mixPerim q) * mixPerim q ^ 2 ∂S42.cornerMix := by
    calc _ = ∫⁻ x, f (mixPerim (A x)) * mixPerim (A x) ^ 2 ∂duoLaw :=
          lintegral_congr_ae (hper.mono fun x hx => by rw [hx])
      _ = _ := by
        rw [← lintegral_map' hd.aemeasurable hV, hmap, lintegral_smul_measure, smul_eq_mul]
  have er : ENNReal.ofReal (1 - (1 - r.toReal)) = r := by
    rw [sub_sub_cancel, ENNReal.ofReal_toReal hrfin]
  rw [er, ed]
  calc _ ≤ ∫⁻ x, f (S49.wholeLen x) * offspringPower false 2 (V x) ∂duoLaw :=
        lintegral_mono_ae (hbound.mono fun x hx => by gcongr)
    _ = _ := by rw [en, cornerMix_square f hf]; dsimp [r]; ring

end CriticalFK.P608

#print axioms CriticalFK.P608.success_from_laws
