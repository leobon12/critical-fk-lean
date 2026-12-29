import CriticalFK.P492SampleStep
import CriticalFK.P492Probability
import CriticalFK.P192Push

/-! Assembly of one induction step. The extraction for consistency comes
first; the extraction for total area then preserves that consistency. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

variable (hcap : S48.CapSphere) (hcouple : S48.StepCoupling)
  (hcons : S48.StepConsistency) (harea : S48.StepArea)
  (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
  (hnear : S48.LevelNear) (htree : S48.LevelTree)

include hcap hcouple hcons harea hmap hlifts hhome hnear htree in
theorem step_sequence {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (T : TreeSpace Ω) (hT : IsDiskTree T) (d : ℕ) (hd : Coupled T d)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ Q, SequenceCoupling T (k ∘ ι) Q ∧
      ∀ᵐ z ∂ Q, ∀ ε > 0, ∀ᶠ n in atTop, Near T (d + 1) ε (z.1 n) z.2 := by
  letI : StandardBorelSpace FDisk := inferInstance
  letI : StandardBorelSpace (ℕ → FDisk) := inferInstance
  obtain ⟨i, hi, Q, hQ, hdata⟩ := hcouple Ω T hT d hd k hk
  haveI := hQ.1
  obtain ⟨s, hs, hcs⟩ := hcons Ω T hT (k ∘ i) Q hQ
    (hdata.mono fun z ⟨L, hx, hL, hl, hn⟩ => ⟨L, hx, hL⟩)
  let R := Q.map (reindex s)
  have hR : SequenceCoupling T ((k ∘ i) ∘ s) R := sequenceCoupling_sub hQ s
  haveI := hR.1
  have hRdata : ∀ᵐ z ∂ R, ∃ L : LevelData, L.x = z.1 ∧ Level T z.2 L ∧
      Consistent T z.2 L ∧ LateSmall T z.2 L ∧
      ∀ j, (T.piece z.2 j).isSome → ∀ ε > 0, ∀ᶠ n in atTop,
        Near T d ε (L.child j n) (T.shift j z.2) := by
    apply P192.ae_map_push (measurable_reindex s)
    filter_upwards [hdata, hcs] with z hz hcz
    obtain ⟨L, hx, hL, hl, hn⟩ := hz
    refine ⟨L.sub s, congrArg (fun f => f ∘ s) hx, level_sub hL hs.tendsto_atTop,
      hcz L hx hL, lateSmall_sub hl hs.tendsto_atTop, ?_⟩
    intro j hj ε hε
    exact hs.tendsto_atTop.eventually (hn j hj ε hε)
  obtain ⟨r, hr, har⟩ := harea Ω T hT ((k ∘ i) ∘ s) R
    ((hk.comp hi.tendsto_atTop).comp hs.tendsto_atTop) hR
    (hRdata.mono fun z ⟨L, hx, hL, hc, hl, hn⟩ =>
      ⟨L, hx, hL, fun j hj => near_area_tendsto (hn j hj)⟩)
  refine ⟨i ∘ s ∘ r, hi.comp (hs.comp hr), R.map (reindex r), sequenceCoupling_sub hR r, ?_⟩
  apply P192.ae_map_push (measurable_reindex r)
  have hher : ∀ᵐ z ∂ R, Her T (d + 1) z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hR.2.2.symm ▸ ae_her hT (d + 1))
  filter_upwards [hRdata, har, hher] with z hz haz hgz
  obtain ⟨L, hx, hL, hc, hl, hn⟩ := hz
  have haz' : Tendsto (fun n => finiteArea ((L.sub r).x n)) atTop (𝓝 (T.disk z.2).totalArea) := by
    simpa [LevelData.sub, hx] using haz
  have hh := sample_step hcap hmap hlifts hhome hnear htree
    (level_sub hL hr.tendsto_atTop) (consistent_sub hc hr) (lateSmall_sub hl hr.tendsto_atTop)
    haz' d hgz.2 (fun j hj ε hε => hr.tendsto_atTop.eventually (hn j hj ε hε))
  simpa [reindex, LevelData.sub, hx] using hh

include hcap hcouple hcons harea hmap hlifts hhome hnear htree in
theorem InductionStep_of (hmeas : S48.NearMeasurable) : S48.InductionStep := by
  intro Ω _ _ T hT d hd ε hε
  by_contra h
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop (show ∃ᶠ k in atTop,
    ¬ P191.CoupledUpTo ε (finiteLaw k) T.law (Near T (d + 1) ε) from Filter.not_eventually.mp h)
  obtain ⟨i, hi, Q, hQ, hgood⟩ := step_sequence hcap hcouple hcons harea hmap hlifts hhome hnear htree
    T hT d hd k hk.tendsto_atTop
  obtain ⟨n, hn⟩ := (coupledUpTo_of_sequence hmeas hT hQ hε
    (hgood.mono fun z hz => hz ε hε)).exists
  exact hbad (i n) hn

#print axioms InductionStep_of
end CriticalFK.P492
