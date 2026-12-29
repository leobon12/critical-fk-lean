import CriticalFK.P842Construction
import CriticalFK.P192Push

/-! P842: the measure-theoretic assembly, separate from seed transport. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P842
open I01 S48 P657

def GoodSeeds (u : Seeds) : Prop := DenseSeeds u ∧ ∀ q, u q ∈ Ico (0 : ℝ) 1

theorem fanLaw_per (k : ℕ) : ∀ᵐ x ∂fanLaw k, x.1.1 = k := by
  have h : ∀ᵐ D ∂P480.crit k, D.1 = k := by
    rw [P480.crit, ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
    exact .of_forall fun _ => rfl
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem raw_law {k : ℕ} {w : Window} (h : RawFactorization k w) :
    ((fanLaw k).prod tapesLaw).map (rawTapes w) = tapesLaw := by
  have he := congrArg (fun μ => μ.map Prod.snd) h.2.2
  have hj : Measurable (fun v : FanInput × Tapes => (exposure w v.1,rawTapes w v)) :=
    (h.1.comp measurable_fst).prodMk h.2.1
  rw [Measure.map_map measurable_snd hj, Measure.map_snd_prod] at he
  simpa only [Function.comp_def, measure_univ, one_smul] using he

theorem tapes_good (h : ∀ᵐ u ∂seedsLaw, GoodSeeds u) :
    ∀ᵐ u ∂tapesLaw, ∀ i, GoodSeeds (u i) := by
  apply ae_all_iff.2
  intro i
  have he : tapesLaw.map (fun u => u i) = seedsLaw :=
    Measure.infinitePi_map_eval _ i
  rw [← he] at h
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

theorem coupling_of {k : ℕ} {w : Window} {win : Windows}
    (hm : Measurable (output w)) (hr : Measurable (rootRecord w))
    (hl : ((fanLaw k).prod tapesLaw).map (fun v =>
        (rootRecord w v.1,(output w v).2)) =
      ((fanLaw k).map (rootRecord w)).bind (fun q =>
        (Measure.infinitePi fun i => fanLaw (perimeterAt q i)).map (Prod.mk q)))
    (hs : ∀ᵐ v ∂(fanLaw k).prod tapesLaw, BranchSeedMatch win w (output w v)) :
    ∃ Q : Measure (FanInput × (ℕ → FanInput)),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst = fanLaw k ∧
      Q.map (fun v => (rootRecord w v.1,v.2)) =
        (Q.map fun v => rootRecord w v.1).bind (fun q =>
          (Measure.infinitePi fun i => fanLaw (perimeterAt q i)).map (Prod.mk q)) ∧
      ∀ᵐ v ∂Q, BranchSeedMatch win w v := by
  let Q := ((fanLaw k).prod tapesLaw).map (output w)
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hf : Q.map Prod.fst = fanLaw k := by
    dsimp only [Q]
    rw [Measure.map_map measurable_fst hm]
    change ((fanLaw k).prod tapesLaw).map Prod.fst = fanLaw k
    simp
  have hrec : Q.map (fun v => rootRecord w v.1) = (fanLaw k).map (rootRecord w) := by
    rw [← hf,Measure.map_map hr measurable_fst]
    rfl
  refine ⟨Q,hQ,hf,?_,?_⟩
  · rw [hrec]
    dsimp only [Q]
    have hj : Measurable (fun v : FanInput × (ℕ → FanInput) =>
        (rootRecord w v.1,v.2)) := (hr.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map hj hm]
    exact hl
  · exact P192.ae_map_push hm hs

end CriticalFK.P842

#print axioms CriticalFK.P842.coupling_of
#print axioms CriticalFK.P842.fanLaw_per
#print axioms CriticalFK.P842.raw_law
#print axioms CriticalFK.P842.tapes_good
