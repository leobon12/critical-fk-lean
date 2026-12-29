import CriticalFK.P31HalfLevy

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Measure JumpSpace} {μ : Measure ℝ} [SigmaFinite μ]

lemma poisson_readout_indep (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {X : ℝ≥0 → Ω → ℝ} {F : ℝ≥0 → Measure JumpSpace → ℝ}
    (hF : ∀ t, Measurable (F t))
    (hinc : ∀ s t, s ≤ t → ∀ᵐ ω ∂P,
      F (t - s) ((N ω).restrict (Ioc s t ×ˢ univ)) = X t ω - X s ω) :
    HasIndepIncrements X P := by
  intro k t ht
  let S : Fin k → Set JumpSpace := fun i => Ioc (t i.castSucc) (t i.succ) ×ˢ univ
  have hSm : ∀ i, MeasurableSet (S i) := fun i => measurableSet_Ioc.prod .univ
  have hd : Pairwise (Function.onFun Disjoint S) := by
    have key : ∀ i j : Fin k, i < j → Disjoint (S i) (S j) := fun i j hij => by
      refine disjoint_left.mpr fun x hi hj => ?_
      have h1 : t i.succ ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hij)
      exact (hi.1.2.trans h1).not_gt hj.1.1
    intro i j hij
    rcases hij.lt_or_gt with h | h
    exacts [key i j h, (key j i h).symm]
  have hi := MoT.POIA.iIndepFun_restrict hN hm.aemeasurable hSm hd
  refine (hi.comp (fun i => F (t i.succ - t i.castSucc)) (fun i => hF _)).congr fun i => ?_
  exact hinc _ _ (ht (Fin.castSucc_lt_succ (i := i)).le)

lemma poisson_readout_stat (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P)
    (hm : Measurable N) {F : Measure JumpSpace → ℝ≥0 → ℝ}
    (hF : ∀ t, Measurable fun ν => F ν t)
    (hinc : ∀ s t, s ≤ t → ∀ᵐ ω ∂P,
      F (MoT.Pf.S27_F1.shiftM s (N ω)) (t - s) = F (N ω) t - F (N ω) s)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IdentDistrib (fun ω => F (N ω) t - F (N ω) s)
      (fun ω => F (N ω) (t - s)) P P := by
  have h := poisson_time_shift hN s
  have hm' := (MoT.Pf.S27_F1.measurable_shiftM s).comp hm
  have hi := (MoT.POIA.identDistrib h hN hm'.aemeasurable hm.aemeasurable).comp (hF (t - s))
  exact IdentDistrib.trans (IdentDistrib.of_ae_eq
    ((hF _).comp hm').aemeasurable (hinc s t hst)).symm hi

end CriticalFK.P31
