import CriticalFK.P31HalfMarks
import CriticalFK.P31JumpAlgebra
import CriticalFK.P31HalfUniform

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma half_nonpositive_null (κ r : ℝ) : halfMeasure κ r (Iic 0) = 0 := by
  rw [halfMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    Ioc_self, Measure.restrict_empty, lintegral_zero_measure]

theorem half_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 < κ) (hr0 : 0 < r) (hr2 : r < 2) :
    ∀ᵐ ω ∂P, (∀ s, 0 ≤ MoT.Lev.jump (halfLimit (halfMeasure κ r) (N ω)) s) ∧
      N ω = MoT.Lev.markMeasure
        (MoT.Lev.jumps (halfLimit (halfMeasure κ r) (N ω)))
        (MoT.Lev.jump (halfLimit (halfMeasure κ r) (N ω))) := by
  have hM : (MoT.Lev.leb.prod (halfMeasure κ r)) (univ ×ˢ Iic 0) = 0 := by
    rw [Measure.prod_prod, half_nonpositive_null, mul_zero]
  have hn := poisson_zero_on hN hm (MeasurableSet.univ.prod measurableSet_Iic) hM
  have hmarks := ae_all_iff.mpr (half_ae_marks hN hκ hr0)
  filter_upwards [hn, hmarks, half_uniform hN hm hκ.le hr0 hr2,
    half_good_ae hN hm hκ.le hr0, half_cadlag hN hm hκ.le hr0 hr2]
    with ω hneg hmarks hu hfin hcad
  choose J m hJ hrep using hmarks
  refine MoT.Pf.S27_F1.atoms_of hJ hrep hneg fun s => ?_
  refine (MoT.Pf.S27_F1.tendsto_jump (cadlag_halfTruncation _ hfin.1)
    hcad s (hu s)).congr fun n => ?_
  exact jump_halfTruncation _ hfin.1 hfin.2 n s

end CriticalFK.P31
