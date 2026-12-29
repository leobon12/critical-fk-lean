import Mathlib.Topology.Instances.AddCircle.Real
import LQGMetric.Gaussian.FerniqueDZZ

noncomputable section
open Set LQGMetric.SupTail

namespace CriticalFK.P05

abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

def torusProjection (z : ℂ) : Torus := (z.re, z.im)

theorem fundamental_square_surjective (x : Torus) :
    ∃ z ∈ ferniqueBox 0 1, torusProjection z = x := by
  let a := AddCircle.equivIco (1 : ℝ) 0 x.1
  let b := AddCircle.equivIco (1 : ℝ) 0 x.2
  refine ⟨⟨a, b⟩, ?_, ?_⟩
  · have ha := a.2
    have hb := b.2
    simp only [ferniqueBox, Complex.mem_reProdIm, mem_Icc, Complex.zero_re,
      Complex.zero_im, zero_add]
    exact ⟨⟨ha.1, by simpa using ha.2.le⟩, ⟨hb.1, by simpa using hb.2.le⟩⟩
  · apply Prod.ext
    · exact AddCircle.coe_equivIco
    · exact AddCircle.coe_equivIco

end CriticalFK.P05
