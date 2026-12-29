import CriticalFK.F10FaceKernel
import CriticalFK.F10LoopAverage

/-! The face series for a difference of consecutive moments, under both integrals. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.F10

theorem faceSeriesKernel_average_hasSum (p : ℕ) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun n => diskAverage (faceSeriesKernel p n u))
      (diskAverage (fun v => u * criticalBase u ^ p / (u + v))) := by
  apply diskAverage_hasSum_of_dominated
    (B := fun n _ => faceMajorant n u) (b := fun _ => faceMajorantSum u)
  · intro n
    unfold faceSeriesKernel criticalBase
    fun_prop
  · intro n v hv
    exact faceSeriesKernel_bound p n hu hv
  · intro v _
    exact faceMajorant_hasSum hu
  · exact (diskDensity_continuous.intervalIntegrable 0 1).mul_const _
  · intro v hv
    exact faceSeriesKernel_hasSum p hu hv

theorem faceSeriesKernel_doubleAverage_hasSum (p : ℕ) :
    HasSum (fun n => doubleDiskAverage (faceSeriesKernel p n))
      (doubleDiskAverage (fun u v => u * criticalBase u ^ p / (u + v))) := by
  apply diskAverage_hasSum_of_dominated
    (B := faceMajorant) (b := faceMajorantSum)
  · intro n
    apply diskAverage_measurable
    unfold Function.uncurry faceSeriesKernel criticalBase
    fun_prop
  · intro n u hu
    exact diskAverage_abs_le (fun v hv => faceSeriesKernel_bound p n hu hv)
  · exact fun u hu => faceMajorant_hasSum hu
  · apply diskAverage_integrable (M := Real.pi / (4 - Real.pi))
    · unfold faceMajorantSum criticalBase
      fun_prop
    · exact fun u hu => faceMajorantSum_bound hu
  · exact fun u hu => faceSeriesKernel_average_hasSum p hu

end CriticalFK.F10
