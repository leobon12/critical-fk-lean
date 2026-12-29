import CriticalFK.F10DiskAverage

/-! Bounded kernels can be integrated twice, with uniform stability. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

def doubleDiskAverage (K : ℝ → ℝ → ℝ) : ℝ :=
  diskAverage (fun u => diskAverage (K u))

theorem kernel_section_measurable {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) (u : ℝ) : Measurable (K u) :=
  hK.comp (measurable_const.prodMk measurable_id)

theorem doubleDiskAverage_integrable {K : ℝ → ℝ → ℝ} {M : ℝ}
    (hK : Measurable (Function.uncurry K))
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |K u v| ≤ M) :
    IntervalIntegrable (fun u => diskDensity u * diskAverage (K u)) volume 0 1 :=
  diskAverage_integrable (diskAverage_measurable hK)
    (fun u hu => diskAverage_abs_le (hM u hu))

theorem doubleDiskAverage_abs_le {K : ℝ → ℝ → ℝ} {M : ℝ}
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |K u v| ≤ M) :
    |doubleDiskAverage K| ≤ M :=
  diskAverage_abs_le (fun u hu => diskAverage_abs_le (hM u hu))

theorem doubleDiskAverage_congr {K L : ℝ → ℝ → ℝ}
    (h : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, K u v = L u v) :
    doubleDiskAverage K = doubleDiskAverage L :=
  diskAverage_congr (fun u hu => diskAverage_congr (h u hu))

theorem doubleDiskAverage_smul (c : ℝ) (K : ℝ → ℝ → ℝ) :
    doubleDiskAverage (fun u v => c * K u v) = c * doubleDiskAverage K := by
  simp [doubleDiskAverage, diskAverage_smul]

theorem doubleDiskAverage_sub {K L : ℝ → ℝ → ℝ} {M N : ℝ}
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |K u v| ≤ M)
    (hN : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |L u v| ≤ N) :
    doubleDiskAverage (fun u v => K u v - L u v) =
      doubleDiskAverage K - doubleDiskAverage L := by
  unfold doubleDiskAverage
  rw [← diskAverage_sub (doubleDiskAverage_integrable hK hM)
    (doubleDiskAverage_integrable hL hN)]
  apply diskAverage_congr
  intro u hu
  exact diskAverage_sub
    (diskAverage_integrable (kernel_section_measurable hK u) (hM u hu))
    (diskAverage_integrable (kernel_section_measurable hL u) (hN u hu))

theorem doubleDiskAverage_add {K L : ℝ → ℝ → ℝ} {M N : ℝ}
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |K u v| ≤ M)
    (hN : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |L u v| ≤ N) :
    doubleDiskAverage (fun u v => K u v + L u v) =
      doubleDiskAverage K + doubleDiskAverage L := by
  unfold doubleDiskAverage
  rw [← diskAverage_add (doubleDiskAverage_integrable hK hM)
    (doubleDiskAverage_integrable hL hN)]
  apply diskAverage_congr
  intro u hu
  exact diskAverage_add
    (diskAverage_integrable (kernel_section_measurable hK u) (hM u hu))
    (diskAverage_integrable (kernel_section_measurable hL u) (hN u hu))

theorem doubleDiskAverage_stability {K L : ℝ → ℝ → ℝ} {M N ε : ℝ}
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |K u v| ≤ M)
    (hN : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |L u v| ≤ N)
    (he : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |K u v - L u v| ≤ ε) :
    |doubleDiskAverage K - doubleDiskAverage L| ≤ ε := by
  rw [← doubleDiskAverage_sub hK hL hM hN]
  exact doubleDiskAverage_abs_le he

theorem doubleDiskAverage_sum {ι : Type*} (s : Finset ι) (K : ι → ℝ → ℝ → ℝ)
    (M : ι → ℝ) (hK : ∀ i ∈ s, Measurable (Function.uncurry (K i)))
    (hM : ∀ i ∈ s, ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1,
      |K i u v| ≤ M i) :
    doubleDiskAverage (fun u v => ∑ i ∈ s, K i u v) =
      ∑ i ∈ s, doubleDiskAverage (K i) := by
  unfold doubleDiskAverage
  rw [← diskAverage_sum s (fun i u => diskAverage (K i u))
    (fun i hi => doubleDiskAverage_integrable (hK i hi) (hM i hi))]
  apply diskAverage_congr
  intro u hu
  exact diskAverage_sum s (fun i => K i u) (fun i hi =>
    diskAverage_integrable (kernel_section_measurable (hK i hi) u) (hM i hi u hu))

theorem doubleDiskAverage_separable (f g : ℝ → ℝ) :
    doubleDiskAverage (fun u v => f u * g v) = diskAverage f * diskAverage g := by
  simp only [doubleDiskAverage, diskAverage_smul]
  rw [show (fun u => f u * diskAverage g) = (fun u => diskAverage g * f u) by
    funext u; ring, diskAverage_smul]
  ring

theorem doubleDiskAverage_sum_continuous {ι : Type*} (s : Finset ι)
    (K : ι → ℝ → ℝ → ℝ) (hK : ∀ i, Continuous (Function.uncurry (K i))) :
    doubleDiskAverage (fun u v => ∑ i ∈ s, K i u v) =
      ∑ i ∈ s, doubleDiskAverage (K i) := by
  have hb (i : ι) : ∃ M : ℝ, ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1,
      |K i u v| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hK i).continuousOn
    exact ⟨M, fun u hu v hv => by
      simpa only [Real.norm_eq_abs, Function.uncurry] using
        hM (u, v) ⟨⟨hu.1.le, hu.2⟩, ⟨hv.1.le, hv.2⟩⟩⟩
  choose M hM using hb
  exact doubleDiskAverage_sum s K M (fun i _ => (hK i).measurable) (fun i _ => hM i)

theorem loopKernel_bound_of_derivative {f d : ℝ → ℝ} {M : ℝ} (h0 : f 0 = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (d u) u)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, |d u| ≤ M) :
    ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1,
      |loopKernel f d u v| ≤ 2 * M := by
  have hpair (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
      (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : |f u - f v| ≤ M * |u - v| := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).differentiableAt)
      (fun t ht => by rw [(hd t ht).deriv, Real.norm_eq_abs]; exact hM t ht) hv hu
    simpa only [Real.norm_eq_abs] using h
  have hf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |f u| ≤ M * u := by
    simpa [h0, abs_of_nonneg hu.1] using hpair u hu 0 ⟨le_rfl, zero_le_one⟩
  intro u hu v hv
  simpa [loopKernel, loopSlope] using loopKernel_stability (f := f) (d := d)
    (g := fun _ => 0) (e := fun _ => 0) hu.1 hv.1
    (by simpa using hM u ⟨hu.1.le, hu.2⟩)
    (by simpa using hf u ⟨hu.1.le, hu.2⟩)
    (by simpa using hf v ⟨hv.1.le, hv.2⟩)
    (by simpa using hpair u ⟨hu.1.le, hu.2⟩ v ⟨hv.1.le, hv.2⟩)

end CriticalFK.F10
