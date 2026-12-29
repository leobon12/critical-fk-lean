import CriticalFK.P541Defs
import CriticalFK.P350Normal
import CriticalFK.P46PlanarCharts
import CriticalFK.P46CoordinateGroup

/-! P541: if every subsequence has a further one with an affine limit on the plane, then the charts converge
uniformly on the sphere to the prescribed normalization (end of p. 150). The point at infinity is recovered from
the uniform convergence of the inverse charts. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541

/-- An affine limit extends to a homeomorphism of the sphere, and the convergence is uniform there. -/
theorem uniform_of_affine {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {μ : ST2.Sphere ≃ₜ ST2.Sphere} {G : ℂ → ℂ}
    (h : PlaneLimit f μ G) {a b : ℂ} (ha : a ≠ 0) (hG : ∀ z, G z = a * z + b) :
    ∃ N : ST2.Sphere ≃ₜ ST2.Sphere, (∀ p, N p = ST2.fractional a b 0 1 p) ∧
      TendstoUniformly (fun n => f n) (N.trans μ.symm) atTop := by
  obtain ⟨N, hN⟩ := P10.exists_frac a b 0 1 (by simpa using ha)
  refine ⟨N, hN, ?_⟩
  obtain ⟨k, hk⟩ := h.inverse
  have hNz : ∀ z : ℂ, N (pt z) = pt (G z) := fun z => by
    rw [hN, P10.frac_pt, hG]; simp
  have h1 : ∀ z : ℂ, Tendsto (fun n => f n (pt z)) atTop (𝓝 ((N.trans μ.symm) (pt z))) := fun z => by
    have h2 := (h.unif {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have h3 := (μ.symm.continuous.tendsto _).comp h2
    simp only [Function.comp_def, Homeomorph.symm_apply_apply] at h3
    rw [Homeomorph.trans_apply, hNz]
    exact h3
  have h4 : ∀ z : ℂ, k ((N.trans μ.symm) (pt z)) = pt z := fun z => by
    have h5 := hk.tendsto_comp (k.continuous.continuousAt) (h1 z)
    simp only [Homeomorph.symm_apply_apply] at h5
    exact (tendsto_nhds_unique h5 tendsto_const_nhds)
  have h6 : ∀ p : ST2.Sphere, k ((N.trans μ.symm) p) = p := by
    have := (OnePoint.denseRange_coe (X := ℂ)).equalizer
      (k.continuous.comp (N.trans μ.symm).continuous) continuous_id (funext h4)
    exact fun p => congrFun this p
  have h7 : (k : ST2.Sphere → ST2.Sphere) = (N.trans μ.symm).symm := funext fun p => by
    have := h6 ((N.trans μ.symm).symm p)
    rwa [Homeomorph.apply_symm_apply] at this
  rw [h7] at hk
  simpa using P350.uniform_symm (H := (N.trans μ.symm).symm) hk

theorem mobius_of_affine {μ N : ST2.Sphere ≃ₜ ST2.Sphere} (hμ : ST2.IsMobius μ) {a b : ℂ} (ha : a ≠ 0)
    (hN : ∀ p, N p = ST2.fractional a b 0 1 p) : ST2.IsMobius (N.trans μ.symm).symm :=
  P46.isMobius_symm _ (P46.isMobius_trans _ _ (P46.isMobius_symm _ hμ) ⟨a, b, 0, 1, by simpa using ha, hN⟩)

theorem uniform_iff (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (g : ST2.Sphere ≃ₜ ST2.Sphere) :
    TendstoUniformly (fun n => f n) g atTop ↔
      Tendsto (fun n => (⟨f n, (f n).continuous⟩ : C(ST2.Sphere, ST2.Sphere))) atTop (𝓝 ⟨g, g.continuous⟩) := by
  constructor
  · intro h; exact ContinuousMap.tendsto_iff_tendstoUniformly.2 h
  · intro h; exact ContinuousMap.tendsto_iff_tendstoUniformly.1 h

/-- **All subsequences have one limit.** -/
theorem converge_of_affine {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {a : ℕ → Fin 3 → ST2.Sphere}
    {b : Fin 3 → ST2.Sphere} (hb : Function.Injective b)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) (hf : ∀ n i, f n (a n i) = ST2.standardMarks i)
    (hs : ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ μ G,
      PlaneLimit (fun n => f (r (s n))) μ G ∧ ∃ α β : ℂ, α ≠ 0 ∧ ∀ z, G z = α * z + β) :
    TendstoUniformly (fun n => f n) (S16.prescribedNormalization b) atTop := by
  rw [uniform_iff]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hn⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨s, hs', μ, G, hl, α, β, hα, hG⟩ := hs _ hn
  obtain ⟨N, hN, hu⟩ := uniform_of_affine hl hα hG
  refine ⟨φ ∘ s, ?_⟩
  have hmark : ∀ i, (N.trans μ.symm) (b i) = ST2.standardMarks i := fun i => by
    have h1 : Tendsto (fun n => a (ns (φ (s n))) i) atTop (𝓝 (b i)) :=
      (ha i).comp ((hn.comp hs').tendsto_atTop)
    have h2 := hu.tendsto_comp ((N.trans μ.symm).continuous.continuousAt) h1
    refine tendsto_nhds_unique h2 ?_
    simp only [Function.comp_apply, hf]
    exact tendsto_const_nhds
  have e : (N.trans μ.symm).symm = ST2.normalizingMap b :=
    ST2.normalizingMap_unique hb _ (mobius_of_affine hl.mobius hα hN) fun i => by
      rw [← hmark i, Homeomorph.symm_apply_apply]
  have e2 : N.trans μ.symm = S16.prescribedNormalization b := by
    rw [S16.prescribedNormalization, ← e, Homeomorph.symm_symm]
  rw [e2] at hu
  exact (uniform_iff (fun n => f (ns (φ (s n)))) _).1 hu

end CriticalFK.P541
