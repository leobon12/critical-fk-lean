import CriticalFK.P48MobiusConvergence
import CriticalFK.P48ChartBasics
import CriticalFK.P48MobiusMeasurable

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def normalizingCoeff (u v : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![u 2 * (u 1 * v 0 - u 0 * v 1), u 0 * (u 2 * v 1 - u 1 * v 2),
    v 2 * (u 1 * v 0 - u 0 * v 1), v 0 * (u 2 * v 1 - u 1 * v 2)]

theorem normalizingCoeff_spec {p : Fin 3 → Sphere} (hp : DistinctMarks p)
    (u v : Fin 3 → ℂ) (hne : ∀ i, u i ≠ 0 ∨ v i ≠ 0)
    (he : ∀ i, homogeneous (u i) (v i) = p i) :
    let c := normalizingCoeff u v
    c 0 * c 3 - c 1 * c 2 ≠ 0 ∧
      ∀ x, normalizingMap p x = fractional (c 0) (c 1) (c 2) (c 3) x := by
  have hc (i j : Fin 3) (hij : i ≠ j) : u i * v j - u j * v i ≠ 0 := by
    intro h
    apply hij
    apply hp
    rw [← he i, ← he j]
    exact (homogeneous_eq_iff (hne i) (hne j)).mpr (sub_eq_zero.mp h)
  have h10 := hc 1 0 (by decide)
  have h21 := hc 2 1 (by decide)
  have h20 := hc 2 0 (by decide)
  let c := normalizingCoeff u v
  have hd : c 0 * c 3 - c 1 * c 2 ≠ 0 := by
    have h : c 0 * c 3 - c 1 * c 2 =
        (u 1 * v 0 - u 0 * v 1) * (u 2 * v 1 - u 1 * v 2) *
          (u 2 * v 0 - u 0 * v 2) := by dsimp [c, normalizingCoeff]; ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero h10 h21) h20
  refine ⟨hd, normalizingMap_eq_fractional hp (c 0) (c 1) (c 2) (c 3) hd ?_⟩
  intro i
  fin_cases i
  · change fractional (c 0) (c 1) (c 2) (c 3) (standardMarks 0) = p 0
    have h0 : standardMarks 0 = homogeneous 0 1 := by simp [standardMarks, homogeneous, pt]
    rw [h0, fractional_homogeneous _ _ _ _ _ _ (Or.inr one_ne_zero)]
    simpa [c, normalizingCoeff, mul_comm] using
      (homogeneous_scale (u 0) (v 0) (u 2 * v 1 - u 1 * v 2) h21).trans (he 0)
  · change fractional (c 0) (c 1) (c 2) (c 3) (standardMarks 1) = p 1
    have h1 : standardMarks 1 = homogeneous 1 1 := by simp [standardMarks, homogeneous, pt]
    rw [h1, fractional_homogeneous _ _ _ _ _ _ (Or.inr one_ne_zero)]
    have hU : c 0 * 1 + c 1 * 1 = (u 2 * v 0 - u 0 * v 2) * u 1 := by
      dsimp [c, normalizingCoeff]; ring
    have hV : c 2 * 1 + c 3 * 1 = (u 2 * v 0 - u 0 * v 2) * v 1 := by
      dsimp [c, normalizingCoeff]; ring
    rw [hU, hV, homogeneous_scale _ _ _ h20, he]
  · change fractional (c 0) (c 1) (c 2) (c 3) (standardMarks 2) = p 2
    have h2 : standardMarks 2 = homogeneous 1 0 := by simp [standardMarks, homogeneous, pole]
    rw [h2, fractional_homogeneous _ _ _ _ _ _ (Or.inl one_ne_zero)]
    simpa [c, normalizingCoeff, mul_comm] using
      (homogeneous_scale (u 2) (v 2) (u 1 * v 0 - u 0 * v 1) h10).trans (he 2)

def normalizationCoefficients (I : Fin 3 → Bool) (p : Fin 3 → Sphere) : Fin 4 → ℂ :=
  normalizingCoeff (fun i => sphereLiftU (I i) (p i)) (fun i => sphereLiftV (I i) (p i))

theorem normalizationCoefficients_continuousAt (I : Fin 3 → Bool) {p : Fin 3 → Sphere}
    (hp : ∀ i, p i ≠ chartPole (I i)) : ContinuousAt (normalizationCoefficients I) p := by
  have hu (i : Fin 3) : ContinuousAt (fun p : Fin 3 → Sphere => sphereLiftU (I i) (p i)) p :=
    (sphereLiftU_continuousAt (I i) (hp i)).comp (f := fun p : Fin 3 → Sphere => p i)
      (continuous_apply i).continuousAt
  have hv (i : Fin 3) : ContinuousAt (fun p : Fin 3 → Sphere => sphereLiftV (I i) (p i)) p :=
    (sphereLiftV_continuousAt (I i) (hp i)).comp (f := fun p : Fin 3 → Sphere => p i)
      (continuous_apply i).continuousAt
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [normalizationCoefficients, normalizingCoeff]
  · exact (hu 2).mul (((hu 1).mul (hv 0)).sub ((hu 0).mul (hv 1)))
  · exact (hu 0).mul (((hu 2).mul (hv 1)).sub ((hu 1).mul (hv 2)))
  · exact (hv 2).mul (((hu 1).mul (hv 0)).sub ((hu 0).mul (hv 1)))
  · exact (hv 0).mul (((hu 2).mul (hv 1)).sub ((hu 1).mul (hv 2)))

theorem normalizationCoefficients_spec (I : Fin 3 → Bool) {p : Fin 3 → Sphere}
    (hp : DistinctMarks p) (hI : ∀ i, p i ≠ chartPole (I i)) :
    let c := normalizationCoefficients I p
    c 0 * c 3 - c 1 * c 2 ≠ 0 ∧
      ∀ x, normalizingMap p x = fractional (c 0) (c 1) (c 2) (c 3) x :=
  normalizingCoeff_spec hp _ _ (fun i => sphereLift_ne (I i) (p i))
    (fun i => sphereLift_eq (I i) (hI i))

theorem normalizingMap_smoothDiffeomorphismConvergence
    (p : ℕ → Fin 3 → Sphere) (q : Fin 3 → Sphere)
    (hp : ∀ n, DistinctMarks (p n)) (hq : DistinctMarks q) (ht : Tendsto p atTop (𝓝 q)) :
    SmoothDiffeomorphismConvergence (fun n => normalizingMap (p n)) (normalizingMap q) := by
  let I : Fin 3 → Bool := fun i => chartIndex (q i)
  have hI : ∀ i, q i ≠ chartPole (I i) := fun i => ne_chartPole_chartIndex (q i)
  have hn : ∀ᶠ n in atTop, ∀ i, p n i ≠ chartPole (I i) := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_pi_nhds.mp ht i) (isOpen_ne.mem_nhds (hI i))
  have hs := normalizationCoefficients_spec I hq hI
  apply mobius_diffeomorphism_convergence
    (hn.mono (fun n hn' => normalizationCoefficients_spec I (hp n) hn')) hs.1 hs.2
  exact (normalizationCoefficients_continuousAt I hI).tendsto.comp ht

end CriticalFK.P48
