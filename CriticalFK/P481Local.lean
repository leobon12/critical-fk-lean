import CriticalFK.P266Geometry

/-! P481: uniformizations with two prescribed points; their holomorphic reading inside of a flag. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P481
open ST1 P266

variable {n : ℕ+}

theorem flagSphere_infinite (M : PlanarMap n) : Infinite (FlagSphere M.val) := by
  obtain ⟨S⟩ := flagSphere_sphere M
  have : Infinite ST1.Sphere := Infinite.of_injective (OnePoint.some : ℂ → OnePoint ℂ) OnePoint.coe_injective
  exact Infinite.of_injective S.symm S.symm.injective

theorem exists_marks (M : PlanarMap n) {r v : FlagSphere M.val} (h : v ≠ r) :
    ∃ x : MarkTriple M.val, x.val 0 = v ∧ x.val 2 = r := by
  have := flagSphere_infinite M
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({v, r} : Finset (FlagSphere M.val))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  refine ⟨⟨![v, w, r], ?_⟩, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem exists_uniformizing (M : PlanarMap n) {r v : FlagSphere M.val} (h : v ≠ r) :
    ∃ f : FlagSphere M.val ≃ₜ ST1.Sphere, IsConformalUniformization M.val f ∧
      f v = OnePoint.some 0 ∧ f r = OnePoint.infty := by
  obtain ⟨x, h0, h2⟩ := exists_marks M h
  obtain ⟨f, hf⟩ := exists_normed M
  exact ⟨normed f x, (hf x).1.1, h0 ▸ (hf x).1.2 0, h2 ▸ (hf x).1.2 2⟩

theorem coordinate_inj {a b : ST1.Sphere} (ha : a ≠ sphereZero) (hb : b ≠ sphereZero)
    (h : sphereCoordinate true a = sphereCoordinate true b) : a = b := by
  have k : ∀ w : ℂ, (OnePoint.some w : ST1.Sphere) ≠ sphereZero → w ≠ 0 := fun w hw h => hw (by rw [h]; rfl)
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe w => exact (k w hb (inv_eq_zero.1 (h.symm : w⁻¹ = 0))).elim
  | coe z =>
    induction b using OnePoint.rec with
    | infty => exact (k z ha (inv_eq_zero.1 (h : z⁻¹ = 0))).elim
    | coe w => exact congrArg OnePoint.some (inv_injective (h : z⁻¹ = w⁻¹))

theorem flag_holomorphic (M : PlanarMap n) (f : FlagSphere M.val ≃ₜ ST1.Sphere)
    (hf : IsConformalUniformization M.val f) {t : ST1.Flag n} (ht : t.2 = false) {p : ST1.Triangle}
    (hp : ∀ i, 0 < barycentric p i) (h0 : f (flagInclusion M.val t p) ≠ sphereZero) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ φ : ℂ → ℂ, HasDerivAt φ d (triangleCoordinate p) ∧
      ∀ q, (∀ i, 0 < barycentric q i) →
        φ (triangleCoordinate q) = sphereCoordinate true (f (flagInclusion M.val t q)) := by
  obtain ⟨S⟩ := flagSphere_sphere M
  let S' : (pairing M.val).Space ≃ₜ IGBlueprint.Sph := (flagIso M.val).symm.trans S
  let c := holomorphicConformal S' _ (flat_holomorphic S' (interiorFlat M.val t))
  have key : ∀ q, (∀ i, 0 < barycentric q i) → flagInclusion M.val t q ∈ c.chart.source ∧
      c.chart (flagInclusion M.val t q) = triangleCoordinate q := by
    intro q hq
    have hin := (interior_iff t.2 q).mpr hq
    have e : c.chart (flagInclusion M.val t q) = (interiorFlat M.val t).chart (flagInclusion M.val t q) := by
      change (interiorFlat M.val t).chart ((flagIso M.val).symm (flagIso M.val _)) = _
      rw [Homeomorph.symm_apply_apply]
    constructor
    · change (flagIso M.val).symm (flagIso M.val _) ∈ (interiorFlat M.val t).chart.source
      rw [Homeomorph.symm_apply_apply]
      exact (pairing M.val).face_mem_interiorChart (idx t) hin
    · rw [e]
      change (pairing M.val).interiorChart (idx t) ((pairing M.val).face (idx t) (toF t.2 q)) = _
      rw [(pairing M.val).interiorChart_apply (idx t) hin, coord_toF, ht]
      simp [turnA, orientedCoordinate, ht]
  have hinv : ∀ q, (∀ i, 0 < barycentric q i) → c.chart.symm (triangleCoordinate q) = flagInclusion M.val t q := by
    intro q hq
    rw [← (key q hq).2, c.chart.left_inv (key q hq).1]
  let U : Set ℂ := c.chart.target ∩ c.chart.symm ⁻¹' (f ⁻¹' {sphereZero}ᶜ)
  have hU : IsOpen U := c.chart.isOpen_inter_preimage_symm (isOpen_compl_singleton.preimage f.continuous)
  let φ : ℂ → ℂ := sphereCoordinate true ∘ (f ∘ c.chart.symm)
  have hd : DifferentiableOn ℂ φ U := fun z hz =>
    ((hf.2 c).2 true z hz.1 hz.2).differentiableWithinAt
  have hi : InjOn φ U := fun z hz w hw h =>
    c.chart.symm.injOn hz.1 hw.1 (f.injective (coordinate_inj hz.2 hw.2 h))
  have hpU : triangleCoordinate p ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [← (key p hp).2]; exact c.chart.map_source (key p hp).1
    · change f (c.chart.symm _) ≠ sphereZero
      rw [hinv p hp]; exact h0
  refine ⟨deriv φ (triangleCoordinate p), QuantumZipper.CA.deriv_ne_zero_of_injOn hU hd hi hpU, φ,
    (hd.differentiableAt (hU.mem_nhds hpU)).hasDerivAt, fun q hq => ?_⟩
  change sphereCoordinate true (f (c.chart.symm _)) = _
  rw [hinv q hq]

#print axioms flag_holomorphic
end CriticalFK.P481
