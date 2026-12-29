import CriticalFK.P2009Level
import CriticalFK.P266Uniform
import CriticalFK.P1817Conf
import IGBlueprint.Lib.N79_1RingUnique

/-! P2009: a conformal uniformization read on the triangles: holomorphic inside each of them (`inner`), the sides go to a thin set (`thin_sides`);
and maps known piece by piece are put together (`patch`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real
namespace CriticalFK.P2009
open ST1 P266
open F01 (SidePairing edge IsInterior omega triangleCoord)

variable {n : ℕ+} {σ : Rotation n}

/-- The coordinate of a point of a triangle, for the two orientations. -/
def kap (b : Bool) (p : ST1.Triangle) : ℂ := triangleCoord (toF b p)

/-- The open triangle in the plane. -/
def Del : Set ℂ := range F01.interiorCoord

theorem kap_mem {b : Bool} {p : ST1.Triangle} (h : ∀ i, 0 < barycentric p i) : kap b p ∈ Del := ⟨⟨toF b p, (interior_iff b p).2 h⟩, rfl⟩

theorem isOpen_Del : IsOpen Del := F01.interiorCoord_openEmbedding.isOpen_range

theorem Del_kap (b : Bool) {w : ℂ} (hw : w ∈ Del) : ∃ p : ST1.Triangle, (∀ i, 0 < barycentric p i) ∧ kap b p = w := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := hw
  refine ⟨ofF b p, (interior_iff b _).1 (by rwa [toF_ofF]), ?_⟩
  unfold kap; rw [toF_ofF]; rfl

theorem kap_inj (b : Bool) : Function.Injective (kap b) := fun p q h => by
  have := F01.triangleCoord_injective h
  rw [← ofF_toF b p, this, ofF_toF]

/-- Change of orientation. -/
theorem kap_not (b : Bool) (p : ST1.Triangle) : kap (!b) p = omega * star (kap b p) := by
  have h2 : omega * star omega = 1 := by
    have := Complex.mul_conj omega
    rw [Complex.normSq_eq_norm_sq, F01.norm_omega] at this
    simpa using this
  have key : ∀ q : F01.Triangle, triangleCoord (flipT q) = omega * star (triangleCoord q) := fun q => by
    change (q.val.2 : ℂ) + (q.val.1 : ℂ) * omega = omega * star ((q.val.1 : ℂ) + (q.val.2 : ℂ) * omega)
    simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal] at h2 ⊢
    linear_combination -(q.val.2 : ℂ) * h2
  unfold kap
  rw [toF_not, key]

theorem kap_turn (p : ST1.Triangle) : kap false (P1817.turn p) = star omega * star (kap false p) + omega := by
  change (p.val.1 : ℂ) + ((1 - p.val.1 - p.val.2 : ℝ) : ℂ) * omega = star omega * star ((p.val.1 : ℂ) + (p.val.2 : ℂ) * omega) + omega
  have h1 : star omega = 1 - omega := by
    apply Complex.ext
    · simp [F01.omega_re]; norm_num
    · simp [F01.omega_im]
  simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal] at h1 ⊢
  rw [h1]
  push_cast
  linear_combination -(p.val.2 : ℂ) * F01.omega_sq

/-- Two coordinates of one triangle differ by a similarity, which may exchange the orientation. -/
def Sim (f : ℂ → ℂ) : Prop := ∃ α β : ℂ, (∀ w, f w = α * w + β) ∨ ∀ w, f w = α * star w + β

theorem Sim.comp {f g : ℂ → ℂ} (hf : Sim f) (hg : Sim g) : Sim (f ∘ g) := by
  obtain ⟨α, β, hf⟩ := hf
  obtain ⟨γ, δ, hg⟩ := hg
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact ⟨α * γ, α * δ + β, .inl fun w => by rw [Function.comp, hf, hg]; ring⟩
  · exact ⟨α * γ, α * δ + β, .inr fun w => by rw [Function.comp, hf, hg]; ring⟩
  · exact ⟨α * star γ, α * star δ + β, .inr fun w => by rw [Function.comp, hf, hg, star_add, star_mul']; ring⟩
  · exact ⟨α * star γ, α * star δ + β, .inl fun w => by rw [Function.comp, hf, hg, star_add, star_mul', star_star]; ring⟩

theorem kap_sim (b b' : Bool) : ∃ f, Sim f ∧ ∀ p, kap b' p = f (kap b p) := by
  by_cases h : b' = b
  · exact ⟨id, ⟨1, 0, .inl fun w => by simp⟩, fun p => by rw [h]; rfl⟩
  · have : b' = !b := by cases b <;> cases b' <;> simp_all
    exact ⟨fun w => omega * star w, ⟨omega, 0, .inr fun w => by simp⟩, fun p => by rw [this, kap_not]⟩

theorem kap_turn_sim (b b' : Bool) : ∃ f, Sim f ∧ ∀ p, kap b' (P1817.turn p) = f (kap b p) := by
  obtain ⟨f, hf, h1⟩ := kap_sim false b'
  obtain ⟨g, hg, h2⟩ := kap_sim b false
  exact ⟨f ∘ (fun w => star omega * star w + omega) ∘ g, hf.comp (Sim.comp ⟨_, _, .inr fun _ => rfl⟩ hg), fun p => by
    rw [h1, kap_turn, h2]; rfl⟩

section Unif
variable {φ : FlagSphere σ → Sphere} (hφ : IsConformalUniformization σ φ)
include hφ

theorem sph : Nonempty ((pairing σ).Space ≃ₜ IGBlueprint.Sph) := by
  obtain ⟨⟨h, -⟩, -⟩ := hφ
  exact ⟨(flagIso σ).symm.trans h⟩

theorem unif_chart (d : OpenPartialHomeomorph (pairing σ).Space ℂ) (hd : (pairing σ).IsFlatChart d) :
    ContinuousOn (fun w => φ ((flagIso σ).symm (d.symm w))) d.target ∧ ∀ b, ∀ w ∈ d.target, φ ((flagIso σ).symm (d.symm w)) ∈ sphereChartDomain b →
      DifferentiableAt ℂ (fun w => sphereCoordinate b (φ ((flagIso σ).symm (d.symm w)))) w := by
  obtain ⟨S⟩ := sph hφ
  have h := hφ.2 (holomorphicConformal S d (hd.holomorphic _ S))
  have ht : (holomorphicConformal S d (hd.holomorphic _ S)).chart.target = d.target := by
    simp [holomorphicConformal]
  rw [ht] at h
  exact ⟨h.1, fun b w hw hb => h.2 b w hw hb⟩

/-- Inside a triangle. -/
theorem inner (t : Flag n) : ∃ A : ℂ → Sphere, ContinuousOn A Del ∧ (∀ b, ∀ w ∈ Del, A w ∈ sphereChartDomain b →
    DifferentiableAt ℂ (fun w => sphereCoordinate b (A w)) w) ∧ ∀ p, (∀ i, 0 < barycentric p i) → A (kap t.2 p) = φ (flagInclusion σ t p) := by
  have h := unif_chart hφ _ ((pairing σ).interiorChart_flat (idx t))
  rw [(pairing σ).interiorChart_target] at h
  refine ⟨_, h.1, h.2, fun p hp => ?_⟩
  have hin := (interior_iff t.2 p).2 hp
  have h1 := ((pairing σ).interiorChart (idx t)).left_inv ((pairing σ).face_mem_interiorChart (idx t) hin)
  rw [(pairing σ).interiorChart_apply _ hin] at h1
  change φ ((flagIso σ).symm (((pairing σ).interiorChart (idx t)).symm (triangleCoord (toF t.2 p)))) = _
  rw [h1, ← flagIso_apply, Homeomorph.symm_apply_apply]

/-- The sides of the triangles. -/
def rimPts (σ : Rotation n) : Set (FlagSphere σ) := {x | ∃ t p, (¬ ∀ i, 0 < barycentric p i) ∧ x = flagInclusion σ t p}

omit hφ in
theorem coord_out {b : Bool} {y : Sphere} (h : y ∉ sphereChartDomain b) : sphereCoordinate b y = 0 := by
  induction y using OnePoint.rec with
  | infty => cases b <;> rfl
  | coe w =>
    cases b
    · exact absurd (show (w : Sphere) ≠ sphereInfinity from OnePoint.coe_ne_infty w) h
    · have : (w : Sphere) = sphereZero := by simpa [sphereChartDomain] using h
      have hw : w = 0 := OnePoint.coe_injective this
      subst hw
      change (0:ℂ)⁻¹ = 0
      exact inv_zero

theorem thin_sides (b : Bool) : Thin (sphereCoordinate b '' (φ '' rimPts σ)) := by
  obtain ⟨S⟩ := sph hφ
  let P := pairing σ
  let γ : Fin (cnt n) × Fin 3 → ℝ → ℂ := fun s x => sphereCoordinate b (φ ((flagIso σ).symm ((P.edgeChart S s).symm (x : ℂ))))
  let I : Fin (cnt n) × Fin 3 → Set ℝ := fun s => {x | (0 < x ∧ x < 1) ∧ φ ((flagIso σ).symm ((P.edgeChart S s).symm (x : ℂ))) ∈ sphereChartDomain b}
  let C : Set ℂ := insert 0 (range fun s : (Fin (cnt n) × Fin 3) => sphereCoordinate b (φ ((flagIso σ).symm (P.face s.1 (F01.corner s.2)))))
  have hC : Thin C := .of_countable ((countable_range _).insert _)
  have hγ : Thin (⋃ s, γ s '' I s) := .iUnion fun s => thin_curve fun x hx => by
    have hx1 : (x : ℂ) ∈ (P.edgeChart S s).target := by rw [P.edgeChart_target]; exact F01.diamond_real.2 hx.1
    have h1 := (unif_chart hφ _ (P.edgeChart_flat S s)).2 b _ hx1 hx.2
    exact (h1.restrictScalars ℝ).comp x Complex.ofRealCLM.differentiableAt
  refine (hC.union hγ).mono ?_
  rintro _ ⟨_, ⟨_, ⟨t, p, hp, rfl⟩, rfl⟩, rfl⟩
  have hin : ¬ IsInterior (toF t.2 p) := fun h => hp ((interior_iff t.2 p).1 h)
  obtain ⟨j, x, hx⟩ := F01.exists_edge_of_not_interior hin
  have e1 : flagInclusion σ t p = (flagIso σ).symm (P.face (idx t) (edge j x)) := by
    rw [← hx, ← flagIso_apply, Homeomorph.symm_apply_apply]
  by_cases hc : F01.IsCorner (edge j x)
  · obtain ⟨k, hk⟩ := hc
    left; right
    exact ⟨(idx t, k), by rw [e1, hk]⟩
  by_cases hd : φ (flagInclusion σ t p) ∈ sphereChartDomain b
  · right
    rw [mem_iUnion]
    have ht := (F01.edge_isCorner_iff j x).not.mp hc
    have hx01 : 0 < x.val ∧ x.val < 1 := ⟨lt_of_le_of_ne x.property.1 (Ne.symm (fun h => ht (Or.inl h))), lt_of_le_of_ne x.property.2 (fun h => ht (Or.inr h))⟩
    have hs := (F01.sideSector_edge_iff j x).mpr hx01
    obtain ⟨h1, h2⟩ := P.edgeChart_face_left S (idx t, j) _ hs
    have h3 := (P.edgeChart S (idx t, j)).left_inv h1
    rw [h2, F01.triangleCoord_sideReparam_edge] at h3
    have e2 : (flagIso σ).symm ((P.edgeChart S (idx t, j)).symm (x.val : ℂ)) = flagInclusion σ t p := by rw [h3, e1]
    refine ⟨(idx t, j), x.val, ⟨hx01, ?_⟩, ?_⟩
    · rw [e2]; exact hd
    · change sphereCoordinate b (φ _) = _; rw [e2]
  · left; left
    exact coord_out hd
end Unif

/-- Pieces of a map, put together. -/
theorem patch' {ι : Type*} {D : ι → Set ℂ} {a b : ι → ℂ → ℂ} (hD : ∀ i, IsOpen (D i)) (ha : ∀ i, DifferentiableOn ℂ (a i) (D i))
    (hai : ∀ i, InjOn (a i) (D i)) (hb : ∀ i, DifferentiableOn ℂ (b i) (D i) ∨ DifferentiableOn ℂ (bar (b i)) (D i))
    (h : ∀ i j, ∀ x ∈ D i, ∀ y ∈ D j, a i x = a j y ↔ b i x = b j y) : ∃ (G : ℂ → ℂ) (U U' : Set ℂ), IsOpen U ∧ DifferentiableOn ℂ G U ∧
      IsOpen U' ∧ DifferentiableOn ℂ (bar G) U' ∧ InjOn G (U ∪ U') ∧ (∀ i, ∀ x ∈ D i, a i x ∈ U ∪ U' ∧ G (a i x) = b i x) ∧ ∀ w ∈ U ∪ U', ∃ i, ∃ x ∈ D i, a i x = w := by
  classical
  let G : ℂ → ℂ := fun z => if hz : ∃ i x, x ∈ D i ∧ a i x = z then b hz.choose hz.choose_spec.choose else 0
  have hG : ∀ i, ∀ x ∈ D i, G (a i x) = b i x := fun i x hx => by
    have hz : ∃ j y, y ∈ D j ∧ a j y = a i x := ⟨i, x, hx, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left hz]
    exact (h _ _ _ hz.choose_spec.choose_spec.1 _ hx).1 hz.choose_spec.choose_spec.2
  have ho : ∀ i, IsOpen (a i '' D i) := fun i => IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn (hD i) (ha i) (hai i) (hD i) Subset.rfl
  have hi := fun i => IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn (hD i) (ha i) (hai i)
  have near : ∀ i, ∀ w ∈ a i '' D i, G w = b i (Function.invFunOn (a i) (D i) w) := fun i w hw => by
    have h1 := Function.invFunOn_mem hw
    have h2 := Function.invFunOn_eq hw
    rw [← hG i _ h1, h2]
  have hm : ∀ w ∈ (⋃ i : {i // DifferentiableOn ℂ (b i) (D i)}, a i '' D i) ∪ ⋃ i : {i // DifferentiableOn ℂ (bar (b i)) (D i)}, a i '' D i,
      ∃ i, ∃ x ∈ D i, a i x = w := by
    rintro w (hw | hw) <;> obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hw <;> exact ⟨i, x, hx, rfl⟩
  refine ⟨G, ⋃ i : {i // DifferentiableOn ℂ (b i) (D i)}, a i '' D i, ⋃ i : {i // DifferentiableOn ℂ (bar (b i)) (D i)}, a i '' D i,
    isOpen_iUnion fun i => ho i, ?_, isOpen_iUnion fun i => ho i, ?_, ?_, fun i x hx => ⟨?_, hG i x hx⟩, hm⟩
  · intro w hw
    obtain ⟨⟨i, h1⟩, hw⟩ := mem_iUnion.1 hw
    have h2 := (h1.comp (hi i) fun w hw => Function.invFunOn_mem hw).differentiableAt ((ho i).mem_nhds hw)
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(ho i).mem_nhds hw] with z hz using near i z hz
  · intro w hw
    obtain ⟨⟨i, h1⟩, hw⟩ := mem_iUnion.1 hw
    have h2 := (h1.comp (hi i) fun w hw => Function.invFunOn_mem hw).differentiableAt ((ho i).mem_nhds hw)
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(ho i).mem_nhds hw] with z hz using congrArg star (near i z hz)
  · intro w hw w' hw' he
    obtain ⟨i, x, hx, rfl⟩ := hm w hw
    obtain ⟨j, y, hy, rfl⟩ := hm w' hw'
    rw [hG i x hx, hG j y hy] at he
    exact (h i j x hx y hy).2 he
  · rcases hb i with h1 | h1
    · exact .inl (mem_iUnion.2 ⟨⟨i, h1⟩, mem_image_of_mem _ hx⟩)
    · exact .inr (mem_iUnion.2 ⟨⟨i, h1⟩, mem_image_of_mem _ hx⟩)

end CriticalFK.P2009
#print axioms CriticalFK.P2009.inner
#print axioms CriticalFK.P2009.thin_sides
#print axioms CriticalFK.P2009.patch'
