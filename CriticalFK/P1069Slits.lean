import CriticalFK.P202Dirichlet
import CriticalFK.P209Loops
import CriticalFK.P209Sphere
import CriticalFK.P204Windows
import IGBlueprint.Lib.N30_1ArcSphereChart

/-! P1069: the plane is covered by two Greenian windows, each of which contains the complement of a given
simple loop: the complements of two disjoint arcs of the loop. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl restrictDist restrictDist_apply)
namespace CriticalFK.P1069
open S10

/-- The complement of the trace in the plane. -/
def offWall (W : Wall) : Window :=
  ⟨(pt ⁻¹' W.loop.trace)ᶜ, ((P209.isClosed_trace W.loop).preimage OnePoint.continuous_coe).isOpen_compl⟩

/-- The complement of a simple planar arc is admissible. -/
theorem slit_admissible {w : ℝ → ℂ} (hw : ContinuousOn w (Icc 0 1)) (hi : InjOn w (Icc 0 1)) :
    ∃ U : Window, (U : Set ℂ) = (w '' Icc 0 1)ᶜ ∧ ZBAdmissible U := by
  have hc : IsCompact (w '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hw
  refine ⟨⟨(w '' Icc 0 1)ᶜ, hc.isClosed.isOpen_compl⟩, rfl, ?_⟩
  have hV : IsRegion (pt '' (w '' Icc 0 1))ᶜ :=
    ⟨(hc.image OnePoint.continuous_coe).isClosed.isOpen_compl, Lib.N30_1ArcSphereChart.isConnected_sphere_compl_arc hw hi⟩
  have hVc : IsConnected ((pt '' (w '' Icc 0 1))ᶜ)ᶜ := by
    rw [compl_compl]
    exact ((isConnected_Icc zero_le_one).image w hw).image pt OnePoint.continuous_coe.continuousOn
  have hn : (((pt '' (w '' Icc 0 1))ᶜ)ᶜ).Nontrivial := by
    rw [compl_compl]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨_, ⟨_, ⟨0, h0, rfl⟩, rfl⟩, _, ⟨_, ⟨1, h1, rfl⟩, rfl⟩, fun h =>
      zero_ne_one (hi h0 h1 (OnePoint.coe_injective h))⟩
  obtain ⟨f, hf⟩ := P202.exists_uniformization hV hVc hn
  refine P202.admissible_of_uniformization hf ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, he⟩
    exact hz (OnePoint.coe_injective he ▸ hu)
  · rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz

/-- **Two slit windows cover the plane.** -/
theorem exists_two_slits {W : Wall} (hW : W.loop.IsSimple) (hp : pole ∉ W.loop.trace) :
    ∃ U₁ U₂ : Window, ZBAdmissible U₁ ∧ ZBAdmissible U₂ ∧ offWall W ≤ U₁ ∧ offWall W ≤ U₂ ∧
      points U₁ ∪ points U₂ = univ := by
  obtain ⟨η, hη, hinj⟩ := hW
  have ht : W.loop.trace = range η := by rw [← hη, ST3.trace_loopOf]
  have hfin : ∀ x, ∃ z : ℂ, pt z = η x := fun x => by
    have hx : η x ≠ pole := fun h => hp (ht ▸ ⟨x, h⟩)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx
    exact ⟨z, hz⟩
  choose g hg using hfin
  have hgc : Continuous g := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (show (OnePoint.some ∘ g : _ → Sph) = η from funext hg) ▸ η.continuous
  have hgi : Function.Injective g := fun x y h => hinj (by rw [← hg, ← hg, h])
  let e (c t : ℝ) : ST3.LoopCircle := ((c + t / 4 : ℝ) : AddCircle (1 : ℝ))
  have hec : ∀ c, Continuous (e c) := fun c =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add (continuous_id.div_const 4))
  have hei : ∀ c d : ℝ, c ∈ Icc (0 : ℝ) (1 / 2) → d ∈ Icc (0 : ℝ) (1 / 2) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      e c s = e d t → c + s / 4 = d + t / 4 := by
    intro c d hc hd s hs t ht' h
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have h1 : c + s / 4 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hc.1, hs.1], by linarith [hc.2, hs.2]⟩
    have h2 : d + t / 4 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hd.1, ht'.1], by linarith [hd.2, ht'.2]⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).1 h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have h1 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hinjc : ∀ c ∈ Icc (0 : ℝ) (1 / 2), InjOn (fun t => g (e c t)) (Icc 0 1) := fun c hc s hs t ht' h => by
    have := hei c c hc hc s hs t ht' (hgi h)
    linarith
  obtain ⟨U₁, e1, a1⟩ := slit_admissible (hgc.comp (hec 0)).continuousOn (hinjc 0 h0)
  obtain ⟨U₂, e2, a2⟩ := slit_admissible (hgc.comp (hec (1 / 2))).continuousOn (hinjc (1 / 2) h1)
  have hsub : ∀ c (U : Window), (U : Set ℂ) = ((fun t => g (e c t)) '' Icc 0 1)ᶜ → offWall W ≤ U := by
    intro c U hU z hz
    show z ∈ (U : Set ℂ)
    rw [hU]
    rintro ⟨t, -, rfl⟩
    exact hz (by show pt _ ∈ W.loop.trace; rw [hg, ht]; exact mem_range_self _)
  refine ⟨U₁, U₂, a1, a2, hsub 0 U₁ e1, hsub (1 / 2) U₂ e2, eq_univ_of_forall fun z => ?_⟩
  by_contra hz
  have hz1 : z ∉ (U₁ : Set ℂ) := fun h => hz (Or.inl h)
  have hz2 : z ∉ (U₂ : Set ℂ) := fun h => hz (Or.inr h)
  rw [e1, notMem_compl_iff] at hz1
  rw [e2, notMem_compl_iff] at hz2
  obtain ⟨s, hs, h3⟩ := hz1
  obtain ⟨t, ht', h4⟩ := hz2
  have := hei 0 (1 / 2) h0 h1 s hs t ht' (hgi (h3.trans h4.symm))
  linarith [hs.2, ht'.1]

/-- Two fields which agree in two windows agree on the tests supported in the union. -/
theorem cover_eq {U V : Window} {h k : PlaneField} (hU : restrictField U h = restrictField U k)
    (hV : restrictField V h = restrictField V k) (φ : PlaneTest)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points U ∪ points V) : h φ = k φ := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ) \ points V) := φ.hasCompactSupport.isCompact.diff V.isOpen
  have hKU : tsupport (φ : ℂ → ℝ) \ points V ⊆ points U := fun z hz => (hφ hz.1).resolve_right hz.2
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK U.isOpen hKU
  obtain ⟨χ, -, hχ⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn hL hLU
  let α : Test U := InteractingSLE.Sobolev.mulTest χ φ.contDiff
  have hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => φ z * (1 - χ z) := φ.contDiff.mul (contDiff_const.sub χ.contDiff)
  have hbs : tsupport (fun z => φ z * (1 - χ z)) ⊆ points V := by
    intro z hz
    by_contra hzV
    have hzφ : z ∈ tsupport (φ : ℂ → ℝ) := tsupport_mul_subset_left hz
    have h1 : ∀ᶠ y in 𝓝 z, φ y * (1 - χ y) = 0 := by
      filter_upwards [isOpen_interior.mem_nhds (hKL ⟨hzφ, hzV⟩)] with y hy
      have : χ y = 1 := hχ (interior_subset hy)
      rw [this]; ring
    exact (notMem_tsupport_iff_eventuallyEq.2 h1) hz
  let β : Test V := ⟨fun z => φ z * (1 - χ z), hb, φ.hasCompactSupport.mul_right, hbs⟩
  have hs : φ = testIncl U ⊤ α + testIncl V ⊤ β := TestFunction.ext fun z => by
    show φ z = testIncl U ⊤ α z + testIncl V ⊤ β z
    rw [coe_testIncl le_top, coe_testIncl le_top]
    show φ z = χ z * φ z + φ z * (1 - χ z)
    ring
  have h1 : h (testIncl U ⊤ α) = k (testIncl U ⊤ α) := by
    have := congrArg (fun T : Fld U => T α) hU
    simpa only [Lib.N25_2.restrictField_eq le_top, restrictDist_apply] using this
  have h2 : h (testIncl V ⊤ β) = k (testIncl V ⊤ β) := by
    have := congrArg (fun T : Fld V => T β) hV
    simpa only [Lib.N25_2.restrictField_eq le_top, restrictDist_apply] using this
  rw [hs, map_add, map_add, h1, h2]

#print axioms exists_two_slits
#print axioms cover_eq
end CriticalFK.P1069
