import CriticalFK.P1748Prod
import CriticalFK.P545Local
import CriticalFK.P1433
import CriticalFK.P1451Law
import CriticalFK.P548Transfer

/-! P1873: kernels of the tests in compact sets, on the surface: products for two disjoint sets, and equality along two typical
changes of the field whose difference vanishes near the set. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1873
open I01 P545

abbrev Costs := ℕ → ℝ≥0∞ × ℝ≥0∞

/-- The tests in K, from the tests in a larger set. -/
def keep (K : Set ℂ) (v : Costs) : Costs := fun j => v (supportCoordinate K j)

theorem keep_measurable (K : Set ℂ) : Measurable (keep K) := by unfold keep; fun_prop

theorem keep_read {K L : Set ℂ} (h : K ⊆ L) (p : PassageProfiles) : keep K (readK L p) = readK K p := by
  funext j
  simp only [keep, readK, supportCoordinate_exact L _ ((P705.support_coordinate K j).trans h)]

section
variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ}

/-- Two typical changes A, B of the fields whose difference is smooth, constant near infinity and zero near K. -/
theorem ker_pair (c : Carrier x ξ i) (h26 : L7_26_actual) (h : P8_7_actual) (hS : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    [IsFiniteMeasure c.law] {K : Set ℂ} (hK : IsCompact K) {A B : Fields → Fields} (hA : Measurable A) (hB : Measurable B)
    (h1 : c.nu.map A ≪ c.nu) (h2 : c.nu.map B ≪ c.nu) {V : Window} (hKV : K ⊆ (V : Set ℂ)) {g : ℂ → ℝ}
    (hg : IsWeylChange V 0 g) (hAB : ∀ F, (A F).2 = (B F).2 ∧ (B F).1 = (A F).1 + regular ⊤ g) :
    ∀ᵐ F ∂c.nu, c.ker K (A F) = c.ker K (B F) := by
  have hi := fieldInputs hS hU
  have := c.nu_prob hi
  have hm : Measurable fun F : Fields => (A F,B F) := hA.prodMk hB
  have hscale := c.isSurface.1.1.1.2.1
  have hr : Tendsto (fun j => c.surface.primary.scale j / c.surface.primary.scale j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (div_self (hscale j).1.ne').symm
  have e1 : (c.nu.map fun F => (A F,B F)).map Prod.fst = c.nu.map A := by
    rw [Measure.map_map measurable_fst hm]; rfl
  have e2 : (c.nu.map fun F => (A F,B F)).map Prod.snd = c.nu.map B := by
    rw [Measure.map_map measurable_snd hm]; rfl
  obtain ⟨Q, q1, q2, q3, -, -, q4⟩ := h26 .free .free _ _ c.surface c.surface c.units 1 c.isSurface c.isSurface c.positive
    c.limits c.limits one_pos hr K V hK hKV (c.nu.map fun F => (A F,B F))
    ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance)
    (by rw [e1, ← c.nu_eq hi]; exact h1) (by rw [e2, ← c.nu_eq hi]; exact h2) (by
      have hG : MeasurableSet {p : Fields × Fields | p.1.2 = p.2.2 ∧ p.2.1 = p.1.1 + regular ⊤ g} :=
        (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd).inter
          (measurableSet_eq_fun measurable_snd.fst ((Lib.N25_2.measurable_add_fld _).comp measurable_fst.fst))
      exact ((ae_map_iff hm.aemeasurable hG).2 (ae_of_all _ hAB)).mono fun p hp =>
        ⟨hp.1, g, by simpa using hg, hp.2⟩)
  exact ae_of_ae_map hm.aemeasurable (c.ker_coupling h hi hK V q1 q2 q3 q4)

/-- The kernel given the fields, from the law of all profiles given the embedded input. -/
theorem ker_profile (c : Carrier x ξ i) (h : P8_7_actual) (hi : FieldInputMeasurable) [IsFiniteMeasure c.law]
    [IsFiniteMeasure c.surface.primary.law] {K : Set ℂ} (hK : IsCompact K) :
    ∀ᵐ s ∂c.law, c.ker K (c.fields s) = (P1603.profileKernel .marks c.surface c.units (surfaceInput c.surface s.1)).map
      fun v => costOf (restrictProfiles K v) := by
  have : IsFiniteMeasure (surfaceLaw .marks c.surface) := ‹IsFiniteMeasure c.law›
  have hX := (P589.SurfaceInputMeasurable_of .free _ c.surface c.isSurface).2
  obtain ⟨_, hfst, -, -⟩ := hi .free _ c.surface c.isSurface .marks (by decide)
  have hV : Measurable (surfaceProfiles .marks c.surface c.units) := (c.limits .marks).2.1
  have hR : Measurable fun v : SurfaceProfiles => costOf (restrictProfiles K v) :=
    costOf_measurable.comp (P704.restrictProfiles_measurable K)
  have h1 := c.free h hi hK costOf_measurable
  have h2 := P704.given_fieldInput hi c.isSurface (g := .marks) (by decide) (hR.comp hV)
  have h3 := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [show (surfaceLaw .marks c.surface).map Prod.fst = _ from hfst]; exact ae_of_ae_map hX (condDistrib_comp hX hV.aemeasurable hR))
  filter_upwards [h1, h2, h3] with s a b d
  rw [Kernel.map_apply _ hR] at d
  exact a.symm.trans (b.trans d)

/-- Given the fields, the tests in disjoint compact sets are independent. -/
theorem ker_prod (c : Carrier x ξ i) (hP : P1748.CompactProducts) (h : P8_7_actual) (hi : FieldInputMeasurable)
    [IsFiniteMeasure c.law] {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L) :
    ∀ᵐ F ∂c.nu, (c.ker (K ∪ L) F).map (fun v => (keep K v,keep L v)) = (c.ker K F).prod (c.ker L F) := by
  have := (P589.SurfaceInputMeasurable_of .free _ c.surface c.isSurface).1
  have hX := (P589.SurfaceInputMeasurable_of .free _ c.surface c.isSurface).2
  obtain ⟨_, hfst, -, -⟩ := hi .free _ c.surface c.isSurface .marks (by decide)
  have hk : Measurable fun v : Costs => (keep K v,keep L v) := (keep_measurable K).prodMk (keep_measurable L)
  have hR (M : Set ℂ) : Measurable fun v : SurfaceProfiles => costOf (restrictProfiles M v) :=
    costOf_measurable.comp (P704.restrictProfiles_measurable M)
  have hm : MeasurableSet {F | (c.ker (K ∪ L) F).map (fun v => (keep K v,keep L v)) = (c.ker K F).prod (c.ker L F)} := by
    have e : {F | (c.ker (K ∪ L) F).map (fun v => (keep K v,keep L v)) = (c.ker K F).prod (c.ker L F)} =
        {F | ((c.ker (K ∪ L)).map fun v => (keep K v,keep L v)) F = (c.ker K ×ₖ c.ker L) F} := by
      ext F; simp only [mem_ofPred_eq, Kernel.map_apply _ hk, Kernel.prod_apply]
    rw [e]
    exact P705.measurableSet_kernel_eq (Kernel.measurable _) (Kernel.measurable _)
  refine (ae_map_iff (c.fields_aem hi) hm).2 ?_
  let M : Fin 2 → Set ℂ := ![K,L]
  have hdM : Pairwise fun a b => Disjoint (M a) (M b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact hd | exact hd.symm
  have h0 := P1748.uniform_rect (P1603.profileKernel .marks c.surface c.units) (J := fun a => restrictProfiles (M a))
    (fun a => P704.restrictProfiles_measurable _) (hP _ c.surface c.units c.isSurface c.positive c.limits 2 M
      (fun a => by fin_cases a <;> assumption) hdM)
  have h1 : ∀ᵐ s ∂c.law, _ := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [show c.law.map Prod.fst = _ from hfst]; exact ae_of_ae_map hX h0)
  filter_upwards [h1, ker_profile c h hi hK, ker_profile c h hi hL, ker_profile c h hi (hK.union hL)] with s g1 g2 g3 g4
  set m := P1603.profileKernel .marks c.surface c.units (surfaceInput c.surface s.1)
  rw [g2, g3, g4, Measure.map_map hk (hR _)]
  have : IsProbabilityMeasure (m.map fun v => costOf (restrictProfiles K v)) :=
    (Measure.isProbabilityMeasure_map_iff (hR _).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (m.map fun v => costOf (restrictProfiles L v)) :=
    (Measure.isProbabilityMeasure_map_iff (hR _).aemeasurable).2 inferInstance
  have e : ((fun v => (keep K v,keep L v)) ∘ fun v : SurfaceProfiles => costOf (restrictProfiles (K ∪ L) v)) =
      fun v => (costOf (restrictProfiles K v),costOf (restrictProfiles L v)) := by
    funext v
    simp only [Function.comp, ← readK_passOf]
    rw [keep_read subset_union_left, keep_read subset_union_right]
  rw [e]
  refine (Measure.prod_eq fun S T hS hT => ?_).symm
  have g5 := g1 ![costOf ⁻¹' S,costOf ⁻¹' T] (fun a => by
    fin_cases a
    · exact costOf_measurable hS
    · exact costOf_measurable hT)
  rw [Measure.map_apply ((hR _).prodMk (hR _)) (hS.prod hT), Measure.map_apply (hR _) hS, Measure.map_apply (hR _) hT]
  rw [Fin.prod_univ_two] at g5
  refine Eq.trans ?_ g5
  congr 1
  ext v
  exact ⟨fun H a => by fin_cases a; exacts [H.1, H.2], fun H => ⟨H 0, H 1⟩⟩

end
end CriticalFK.P1873
