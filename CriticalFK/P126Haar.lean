import CriticalFK.P126Group
import SmallGammaGeodesics.CC.Pullback

/-! The group of conformal automorphisms is locally compact; its Haar measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace CriticalFK.P126

variable {C : Set ℂ}

instance [LocallyCompactSpace C] : SecondCountableTopology (EndC C)ˣ := by
  have : SecondCountableTopology (EndC C)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

instance : T2Space (EndC C)ˣ := Units.isEmbedding_embedProduct.t2Space
instance [LocallyCompactSpace C] : SecondCountableTopology (Aut C) := IsInducing.subtypeVal.secondCountableTopology
instance : T2Space (Aut C) := IsEmbedding.subtypeVal.t2Space

theorem continuous_fn (z : C) : Continuous fun f : EndC C => f.fn z := continuous_eval_const (F := C(C, C)) z

theorem near_one [LocallyCompactSpace C] {K : Set C} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ f in 𝓝 (1 : EndC C), ∀ z ∈ K, dist (f.fn z) z ≤ δ := by
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto (id : C(C, C) → C(C, C)) (𝓝 (ContinuousMap.id C)) (𝓝 (ContinuousMap.id C))) K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ hδ] with f hf z hz
  have := hf z hz
  rw [dist_comm]; exact this.le

/-- The automorphisms which are close to the identity on `K`, with their inverses. -/
def nearId (K : Set C) (δ : ℝ) : Set (Aut C) :=
  {u | ∀ z ∈ K, dist (u.1.1.fn z) z ≤ δ ∧ dist ((u.1⁻¹).1.fn z) z ≤ δ}

theorem nearId_mem [LocallyCompactSpace C] {K : Set C} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : nearId K δ ∈ 𝓝 (1 : Aut C) := by
  have c1 : Continuous fun u : Aut C => u.1.1 := Units.continuous_val.comp continuous_subtype_val
  have c2 : Continuous fun u : Aut C => (u.1⁻¹).1 := Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)
  have h1 := c1.tendsto (1 : Aut C)
  have h2 := c2.tendsto (1 : Aut C)
  have e2 : (((1 : Aut C).1⁻¹).1 : EndC C) = 1 := by
    rw [show (1 : Aut C).1 = 1 from rfl, inv_one]; rfl
  rw [e2] at h2
  filter_upwards [h1.eventually (near_one hK hδ), h2.eventually (near_one hK hδ)] with u a1 a2 z hz using ⟨a1 z hz, a2 z hz⟩

theorem nearId_compact [LocallyCompactSpace C] (hC : IsOpen C) (hc : IsPreconnected C) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : Metric.closedBall z₀ r ⊆ C) : IsCompact (nearId ((↑) ⁻¹' Metric.closedBall z₀ r : Set C) (r / 4)) := by
  refine IsSeqCompact.isCompact fun u hu => ?_
  have e1 : ∀ n, ∀ z ∈ Metric.closedBall z₀ r, dist ((u n).1.1.ext z) z ≤ r / 4 := fun n z hz => by
    rw [EndC.ext_eq _ (hb hz)]; exact (hu n ⟨z, hb hz⟩ hz).1
  have e2 : ∀ n, ∀ z ∈ Metric.closedBall z₀ r, dist (((u n).1⁻¹).1.ext z) z ≤ r / 4 := fun n z hz => by
    rw [EndC.ext_eq _ (hb hz)]; exact (hu n ⟨z, hb hz⟩ hz).2
  obtain ⟨φ, f, hφ, hf, hfm, hfl⟩ := seq_lim (F := fun n => (u n).1.1.ext) hC hc (fun n => (u n).2.1)
    (fun n => inj_ext _) (fun n z hz => EndC.ext_mem _ hz) hr hb e1
  obtain ⟨φ', g, hφ', hg, hgm, hgl⟩ := seq_lim (F := fun n => ((u (φ n)).1⁻¹).1.ext) hC hc (fun n => (u (φ n)).2.2)
    (fun n => inj_ext _) (fun n z hz => EndC.ext_mem _ hz) hr hb fun n => e2 (φ n)
  obtain ⟨F, hF, hFd⟩ := tendsto_end (u := fun n => (u (φ (φ' n))).1.1) hC hf hfm
    (fun v hv x hx => by
      obtain ⟨t, ht, h⟩ := hfl v hv x hx
      exact ⟨t, ht, hφ'.tendsto_atTop.eventually h⟩)
  obtain ⟨G, hG, hGd⟩ := tendsto_end (u := fun n => ((u (φ (φ' n))).1⁻¹).1) hC hg hgm hgl
  have hFG : F * G = 1 := tendsto_nhds_unique (hF.mul hG) (by
    simp only [Units.mul_inv]; exact tendsto_const_nhds)
  have hGF : G * F = 1 := tendsto_nhds_unique (hG.mul hF) (by
    simp only [Units.inv_mul]; exact tendsto_const_nhds)
  let v : (EndC C)ˣ := ⟨F, G, hFG, hGF⟩
  refine ⟨⟨v, hFd, hGd⟩, fun z hz => ⟨?_, ?_⟩, φ ∘ φ', hφ.comp hφ', ?_⟩
  · exact le_of_tendsto ((((continuous_fn z).tendsto F).comp hF).dist tendsto_const_nhds)
      (Eventually.of_forall fun n => (hu _ z hz).1)
  · exact le_of_tendsto ((((continuous_fn z).tendsto G).comp hG).dist tendsto_const_nhds)
      (Eventually.of_forall fun n => (hu _ z hz).2)
  · refine tendsto_subtype_rng.2 (Units.isInducing_embedProduct.tendsto_nhds_iff.2 ?_)
    exact hF.prodMk_nhds ((MulOpposite.continuous_op.tendsto G).comp hG)

/-- An automorphism as an element of the group. -/
theorem exists_unit (hC : IsOpen C) {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a C) (hab : BijOn a C C) :
    ∃ v : Aut C, ∀ z ∈ C, v.1.1.ext z = a z := by
  have hψ : ∀ z ∈ C, Function.invFunOn a C (a z) = z := fun z hz => hab.injOn.leftInvOn_invFunOn hz
  have hψ' : ∀ z ∈ C, a (Function.invFunOn a C z) = z := fun z hz => hab.surjOn.rightInvOn_invFunOn hz
  have hψm : MapsTo (Function.invFunOn a C) C C := hab.surjOn.mapsTo_invFunOn
  have hψd : DifferentiableOn ℂ (Function.invFunOn a C) C := by
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv hC ha hab.injOn hψ
    rwa [hab.image_eq] at this
  let F : C(C, C) := ⟨fun z => ⟨a z, hab.mapsTo z.2⟩, (ha.continuousOn.domRestrict).subtype_mk _⟩
  let G : C(C, C) := ⟨fun z => ⟨Function.invFunOn a C z, hψm z.2⟩, (hψd.continuousOn.domRestrict).subtype_mk _⟩
  let v : (EndC C)ˣ := ⟨F, G, ContinuousMap.ext fun z => Subtype.ext (hψ' z z.2), ContinuousMap.ext fun z => Subtype.ext (hψ z z.2)⟩
  exact ⟨⟨v, ha.congr fun z hz => EndC.ext_eq (F : EndC C) hz, hψd.congr fun z hz => EndC.ext_eq (G : EndC C) hz⟩,
    fun z hz => EndC.ext_eq (F : EndC C) hz⟩

theorem ext_aut_mul (v u : Aut C) {z : ℂ} (hz : z ∈ C) : (v * u).1.1.ext z = v.1.1.ext (u.1.1.ext z) := EndC.ext_mul v.1.1 u.1.1 hz

/-- **A measure on the automorphisms.** For a connected open set `C` there is a nonzero sigma-finite
measure on a space of automorphisms of `C` whose null sets do not grow after composition with a given
automorphism. -/
theorem exists_aut (hC : IsOpen C) (hc : IsConnected C) :
    ∃ (S : Type) (_ : MeasurableSpace S) (κ : Measure S) (ev : S → ℂ → ℂ), SigmaFinite κ ∧ κ ≠ 0 ∧
      (∀ s, DifferentiableOn ℂ (ev s) C ∧ BijOn (ev s) C C) ∧ (∀ z, Measurable fun s => ev s z) ∧
      ∀ a : ℂ → ℂ, DifferentiableOn ℂ a C → BijOn a C C → ∃ T : S → S, (∀ s, EqOn (ev (T s)) (a ∘ ev s) C) ∧
        ∀ p : S → Prop, (∀ᵐ s ∂κ, p s) → ∀ᵐ s ∂κ, p (T s) := by
  have : LocallyCompactSpace C := hC.locallyCompactSpace
  obtain ⟨z₀, hz₀⟩ := hc.nonempty
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hC.mem_nhds hz₀)
  have hK : IsCompact ((↑) ⁻¹' Metric.closedBall z₀ r : Set C) :=
    IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hb) |>.2 (isCompact_closedBall _ _)
  have hL : LocallyCompactSpace (Aut C) :=
    (nearId_compact hC hc.isPreconnected hr hb).locallyCompactSpace_of_mem_nhds_of_group (nearId_mem hK (by positivity))
  let _ : MeasurableSpace (Aut C) := borel _
  have : BorelSpace (Aut C) := ⟨rfl⟩
  obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts (Aut C)) := inferInstance
  refine ⟨Aut C, inferInstance, Measure.haarMeasure K₀, fun u => u.1.1.ext, inferInstance,
    NeZero.ne _, fun u => ⟨u.2.1, fun z hz => EndC.ext_mem _ hz, inj_ext _, fun z hz =>
      ⟨_, EndC.ext_mem _ hz, ext_inv u.1 hz⟩⟩, fun z => ?_, fun a ha hab => ?_⟩
  · by_cases hz : z ∈ C
    · simp only [EndC.ext_eq _ hz]
      exact (continuous_subtype_val.comp ((continuous_fn ⟨z, hz⟩).comp (Units.continuous_val.comp continuous_subtype_val))).measurable
    · simp only [EndC.ext, hz, dite_false]; exact measurable_const
  · obtain ⟨v, hv⟩ := exists_unit hC ha hab
    have hq := (measurePreserving_mul_left (Measure.haarMeasure K₀) v).quasiMeasurePreserving
    exact ⟨fun u => v * u, fun u z hz => (ext_aut_mul v u hz).trans (hv _ (EndC.ext_mem _ hz)), fun p hp => hq.ae hp⟩

end CriticalFK.P126
