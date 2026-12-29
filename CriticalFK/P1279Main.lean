import CriticalFK.P1279Window
import CriticalFK.P1083Final

/-! P1279: **P1205.Gap3**. Freshness passes from the disks to the sphere by total variation. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205 Lib.N25_2

/-- Integrals over an event of finite mass, from the windows. -/
theorem glue {X : Type} {ℰ : MeasurableSpace X} [mX : MeasurableSpace X] {M : Measure X}
    (hE : ℰ ≤ mX) {T : ℕ → Set X} (hT : ∀ m, MeasurableSet[mX] (T m))
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hc : ∀ᵐ x ∂M, ∃ m, x ∈ T m) {f g : X → ℂ}
    (hf : Measurable[mX] f) (hg : Measurable[mX] g) (hf1 : ∀ᵐ x ∂M, ‖f x‖ ≤ 1)
    (hg1 : ∀ᵐ x ∂M, ‖g x‖ ≤ 1) (h : ∀ m, Same ℰ (M.restrict (T m)) f g) {E : Set X}
    (hEm : MeasurableSet[ℰ] E) (hfin : M E < ∞) : (∫ x in E, f x ∂M) = ∫ x in E, g x ∂M := by
  have hE' := hE E hEm
  refine P1084.integral_eq_of_partition M hfin (fun m => E ∩ T m)
    (fun m => hE'.inter (hT m)) (fun i j hij => ?_) (fun m => inter_subset_left) ?_
    (fun m => hf.aestronglyMeasurable) hg.aestronglyMeasurable (ae_restrict_of_ae hf1)
    (ae_restrict_of_ae hg1) fun m => ?_
  · exact (hd i j hij).mono inter_subset_right inter_subset_right
  · filter_upwards [hc] with x ⟨m, hm⟩
    exact propext ⟨fun hx => mem_iUnion.2 ⟨m, hx, hm⟩, fun hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact hj.1⟩
  · have h1 := h m E hEm
    rwa [Measure.restrict_restrict hE'] at h1

theorem measurable_rhsB (φ : PlaneTest) : Measurable fun x : PalmSample => gB φ x.2 :=
  (measurable_gB φ).comp measurable_snd

theorem measurable_rhsC (hF : S43.U6_1a) (φ : PlaneTest) :
    Measurable fun x : PalmSample => gC φ x.2 (lay x) := by
  have h1 : Measurable fun x : PalmSample => (x.2, lay x) :=
    measurable_snd.prodMk (measurable_lay hF)
  intro E hE
  exact h1 (measurable_gC φ hE)

/-- **The target.** -/
theorem Gap3_of : CriticalFK.P1205.Gap3 := by
  intro hF χ hχ hD Q hg hl
  obtain ⟨B, hB, hcov⟩ := P1083.Gap1_of hF false
  have hW (m : ℕ) : P1084.DiskWindow false (B m) := ⟨(hB m).1, (hB m).2.1, (hB m).2.2⟩
  let D : ℕ → Set S10.Wall := disjointed B
  have hDm (m : ℕ) : MeasurableSet (D m) := MeasurableSet.disjointed (fun m => (hB m).1) m
  have hDW (m : ℕ) : P1084.DiskWindow false (D m) := (hW m).mono (hDm m) (disjointed_subset B m)
  have hc : ∀ᵐ x ∂wallCampbell (Q : Measure WallSample), ∃ m, x.2 ∈ D m := by
    filter_upwards [sphere_geo hg] with x hx
    obtain ⟨m, hm⟩ := hcov x.2 hx.1 hx.2.1
    have : x.2 ∈ ⋃ m, D m := by
      rw [show (⋃ m, D m) = ⋃ m, B m from iUnion_disjointed]
      exact mem_iUnion.2 ⟨m, hm⟩
    exact mem_iUnion.1 this
  have hb : ∀ᵐ x ∂wallCampbell (Q : Measure WallSample),
      Bornology.IsBounded (points (inner x.2)) :=
    (sphere_geo hg).mono fun x hx => (boundedDisk_inner hx.1 hx.2.1).2
  have hw (m : ℕ) (φ : PlaneTest) := window_fresh hF hg hl (hDW m) hχ hD φ
  have mF (φ : PlaneTest) : Measurable fun x : PalmSample =>
      cis (inn χ (inner x.2) φ (sphereLift x)) :=
    Lib.N27_1Fin.cis_cont.measurable.comp
      (measurable_inn hχ (measurable_inner.comp measurable_snd) measurable_sphereLift φ)
  have hd (i j : ℕ) (hij : i ≠ j) :
      Disjoint (Prod.snd ⁻¹' D i : Set PalmSample) (Prod.snd ⁻¹' D j) :=
    (disjoint_disjointed B hij).preimage _
  have hT (m : ℕ) : MeasurableSet (Prod.snd ⁻¹' D m : Set PalmSample) := measurable_snd (hDm m)
  have hf1 (φ : PlaneTest) : ∀ᵐ x ∂wallCampbell (Q : Measure WallSample),
      ‖cis (inn χ (inner x.2) φ (sphereLift x))‖ ≤ 1 :=
    ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le
  have hgB (φ : PlaneTest) : ∀ᵐ x ∂wallCampbell (Q : Measure WallSample), ‖gB φ x.2‖ ≤ 1 :=
    hb.mono fun x hx => norm_gB hx φ
  have hgC (φ : PlaneTest) : ∀ᵐ x ∂wallCampbell (Q : Measure WallSample),
      ‖gC φ x.2 (lay x)‖ ≤ 1 := hb.mono fun x hx => norm_gC hx _ φ
  have w : ∃ T : ℕ → Set PalmSample, (∀ n, MeasurableSet[outRec χ] (T n) ∧
      wallCampbell (Q : Measure WallSample) (T n) < ∞) ∧
      ∀ᵐ x ∂wallCampbell (Q : Measure WallSample), ∃ n, x ∈ T n :=
    ⟨fun m => Prod.snd ⁻¹' D m, fun m =>
      ⟨wall_out (hDm m), P1084.sphereWindow_finite hF hg hl (hDW m)⟩, hc⟩
  have l (φ : PlaneTest) : ∀ᵐ x ∂wallCampbell (Q : Measure WallSample),
      Tendsto (fun k => sphereLift x (cutT φ (χ k (inner x.2)))) atTop
        (𝓝 (inn χ (inner x.2) φ (sphereLift x))) := by
    have h1 := ae_all_iff.2 fun m => (ae_restrict_iff' (hT m)).1 (hw m φ).1
    filter_upwards [h1, hc] with x hx ⟨m, hm⟩ using hx m hm
  have a (E : Set PalmSample) (hE : MeasurableSet[outRec χ] E)
      (hf : wallCampbell (Q : Measure WallSample) E < ∞) (φ : PlaneTest) :=
    glue (outRec_le hχ) hT hd hc (mF φ) (measurable_rhsB φ) (hf1 φ) (hgB φ)
      (fun m => (hw m φ).2.1) hE hf
  have b (E : Set PalmSample) (hE : MeasurableSet[layRec χ] E)
      (hf : wallCampbell (Q : Measure WallSample) E < ∞) (φ : PlaneTest) :=
    glue (layRec_le hF hχ) hT hd hc (mF φ) (measurable_rhsC hF φ) (hf1 φ) (hgC φ)
      (fun m => (hw m φ).2.2) hE hf
  exact ⟨w, l, a, b⟩

#print axioms Gap3_of

end CriticalFK.P1279
