import CriticalFK.P1084Plan
import CriticalFK.P38BoundaryAlignment
import CriticalFK.P1085Extension

/-! P1167: a measurable reading of the height of a cell, strong enough to identify the
value of the sleeve trace in every chart at once. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1167
open S10 P38 P203 P1084 MoT.S05M2

/-- The mixed derivative of a real function on the plane. -/
def mixed (χ : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ χ w 1) z Complex.I

/-- One bound for all tests in the thin boxes at the edge of the half-plane. -/
def ThinBound (k : HField) : Prop :=
  ∀ N : ℕ, ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 0) ∧ ∀ (n : ℕ) (χ : Test hWin),
    (∀ z, χ z ≠ 0 → |z.re| ≤ N ∧ z.im ≤ N * sleeveWidth n) →
    ∀ M : ℝ, (∀ z, |mixed χ z| ≤ M) → |k χ| ≤ M * sleeveWidth n ^ 2 * y n

/-- The free field with zero boundary values has the uniform bound, on a Borel event. -/
def ThinRegular : Prop := ∃ G : Set HField, MeasurableSet G ∧
  (∀ᵐ k ∂gffLaw hWin (fun _ => 0), k ∈ G) ∧ ∀ k ∈ G, ThinBound k

/-- The bound in the canonical half-plane chart fixes one nontrivial sleeve limit in every
other chart. This is deterministic. -/
def ThinTrace : Prop := ∀ (U : Window), S43.BoundedDisk U → ∀ z ∈ points U,
  ∀ f : SphereMap, Extended f disc (onSphere U) → ∀ (h : PlaneField) (c : ℝ),
    ThinBound (fieldHeightEquiv hWin (-c)
      (pullAdd hWin (boundaryChart U z) (fun _ => 0) (restrictField U h))) →
    ∃ (θ : ℝ) (ψ : ℝ → ℝ), AngularTest ψ ∧ (∫ t, ψ t) ≠ 0 ∧
      Tendsto (fun n => h (transportedSleeve ⊤ f θ n ψ)) atTop (𝓝 (c * ∫ t, ψ t))

/-- The two readings of the height of a cell. -/
def Level (G : Set HField) (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  BoundaryHeight U c k ∧ ∀ n : ℕ, Disky U (S10.rationalPoint n) →
    fieldHeightEquiv hWin (-c)
      (pullAdd hWin (boundaryChart U (S10.rationalPoint n)) (fun _ => 0) k) ∈ G

theorem measurable_heightShift (U : Window) :
    Measurable fun p : ℝ × Fld U => fieldHeightEquiv U (-p.1) p.2 := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [fieldHeightEquiv_apply]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
    (measurable_fst.neg.mul_const _)

theorem measurableLocal_level {G : Set HField} (hG : MeasurableSet G) :
    MeasurableLocalProperty (Level G) := by
  intro V
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hn (n : ℕ) : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V ∧
      (Disky p.1 (S10.rationalPoint n) → fieldHeightEquiv hWin (-p.2.1)
        (pullAdd hWin (boundaryChart p.1 (S10.rationalPoint n)) (fun _ => 0)
          (restrictField p.1 p.2.2)) ∈ G)} := by
    let z := S10.rationalPoint n
    let E : Set (Window × ℝ × Fld V) := {p | p.1 ≤ V ∧ Disky p.1 z}
    have hE : MeasurableSet E := hle.inter ((measurable_fst.prodMk measurable_const) meas_disky)
    let F (p : E) : ChartDomain V z × Fld V := (⟨p.val.1, p.property⟩, p.val.2.2)
    have hF : Measurable F :=
      (measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd.snd
    have hB : MeasurableSet {p : E | fieldHeightEquiv hWin (-p.val.2.1)
        (pullAdd hWin (boundaryChart p.val.1 z) (fun _ => 0) p.val.2.2) ∈ G} :=
      ((measurable_heightShift hWin).comp (measurable_subtype_coe.snd.fst.prodMk
        ((measurable_boundaryChart_pull V z).comp hF))) hG
    convert hle.diff (hE.subtype_image hB.compl) using 1
    ext p
    constructor
    · rintro ⟨hp, ha⟩
      refine ⟨hp, ?_⟩
      rintro ⟨q, hq, he⟩
      subst p
      apply hq
      simp only [mem_ofPred_eq]
      rw [← boundaryChart_pull_restrict q.property.1 q.property.2]
      exact ha q.property.2
    · rintro ⟨hp, ha⟩
      refine ⟨hp, fun hd => ?_⟩
      rw [boundaryChart_pull_restrict hp hd]
      by_contra hb
      exact ha ⟨⟨p, hp, hd⟩, hb, rfl⟩
  have he : {p : Window × ℝ × Fld V | p.1 ≤ V ∧ Level G p.1 p.2.1 (restrictField p.1 p.2.2)} =
      {p | p.1 ≤ V ∧ BoundaryHeight p.1 p.2.1 (restrictField p.1 p.2.2)} ∩
      ⋂ n : ℕ, {p | p.1 ≤ V ∧ (Disky p.1 (S10.rationalPoint n) → fieldHeightEquiv hWin (-p.2.1)
        (pullAdd hWin (boundaryChart p.1 (S10.rationalPoint n)) (fun _ => 0)
          (restrictField p.1 p.2.2)) ∈ G)} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Level]
    exact ⟨fun hp => ⟨⟨hp.1, hp.2.1⟩, fun n => ⟨hp.1, hp.2.2 n⟩⟩,
      fun hp => ⟨hp.1.1, hp.1.2, fun n => (hp.2 n).2⟩⟩
  rw [he]
  exact (measurableLocal_boundaryHeight V).inter (MeasurableSet.iInter hn)

theorem ae_level {G : Set HField}
    (ha : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), k ∈ G)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), Level G U c k := by
  refine (ae_boundaryHeight hU c).and (ae_all_iff.2 fun n => ?_)
  by_cases hz : Disky U (S10.rationalPoint n)
  · have hf := boundaryChart_disk hU hz.1
    have he := gff_map_distPullback_const Lib.N7_1F.hWin_adm
      (P202.admissible_of_dirichlet (Or.inl hU)) hf c
    have hs := gff_map_fieldHeightEquiv Lib.N7_1F.hWin_adm c (-c)
    rw [add_neg_cancel] at hs
    rw [← hs] at ha
    have ha' := ae_of_ae_map (fieldHeightEquiv hWin (-c)).measurable.aemeasurable ha
    rw [← he] at ha'
    have hb := ae_of_ae_map (SupercriticalConformalCovariance.ZBConformal.measurable_distPullback hf).aemeasurable ha'
    filter_upwards [hb] with k hk _
    rwa [pullAdd_zero_eq_distPullback hf]
  · exact Filter.Eventually.of_forall fun _ hk => (hz hk).elim

theorem fieldHeightEquiv_add (U : Window) (a b : ℝ) (k : Fld U) :
    fieldHeightEquiv U a (fieldHeightEquiv U b k) = fieldHeightEquiv U (a + b) k := by
  apply Lib.N25_2.fld_ext
  intro φ
  simp only [fieldHeightEquiv_apply]
  ring

theorem Level.shift {G : Set HField} {U : Window} {c : ℝ} {k : Fld U} (h : Level G U c k)
    (d : ℝ) : Level G U (c + d) (fieldHeightEquiv U d k) := by
  refine ⟨h.1.shift, fun n hn => ?_⟩
  have hf := boundaryChart_conformal hn
  have hm : MapsTo (boundaryChart U (S10.rationalPoint n)) (points hWin) (points U) :=
    fun z hz => MoT.S05M2.cpt_sub _ _ (hf.2.mapsTo hz)
  have he : pullAdd hWin (boundaryChart U (S10.rationalPoint n)) (fun _ => 0)
      (fieldHeightEquiv U d k) = fieldHeightEquiv hWin d
        (pullAdd hWin (boundaryChart U (S10.rationalPoint n)) (fun _ => 0) k) :=
    Lib.N21_2.pullAdd_shift_window hf.1 hf.2.injOn hm continuousOn_const k d
  rw [he, fieldHeightEquiv_add, show -(c + d) + d = -c by ring]
  exact h.2 n hn

end CriticalFK.P1167
