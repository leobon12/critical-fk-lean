import CriticalFK.P1349TraceCore
import CriticalFK.P1207Half
import CriticalFK.P1150Stable

/-! P1349: the characters inside a cell are moved by a generator, and traces are pulled back. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1349
open S10 P206 P1018 P1183 P1206 P1065 P1207 IGBlueprint.Lib

/-- The converse of `P1206.trace_push`. -/
theorem trace_pull (g : Generator) {h k : PlaneField} (he : Ext g h k) {f : SphereMap}
    {V : Region} (hf : Extended f disc (g.homeo '' V)) {c : ℝ}
    (hc : AngularTrace k f c) : AngularTrace h (g.homeo.symm ∘ f) c := by
  have hF := P1198.ext_back g hf
  intro θ ψ hψ
  refine (hc θ ψ hψ).congr' ?_
  filter_upwards [P1085.transportedSleeve_formula hf θ hψ,
    P1085.transportedSleeve_formula hF θ hψ, sleeve_off hf 0 θ hψ,
    sleeve_off hF (q0 g) θ hψ] with n h1 h2 h3 h4
  let σ := transportedSleeve ⊤ f θ n ψ
  let χ : Test PP := ⟨σ, σ.contDiff, σ.hasCompactSupport, fun z hz =>
    mem_PP.2 fun h => h3 (h ▸ hz)⟩
  have e1 : up χ = σ := by ext z; rw [up_apply]; rfl
  have e2 : transportedSleeve ⊤ (g.homeo.symm ∘ f) θ n ψ = psh g χ := by
    refine psh_unique g χ _ (image_eq_zero_of_notMem_tsupport h4) fun z hz0 => ?_
    change _ = (transportedSleeve ⊤ f θ n ψ) z
    rw [h1, h2]
    dsimp only
    rw [P205.image_disc hf, P205.image_disc hF]
    have hiff : pt (g.backCoord z) ∈ V ↔ pt z ∈ g.homeo '' V := by
      rw [← P1198.symm_pt g hz0, g.homeo.image_eq_preimage_symm]; rfl
    by_cases hzV : pt z ∈ g.homeo '' V
    · obtain ⟨e1, e2⟩ := P1198.coord_back g hf hz0 hzV
      rw [ite_eq_left hzV, ite_eq_left (hiff.2 hzV), e1, e2, norm_mul]
      ring
    · rw [ite_eq_right hzV, ite_eq_right fun h => hzV (hiff.1 h), zero_mul]
  rw [e2, ← he.1, e1]

theorem trace_pull' (g : Generator) {h k : PlaneField} (he : Ext g h k) {f : SphereMap}
    {V : Region} (hf : Extended f disc V) {c : ℝ}
    (hc : AngularTrace k (g.homeo ∘ f) c) : AngularTrace h f c := by
  have h1 := trace_pull g he (P1198.ext_push g hf) hc
  have e : g.homeo.symm ∘ (g.homeo ∘ f) = f := funext fun x => g.homeo.symm_apply_apply _
  rwa [e] at h1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsFiniteMeasure P] {W : Ω → S10.Wall} {k k' : Ω → PlaneField} {s : Side}

/-- As `InnerChar`, for tests which avoid the origin. -/
def InnerChar₀ (P : Measure Ω) (W : Ω → S10.Wall) (k : Ω → PlaneField) (s : Side) : Prop :=
  ∀ E : Set S10.Wall, MeasurableSet E → ∀ φ : PlaneTest, (0 : ℂ) ∉ tsupport φ →
    (∀ V ∈ E, tsupport φ ⊆ points (sideWindow V s)) →
      (∫ ω in W ⁻¹' E, cis (k ω φ) ∂P) = ∫ ω in W ⁻¹' E,
        charGaussian ((W ω).datum s * mass φ) (greenCov (points (sideWindow (W ω) s)) φ φ) ∂P

theorem mem_side_map (g : Generator) {V : S10.Wall} (hV : V.Valid) {z : ℂ} (hz : z ≠ 0) :
    z ∈ points (sideWindow (mapWall g.homeo V) s) ↔ g.backCoord z ∈ points (sideWindow V s) := by
  rw [P206.points_side, P206.points_side, mem_preimage, mem_preimage, side_mapWall' g hV,
    g.homeo.image_eq_preimage_symm, mem_preimage, P1198.symm_pt g hz]

/-- The Green form of the moved side on a test away from the origin. -/
theorem green_side_map (g : Generator) {V : S10.Wall} (hV : V.Valid) (χ : Test PP) :
    greenCov (points (sideWindow (mapWall g.homeo V) s)) χ χ =
      greenCov (points (sideWindow V s)) (psh g χ) (psh g χ) := by
  rw [← green_mv]
  have h0 : (0 : ℂ) ∉ tsupport χ := fun h => mem_PP.1 (χ.tsupport_subset h) rfl
  refine (Lib.N21_2.greenCov_remove_point (sideWindow (mapWall g.homeo V) s).isOpen 0 χ χ h0 h0).trans
    (Eq.trans ?_ (Lib.N21_2.greenCov_remove_point (mvW g (sideWindow V s)).isOpen 0 χ χ h0 h0).symm)
  congr 1
  ext z
  refine and_congr_left fun hz => ?_
  have hz0 : z ≠ 0 := hz
  exact (mem_side_map g hV hz0).trans (mem_mvW_ne hz0).symm

omit [IsFiniteMeasure P] in
/-- **One generator.** -/
theorem inner_step (g : Generator) (hW : Measurable W) (hv : ∀ᵐ ω ∂P, (W ω).Valid)
    (hx : ∀ᵐ ω ∂P, Ext g (k ω) (k' ω)) (hc : InnerChar P W k s) :
    InnerChar₀ P (fun ω => mapWall g.homeo (W ω)) k' s := by
  intro E hE φ h0 hφ
  let χ : Test PP := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz => mem_PP.2 fun h => h0 (h ▸ hz)⟩
  have e1 : up χ = φ := by ext z; rw [up_apply]; rfl
  have hmW := P1063.measurable_mapWall g.homeo
  let A : Set S10.Wall := {V | tsupport (psh g χ) ⊆ points (sideWindow V s)}
  have hA : MeasurableSet A :=
    P206.measurableSet_side (psh g χ).hasCompactSupport.isCompact s
  have hEm : MeasurableSet (mapWall g.homeo ⁻¹' E) := hmW hE
  have hset : (fun ω => mapWall g.homeo (W ω)) ⁻¹' E =ᵐ[P] W ⁻¹' (mapWall g.homeo ⁻¹' E ∩ A) := by
    filter_upwards [hv] with ω hω
    refine propext ⟨fun h => ⟨h, fun w hw => ?_⟩, fun h => h.1⟩
    obtain ⟨z, hz, rfl⟩ := psh_tsupp g χ hw
    have hz0 : z ≠ 0 := mem_PP.1 (χ.tsupport_subset hz)
    exact (mem_side_map g hω hz0).1 (hφ _ h hz)
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset]
  have h1 := hc _ (hEm.inter hA) (psh g χ) fun V hV => hV.2
  have hm : MeasurableSet (W ⁻¹' (mapWall g.homeo ⁻¹' E ∩ A)) := hW (hEm.inter hA)
  refine Eq.trans (setIntegral_congr_ae hm ?_) (h1.trans (setIntegral_congr_ae hm ?_))
  · filter_upwards [hx] with ω hω _
    rw [← hω.1, e1]
  · filter_upwards [hv] with ω hω _
    rw [mass_psh, e1, ← green_side_map g hω χ]
    rfl

omit [IsFiniteMeasure P] in
/-- Cells which avoid the origin. -/
theorem inner_avoid (h : ∀ᵐ ω ∂P, pt 0 ∉ (W ω).side s)
    (hc : InnerChar₀ P W k s) : InnerChar P W k s := by
  intro E hE φ hφ
  let A : Set S10.Wall := {V | pt 0 ∈ V.side s}ᶜ
  have hA : MeasurableSet A := (P209.measurableSet_side 0 s).compl
  have hset : W ⁻¹' E =ᵐ[P] W ⁻¹' (E ∩ A) := by
    filter_upwards [h] with ω hω
    exact propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset]
  rcases (E ∩ A).eq_empty_or_nonempty with h0 | ⟨V, hV⟩
  · rw [h0]; simp
  · refine hc _ (hE.inter hA) φ (fun hz => hV.2 ?_) fun X hX => hφ X hX.1
    have := hφ V hV.1 hz
    rwa [P206.points_side] at this

/-- **The origin is filled in**, in bounded cells. -/
theorem inner_fill (hW : Measurable W) (hk : Measurable k)
    (hb : ∀ᵐ ω ∂P, Bornology.IsBounded (points (sideWindow (W ω) s)))
    (hx : ∀ᵐ ω ∂P, ∀ φ : PlaneTest, Tendsto (fun n => k ω (up (cut n φ))) atTop (𝓝 (k ω φ)))
    (hc : InnerChar₀ P W k s) : InnerChar P W k s := by
  intro E hE φ hφ
  have hs : ∀ n, tsupport (up (cut n φ) : PlaneTest) ⊆ tsupport φ := fun n => by
    rw [coe_up]; exact cut_supp n φ
  have h0 : ∀ n, (0 : ℂ) ∉ tsupport (up (cut n φ) : PlaneTest) := fun n h => by
    rw [coe_up] at h
    exact mem_PP.1 ((cut n φ).tsupport_subset h) rfl
  have key := fun n => hc E hE (up (cut n φ)) (h0 n) fun V hV => (hs n).trans (hφ V hV)
  have l1 : Tendsto (fun n => ∫ ω in W ⁻¹' E, cis (k ω (up (cut n φ))) ∂P) atTop
      (𝓝 (∫ ω in W ⁻¹' E, cis (k ω φ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((P1206.meas_cis _).comp hk).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => (Lib.N27_1Fin.norm_cis_one _).le) ?_
    filter_upwards [ae_restrict_of_ae hx] with ω hω
    exact (Lib.N27_1Fin.cis_cont.tendsto _).comp (hω φ)
  have lm : Tendsto (fun n => mass (up (cut n φ) : PlaneTest)) atTop (𝓝 (mass φ)) := by
    have := lim_of_dom φ (g := fun _ => 1)
      (integrableOn_const φ.hasCompactSupport.isCompact.measure_lt_top.ne)
    simp only [one_mul] at this
    refine this.congr fun n => ?_
    unfold mass; rw [coe_up]
  have l2 : Tendsto (fun n => ∫ ω in W ⁻¹' E, charGaussian
      ((W ω).datum s * mass (up (cut n φ) : PlaneTest))
      (greenCov (points (sideWindow (W ω) s)) (up (cut n φ) : PlaneTest)
        (up (cut n φ) : PlaneTest)) ∂P) atTop
      (𝓝 (∫ ω in W ⁻¹' E, charGaussian ((W ω).datum s * mass φ)
        (greenCov (points (sideWindow (W ω) s)) φ φ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((measurable_side_character s _ _).comp hW).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_of_ae hb] with ω hω
      exact P202.norm_charGaussian_le _ (P1150.cov_nonneg hω _)
    · filter_upwards [ae_restrict_of_ae hb] with ω hω
      obtain ⟨R, hR⟩ := (hω.union φ.hasCompactSupport.isCompact.isBounded).subset_ball 0
      let U : Window := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_union_right.trans hR⟩
      have h1 := cov_cut_sub (U := U) Metric.isBounded_ball
        (show sideWindow (W ω) s ≤ U from subset_union_left.trans hR) φ'
      refine (P1206.cont_char.tendsto _).comp ((lm.const_mul _).prodMk_nhds ?_)
      refine h1.congr fun n => ?_
      rw [coe_up]; rfl
  exact tendsto_nhds_unique l1 (l2.congr fun n => (key n).symm)

end CriticalFK.P1349
