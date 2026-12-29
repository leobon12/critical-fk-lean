import CriticalFK.P1374Main
import CriticalFK.P1376Free
import CriticalFK.P660Fill
import CriticalFK.P1179Marks
import CriticalFK.P914Cells

/-! P1374: the premises of `P1179.Gap1` at almost every pair of fans give `Base` and `Net`. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1374
open S48 S07 I01 P1153 P1376

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
  {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit}

/-- What is used of a pair of fans. -/
structure Tame (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) : Prop where
  typ : Typical Φ q
  onto : ∀ s, P660.Onto Φ (q.2 s)
  mesh : ∀ s, ∀ ε > 0, {a | ε ≤ Metric.diam (Φ.view (q.2 s) a '' closedBall 0 1)}.Finite

theorem tame_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] (hM : CriticalFK.S48.FanMesh) (h : IsFan Φ) :
    ∀ᵐ q ∂pairFanLaw Φ, Tame Φ q := by
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have side : ∀ {p : Z → Prop}, (∀ᵐ z ∂Φ.law, p z) → ∀ᵐ q ∂pairFanLaw Φ, ∀ s, p (q.2 s) :=
    fun {p} h => ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h)
  filter_upwards [typical_ae h, side (P660.onto_ae h), side (hM Ω Z T Φ h)] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The nodes of the limit are the nodes of the fan. -/
theorem node_of (h0 : Φ.start = none) (hq : Typical Φ q) (hS : P660.Seen Φ P x q e H L) {A v} (hv : L.tree A = .inr v) :
    ∃ n d, v = P661.nodeLim Φ n q.1 d (q.2 (P661.sideOf A).1) (P661.sideOf A).2 := by
  obtain ⟨n, d, h⟩ := P1379.node_eq h0 hS hq.pair (P661.sideOf A).1 (P661.sideOf A).2
  rw [P661.sideAddress_sideOf, hv] at h
  exact ⟨n, d, Sum.inr.inj h⟩

/-- **The deterministic premises.** (As `P1376.good_of`.) -/
theorem base_of (h0 : Φ.start = none) (hq : Typical Φ q) (hS : P660.Seen Φ P x q e H L)
    (hM : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) :
    Base (P660.oneData P x H L) () := by
  obtain ⟨-, -, -, m4, -⟩ := P1179.one_mesh_iff.1 hM
  have hS' := hS
  obtain ⟨-, hP, hr, -, hp, hn, hc⟩ := hS'
  have hl : ∀ s a, 0 < q.1 * Φ.size (q.2 s) a := fun s a =>
    mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  have hroot : L.perimeter [] = q.1 := by
    obtain ⟨n, d, h⟩ := P1379.node_eq h0 hS hq.pair false []
    change L.tree [] = _ at h
    simp only [PrimaryLimit.perimeter, PrimaryLimit.node, h]
    change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
    rw [P661.limPath_start, (hq.pair false).1.one, mul_one]
    change q.1 * 1 = _
    rw [mul_one]
  refine ⟨hP, hn, m4, ?_, ?_, ?_, ?_, ?_⟩
  · intro A v hv
    obtain ⟨n, d, rfl⟩ := node_of h0 hq hS hv
    exact ENNReal.ofReal_ne_top
  · change 0 < L.perimeter []
    rw [hroot]; exact hr
  · change Tendsto _ _ (𝓝 (L.perimeter []))
    rw [hroot]; exact P1178.blue_tendsto hp
  · unfold PrimaryRequests at hR
    change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _ at hR
    rw [ae_dirac_eq, eventually_pure] at hR
    exact fun A i h => requested (p := P660.oneData P x H L) (ω := ()) hn hR A i h
  · intro A v hv κ hκ τ
    obtain ⟨n, d, rfl⟩ := node_of h0 hq hS hv
    change _ ∧ _ ≠ (κ : ℝ) * L.perimeter []
    rw [hroot]
    set s := (P661.sideOf A).1
    set a := (P661.sideOf A).2
    have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
    change |G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) τ| ≠ κ ∧
      |G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) τ| ≠ κ * q.1
    rcases P1311.jump_scaled ((hq.pair s).1.regular a) (hl s a) τ with h | ⟨k, h⟩
    · rw [h, abs_zero]
      exact ⟨hκ'.ne, (mul_pos hκ' hr).ne⟩
    · rw [h, mul_assoc]
      refine ⟨hq.long s κ hκ a k, fun h3 => hq.unit s κ hκ a k ?_⟩
      rw [mul_comm (κ : ℝ)] at h3
      exact mul_left_cancel₀ hr.ne' h3

/-- **Jump times are dense** before the end of the path. -/
theorem dense_jumps (h0 : Φ.start = none) (hq : Typical Φ q) (hS : P660.Seen Φ P x q e H L) {A v} (hv : L.tree A = .inr v)
    {u τ : ℝ≥0} (hu : u < τ) (hτ : (τ : ℝ) ≤ (life v).toReal) : ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0 := by
  obtain ⟨n, d, rfl⟩ := node_of h0 hq hS hv
  set s := (P661.sideOf A).1
  set a := (P661.sideOf A).2
  have hreg := (hq.pair s).1.regular a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hS.2.2.1 (P660.size_pos (hq.pair s).2.1 a [])
  set l := q.1 * Φ.size (q.2 s) a
  have hlife : (life (P661.nodeLim Φ n q.1 d (q.2 s) a)).toReal = l * (Φ.path (q.2 s) a).1.toReal :=
    ENNReal.toReal_ofReal (mul_nonneg hL.le ENNReal.toReal_nonneg)
  rw [hlife] at hτ
  change ∃ σ ∈ Ioo u τ, G (P661.limPath (Φ.path (q.2 s) a) l) σ ≠ 0
  have hc : 0 < Real.toNNReal l⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hcL : Real.toNNReal l⁻¹ * Real.toNNReal l = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  obtain ⟨τ', h1, h2⟩ := exists_between hu
  have ht : ((Real.toNNReal l⁻¹ * τ' : ℝ≥0) : ℝ≥0∞) < (Φ.path (q.2 s) a).1 := by
    rw [← ENNReal.coe_toNNReal hreg.2.1.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL]
    exact (NNReal.coe_lt_coe.2 h2).trans_le hτ
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := P472.jumps_dense (hq.clock s a) .left (mul_lt_mul_of_pos_left h1 hc) ht
  have hw : Real.toNNReal l⁻¹ * (Real.toNNReal l * w) = w := by rw [← mul_assoc, hcL, one_mul]
  refine ⟨Real.toNNReal l * w, ⟨?_, ?_⟩, ?_⟩
  · rw [← hw] at h3; exact lt_of_mul_lt_mul_left h3 zero_le
  · rw [← hw] at h4; exact (lt_of_mul_lt_mul_left h4 zero_le).trans h2
  · obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 h5
    have h6 := P1379.jump_at hreg hL (τ := Real.toNNReal l * w) (b := .left) (n := k) (by rw [hw]; exact hk)
    refine abs_pos.1 ?_
    rw [h6]
    exact mul_pos hL (P660.jump_pos (by rw [hk]; rfl))

/-- A time outside of the exceptional set is no jump. -/
theorem quiet (h0 : Φ.start = none) (hq : Typical Φ q) (hS : P660.Seen Φ P x q e H L) {A v} (hv : L.tree A = .inr v)
    {τ : ℝ≥0} (hτ : (τ : ℝ) ∉ P1179.exceptionalTimes Φ q) : G (path v) τ = 0 := by
  obtain ⟨n, d, rfl⟩ := node_of h0 hq hS hv
  by_contra h
  set s := (P661.sideOf A).1
  set a := (P661.sideOf A).2
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hS.2.2.1 (P660.size_pos (hq.pair s).2.1 a [])
  obtain ⟨k, b, hk⟩ := P1379.jump_of_ne ((hq.pair s).1.regular a) h
  refine hτ (Or.inr (mem_iUnion₂.2 ⟨s, a, Or.inr ⟨k, ?_⟩⟩))
  simp only [P661.jumpTime, hk, Option.getD_some, NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.2 hL).le]
  rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

theorem ext_continuous (f : S08.SphereClosureMap) : ContinuousOn (S08.closureExtension f) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (closedBall (0:ℂ) 1).domRestrict (S08.closureExtension f) = f := by
    funext w
    simp [Set.domRestrict, S08.closureExtension, w.2]
  rw [this]
  exact f.continuous

theorem view_chart (hq : Typical Φ q) (s : Bool) (a b : List ℕ) : P485.Chart (Φ.viewFrom (q.2 s) b a) :=
  P654.viewFrom_chart Φ (q.2 s) (fun a i => P485.map_chart ((hq.pair s).2.1 a).1
    (((hq.pair s).2.1 a).1.2.2.2.2.2.2.2.2.1 _ (((hq.pair s).2.1 a).2.2 i))) b a

/-- **Every point of a limit cell is approached by the finite cells**: near it there is a small cell of a descendant. -/
theorem cell_dense (hq : Tame Φ q) (hS : P660.Seen Φ P x q e H L) (s : Bool) (l : List ℕ) {w} (hw : w ∈ L.cell (sideAddress s l))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ z ∈ finitePrimaryCell (P660.oneData P x H L) () j (sideAddress s l), dist z w < ε := by
  have hc := hS.2.2.2.2.2.2
  rw [hc] at hw
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hw
  have hv := view_chart hq.typ s l []
  have hF : ContinuousOn (fun y => S08.closureExtension (e s) (Φ.view (q.2 s) l y)) (closedBall 0 1) :=
    (ext_continuous (e s)).comp hv.cont hv.closed
  set F := fun y => S08.closureExtension (e s) (Φ.view (q.2 s) l y) with hFd
  have hε4 : 0 < ε / 4 := by positivity
  have hVo : IsOpen (ball (0:ℂ) 1 ∩ F ⁻¹' ball (F u) (ε / 4)) := (hF.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hVn : ((ball (0:ℂ) 1 ∩ F ⁻¹' ball (F u) (ε / 4)) ∩ ball 0 1).Nonempty := by
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (hF u hu) _ hε4
    have h2 : u ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hu
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 h2 δ hδ
    exact ⟨y, ⟨hy, h1 (ball_subset_closedBall hy) (by rwa [dist_comm])⟩, hy⟩
  obtain ⟨δ, hδ, hu'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous (ext_continuous (e s))) _ hε4
  obtain ⟨N, hN⟩ := ((hq.mesh s δ hδ).image List.length).bddAbove
  obtain ⟨m, hm, y, hy, hyV⟩ := P660.dense_cells (hq.typ.pair s).2.1 (hq.onto s) (N + 1) l _ hVo hVn
  have hview : Φ.view (q.2 s) (l ++ m) = Φ.view (q.2 s) l ∘ Φ.viewFrom (q.2 s) l m := by
    change Φ.viewFrom (q.2 s) [] (l ++ m) = _
    rw [P914.view_append, List.nil_append]
  have hch := view_chart hq.typ s (l ++ m) []
  have hdiam : Metric.diam (Φ.view (q.2 s) (l ++ m) '' closedBall 0 1) < δ := by
    by_contra h
    have := hN ⟨l ++ m, not_lt.1 h, rfl⟩
    simp only [List.length_append] at this
    omega
  have hsmall : ∀ w' ∈ L.cell (sideAddress s (l ++ m)), dist w' (F u) < ε / 2 := by
    intro w' hw'
    rw [hc] at hw'
    obtain ⟨_, ⟨y', hy', rfl⟩, rfl⟩ := hw'
    have h1 := (Metric.dist_le_diam_of_mem (isBounded_closedBall.subset hch.closed.image_subset) (mem_image_of_mem _ hy')
      (mem_image_of_mem _ (ball_subset_closedBall hy))).trans_lt hdiam
    have h2 := hu' _ (hch.closed hy') _ (hch.closed (ball_subset_closedBall hy)) h1
    have h3 : dist (F (Φ.viewFrom (q.2 s) l m y)) (F u) < ε / 4 := hyV.2
    have h4 : F (Φ.viewFrom (q.2 s) l m y) = S08.closureExtension (e s) (Φ.view (q.2 s) (l ++ m) y) := by rw [hview]; rfl
    rw [h4] at h3
    linarith [dist_triangle (S08.closureExtension (e s) (Φ.view (q.2 s) (l ++ m) y'))
      (S08.closureExtension (e s) (Φ.view (q.2 s) (l ++ m) y)) (F u)]
  filter_upwards [P1179.seen_cell_near hS (sideAddress s (l ++ m)) _ (half_pos hε), P1179.seen_cell_near hS (sideAddress s l) _ one_pos]
    with j ⟨h1, h2⟩ ⟨h3, _⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 h3
  obtain ⟨y', hy'⟩ := cell_nonempty d.disk
  have e1 : finitePrimaryCell (P660.oneData P x H L) () j (sideAddress s (l ++ m)) = H j '' d.disk.cell := by
    unfold finitePrimaryCell
    rw [show finiteCaller ((P660.oneData P x H L).finite j ()) (sideAddress s (l ++ m)) = some d from hd]
    rfl
  have e2 : finitePrimaryCell (P660.oneData P x H L) () j (sideAddress s l) = H j '' c.disk.cell := by
    unfold finitePrimaryCell
    rw [show finiteCaller ((P660.oneData P x H L).finite j ()) (sideAddress s l) = some c from hc']
    rfl
  obtain ⟨w', hw', hdw⟩ := h2 _ (e1 ▸ mem_image_of_mem _ hy')
  refine ⟨H j y', e2 ▸ mem_image_of_mem _ (cell_descend hc' hd hy'), ?_⟩
  linarith [dist_triangle (H j y') w' (F u), hsmall w' hw']

/-- **The convergence of cells and flags.** -/
theorem net_of (hq : Tame Φ q) (hS : P660.Seen Φ P x q e H L) : Net (P660.oneData P x H L) () := by
  refine ⟨fun A ε hε => (P1179.seen_cell_near hS A ε hε).mono fun j h => h.2, fun A w hw ε hε => ?_, fun A => ?_,
    fun ε hε => (hS.2.2.2.2.1 ε hε).1⟩
  · have h := cell_dense hq hS (P661.sideOf A).1 (P661.sideOf A).2 (w := w) (by rw [P661.sideAddress_sideOf]; exact hw) hε
    rwa [P661.sideAddress_sideOf] at h
  · have h := hS.2.2.2.2.2.2 (P661.sideOf A).1 (P661.sideOf A).2
    rw [P661.sideAddress_sideOf] at h
    change IsCompact (L.cell A)
    rw [h]
    have hv := view_chart hq.typ (P661.sideOf A).1 (P661.sideOf A).2 []
    exact ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hv.cont).image_of_continuousOn
      ((ext_continuous _).mono hv.closed.image_subset)

end CriticalFK.P1374
