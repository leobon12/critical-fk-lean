import CriticalFK.P1897Pair
import CriticalFK.P1901Off
import CriticalFK.P1868Plan
import CriticalFK.P1759Levels
import CriticalFK.P589Profiles

/-! P1897: **`P1868.Gap5`**, callers seen from a shell. Parts: `P1897Layer` (half layers and similarities, from the uniqueness of two-valued sets),
`P1897Sweep` (nodes), `P1897Field` (the signed field from the directed loops), `P1897Chart` (charts, means, boundary lengths), `P1897Callers` and
`P1897Pair` (two alike frames). Here: almost every frame has what the pair needs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1897
open S10 S11 P1759 P1018 P1895 I01 P1602 P557
open P1896 (Typ baseOf)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

theorem rad_ne (c : S15.GridCode) : ((ringAt c).radius : ℂ) ≠ 0 := by exact_mod_cast (P1759.radius_pos c).ne'

/-- The sphere map of a shell. -/
theorem shell_aff (c : S15.GridCode) : shellSphere c = P1917.aff (shellShift c) ((ringAt c).radius : ℂ) (rad_ne c) := by
  funext x
  cases x with
  | none => exact (P1917.aff_infty _ (rad_ne c)).symm
  | some w => exact (P1917.aff_pt _ (rad_ne c) w).symm

/-- One signed field and all shells. -/
structure Shells (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (J : AuxiliaryField) : Prop where
  nice : P209.Nice J
  fine : Fine ε J
  fine' : ∀ c, Fine ε (P1915.pull (shellShift c) ((ringAt c).radius : ℂ) J)
  sys : ∀ c, SameSystem (mapSystem (P1917.aff (shellShift c) ((ringAt c).radius : ℂ) (rad_ne c)).symm (walls false J))
    (walls false (P1915.pull (shellShift c) ((ringAt c).radius : ℂ) J))
  same : ∀ c (k : ℤ) W, Occurs (walls false J) W → ∀ s x, (P231.swp J W s x).present = true →
    P227.atNode (Same (shellShift c) ((ringAt c).radius : ℂ) k) (P231.swp J W s x)

theorem shells_ae (H : P1761.WallInputs) (M : P1758.MapInputs) {ε : Finset ℕ → Option CodeIx → ℕ → ℝ}
    (hf : ∀ᵐ J ∂auxiliaryLaw, Fine ε J) : ∀ᵐ J ∂auxiliaryLaw, Shells ε J := by
  have h1 : U6_1a := P201.U6_1a_new
  have h2 := P209.ae_nice h1 H.six.1 H.six.2.1 H.six.2.2.2.1
  have h3 : ∀ᵐ J ∂auxiliaryLaw, ∀ c : S15.GridCode, Fine ε (P1915.pull (shellShift c) ((ringAt c).radius : ℂ) J) :=
    ae_all_iff.2 fun c => by
      obtain ⟨m1, m2⟩ := P705.affine_field (shellShift c) (rad_ne c)
      have hf' := hf
      rw [← m2] at hf'
      exact ae_of_ae_map m1.aemeasurable hf'
  have h4 := ae_all_iff.2 fun c : S15.GridCode => P1915.pull_walls H M (shellShift c) (rad_ne c)
  have h5 := ae_all_iff.2 fun c : S15.GridCode => ae_all_iff.2 fun k : ℤ =>
    P227.walls_ae h1 H.six.1 H.six.2.1 (same_meas h1 (shellShift c) (rad_ne c) k) (same_null h1 (shellShift c) (rad_ne c) k)
  filter_upwards [h2, hf, h3, h4, h5] with J a b c d e
  exact ⟨a, b, c, d, e⟩

/-- What holds for almost every frame. -/
def Fit (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (u : Frame) : Prop :=
  Ready ε u ∧ ∀ c, Movable ε (shellShift c) ((ringAt c).radius : ℂ) (rad_ne c) u

theorem fit_ae (H : P1761.WallInputs) (M : P1758.MapInputs) (hm : S10.L6_8) {ε : Finset ℕ → Option CodeIx → ℕ → ℝ}
    (hf : ∀ᵐ J ∂auxiliaryLaw, Fine ε J) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel SurfaceInput K13.Data} (hq : K13.IsExploration q (I01.inputLaw x)) (ht : P1868.IsTidy q (I01.inputLaw x)) :
    ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, Fit ε u := by
  have hF := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.cle H.six.1)
  have hS := shells_ae H M hf
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks P1602.marks_ok
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have i1 : IsProbabilityMeasure (K13.jointInput x q) := by unfold K13.jointInput; infer_instance
  have i2 : IsProbabilityMeasure (I01.inputLaw x) := by
    rw [← P1868.inputLaw_fst hF hx]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 ip
  have a1 := (P1896.frames_ae H.cle H.six hm hF hx hq ht hS).2
  have a2 : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, Shells ε u.1.1.2 ∧ Paired u.1.1.2 u.2.1 := by
    refine P192.ae_map_push K13.frameOf_measurable ?_
    filter_upwards [frames_good H hS hx hq] with w ⟨a, _, c⟩ using ⟨a, c⟩
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have a3 : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, ∀ n, K13.Met (idle u.2) n → ∃ k,
      (K13.quantum (idle u.2) n).Pulls 0 (callerOf u.2 n).node.field k ∧ P231.Tr (shift k (-((callerOf u.2 n).node.mean * heightGap))) := by
    refine P192.ae_map_push K13.frameOf_measurable ?_
    have h := P1901.facts_ae H.cle H.six (K13.surface_onSphere hx) hq
    rw [← P1868.inputLaw_fst hF hx, ← e] at h
    filter_upwards [ae_of_ae_map (f := fun s : P1868.Full => (s.1.1,s.2)) (by fun_prop) h] with w hw n hn
    exact ⟨_, hw.read n hn⟩
  filter_upwards [a1, a2, a3] with u ⟨b1, b2⟩ ⟨b3, b4⟩ b5
  exact ⟨⟨b1, b2.nice, b2.fine, b4, b5⟩, fun c => ⟨b2.fine' c, b2.sys c, b3.sys c, b2.same c⟩⟩

theorem moved_iff (c : S15.GridCode) (C D : UnroutedCaller) :
    MovedCaller c C D ↔ Moved (shellShift c) ((ringAt c).radius : ℂ) C D := by
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
  · refine TopologicalSpace.Opens.ext ?_
    show points D.node.domain = af _ _ ⁻¹' points C.node.domain
    rw [h]
    exact (preimage_image_eq _ (afH (shellShift c) (rad_ne c)).injective).symm
  · rw [h]
    exact (image_preimage_eq _ (afH (shellShift c) (rad_ne c)).surjective).symm

theorem inner_le (U : Window) (k : ℕ) : inner U k ≤ U := by
  intro w hw
  by_contra h
  have h1 : 1 / ((k : ℝ) + 1) < Metric.infDist w (U : Set ℂ)ᶜ := hw.2
  rw [Metric.infDist_zero_of_mem (show w ∈ (U : Set ℂ)ᶜ from h)] at h1
  exact absurd h1 (not_lt.2 (by positivity))

/-- **Two fits which are alike at a shell.** -/
theorem match_of {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} (hε : Scales ε) {u u' : Frame} (h : Fit ε u) (h' : Fit ε u') (c : S15.GridCode) (i : ℕ)
    (hA : FrameAlike c i u u') :
    CallersMatch c (Real.toNNReal (Real.exp (i * Real.log 2))) (fun _ _ => True) u.2 u'.2 := by
  obtain ⟨⟨r1, r2, r3⟩, r4⟩ := hA
  rw [shell_aff] at r3
  have r5 : SameW (P1917.aff (shellShift c) ((ringAt c).radius : ℂ) (rad_ne c)) (comparisonWalls u.2.1) (comparisonWalls u'.2.1) := by
    unfold SameWalls at r4; rw [shell_aff] at r4; exact r4
  have A := alike_of (rad_ne c) hε h.1 h'.1 (h.2 c) r2 r3 r5
  obtain ⟨m1, m2⟩ := callers_mate (rad_ne c) h.1 h'.1 (h.2 c) A
  refine ⟨fun n hn => ?_, fun n' hn' => ?_, fun n n' hn hn' hm => ⟨trivial, fun k => ?_⟩⟩
  · obtain ⟨n', a1, a2⟩ := m1 n hn; exact ⟨n', a1, (moved_iff c _ _).2 a2⟩
  · obtain ⟨n, a1, a2⟩ := m2 n' hn'; exact ⟨n, a1, (moved_iff c _ _).2 a2⟩
  · have hle : level .proto k ≤ protoWindow := inner_le _ k
    have hF : restrictField (level .proto k) u'.1.1.1 = restrictField (level .proto k)
        (shift (MoT.S03F1.comp ⊤ (af (shellShift c) ((ringAt c).radius : ℂ)) u.1.1.1)
          (2 * Real.log ‖((ringAt c).radius : ℂ)‖ + i * Real.log 2)) := by
      have h1 := congrArg Prod.fst r1
      have h2 : restrictField protoWindow u'.1.1.1 = restrictField protoWindow
        (shift (MoT.S03F1.comp ⊤ (af (shellShift c) ((ringAt c).radius : ℂ)) u.1.1.1)
          (2 * Real.log ‖((ringAt c).radius : ℂ)‖ + i * Real.log 2)) := h1
      rw [← MoT.S03S2.rest_rest hle le_top, h2, MoT.S03S2.rest_rest hle le_top]
    have h3 := length_mate (rad_ne c) h.1.typ h'.1.typ hn hn' ((moved_iff c _ _).1 hm) _ hF
    rw [shell_aff, h3]
    have h4 : P1917.aff (shellShift c) ((ringAt c).radius : ℂ) (rad_ne c) '' onSphere (level .proto k) = onSphere (level (.shell c) k) := by
      show _ '' (pt '' _) = pt '' (level (.shell c) k : Set ℂ)
      rw [level_shell, image_image, image_image]
      exact image_congr fun w _ => P1917.aff_pt _ _ w
    rw [h4]; rfl

/-- **`P1868.Gap5`** from the named earlier steps. -/
theorem Gap5_of (h1 : CriticalFK.S43.U6_1a_signs) (h2 : CriticalFK.S02.CLE4SphereLaw) (h3 : CriticalFK.S10.U6_1c_disk) (h4 : CriticalFK.S10.U6_1c_removal)
    (h5 : CriticalFK.S10.P6_1) (h6 : CriticalFK.S10.L6_8) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh)
    (m3 : CriticalFK.S44.Q13_transport) (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) (m6 : CriticalFK.S44.Q13_loops)
    (m7 : CriticalFK.S44.Q13_dense) : CriticalFK.P1868.Gap5 := by
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, h1, h2, h3, h4, h5⟩
  have M : P1758.MapInputs := ⟨m1, m2, m3, m4, m5, m6, m7⟩
  obtain ⟨ε, hε, hf⟩ := fine_ae H M
  intro Ω _ x hx q hq ht
  refine ⟨{u | Fit ε u}, fun c => Real.toNNReal (Real.exp ((ringAt c).label * Real.log 2)), fit_ae H M h6 hf hx hq ht,
    fun c => Real.toNNReal_pos.2 (Real.exp_pos _), fun c i _ hi u hu u' hu' hA => ?_⟩
  have h := match_of hε hu hu' c i hA
  have e : (((ringAt c).label : ℤ) : ℝ) = (i : ℝ) := by rw [hi]; exact Int.cast_natCast i
  dsimp only
  rw [e]; exact h

end CriticalFK.P1897
#print axioms CriticalFK.P1897.Gap5_of
