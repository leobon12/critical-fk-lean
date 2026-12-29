import CriticalFK.P2274Run
import CriticalFK.P1897
import CriticalFK.P1991
import CriticalFK.P2028Plan

/-! P2274: **`P2028.Gap3`**, one caller of the shell and of the prototype (`callers_of`, deterministic; `Gap3_of`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2274
open S11 S07 I01
open P2028 (LocalLengths PiecesIn Callers Shared ball)
open P1899 (ratio size balls ExploredAlike)
open P1602 (shellShift shellSphere MovedCaller)
open P1868 (Full)
open P1552 (life track side jump piece Visited)
open P2042 (Caller Firm Whole)
open P1991 (move move_coe Able Sweeps)
open K13 (Met rim quantum source target)
open S04 (autMap boundaryCircle)

/-- What is used of one exploration, for the similarity w ↦ z + a w. -/
structure Good (ε : Finset ℕ → Option Lib.N21_2Fin.CodeIx → ℕ → ℝ) (z a : ℂ) (ha : a ≠ 0) (r : Full) : Prop where
  whole : Whole r
  sweeps : Sweeps z a (r.1.1,r.2)
  walls : S10.SameSystem (P1018.mapSystem (P1917.aff z a ha).symm (S10.walls false (P1864.signs (r.1.1,r.2)))) (S10.walls false (P1915.pull z a (P1864.signs (r.1.1,r.2))))
  disks : ∀ n, Met r.2.1 n → P223.GoodDisk (quantum r.2.1 n).disk
  fans : ∀ n, Met r.2.1 n → P1860.NiceFan r.2.1 n
  fit : P1897.Fit ε (K13.frameOf r)

/-- The real fields off the balls. -/
theorem real_off {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full} (h : P1991.Known (r.1.1,r.2)) (h' : P1991.Known (r'.1.1,r'.2)) (E : P1899.BaseAlike c i S ρ r r') :
    RealOff (shellShift c) (size c) S ρ (-Real.log (ratio i)) r.2.1.1.2.1 r'.2.1.1.2.1 := by
  have B := E.fields
  have e : r.2.1.1.2.1 = (P1899.fieldsAt r).1 := h.shown.real
  have e' : r'.2.1.1.2.1 = (P1899.fieldsAt r').1 := h'.shown.real
  rw [e, e']
  revert B
  generalize P1899.fieldsAt r = u
  generalize P1899.fieldsAt r' = u'
  intro B
  exact P1992.real_moved (U := P2027.offBall S ρ) (p := (u,u')) (P2027.offBall_disjoint S ρ) (P1998.moved_of_ball B)

/-- **One caller in both.** -/
theorem callers_of {ε : Finset ℕ → Option Lib.N21_2Fin.CodeIx → ℕ → ℝ} (hε : P1895.Scales ε) {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full}
    (h : Good ε (shellShift c) (size c) (P2027.size_ne c) r) (h' : Good ε (shellShift c) (size c) (P2027.size_ne c) r') (E : ExploredAlike c i S ρ r r')
    {𝒢 : Set S04.DiskState} (l : LocalLengths 𝒢) (g : PiecesIn 𝒢 r) (g' : PiecesIn 𝒢 r') : Callers c i S ρ r r' := by
  intro V V' hV hV' n n' hn hn' hM hF
  have ha := P2027.size_ne c
  have sm := shell_move c
  have sa : shellSphere c = P701.affineSphere (shellShift c) (size c) := rfl
  have k := h.whole.able.known
  have k' := h'.whole.able.known
  have m : Met r.2.1 n := by obtain ⟨b, rfl⟩ := hn; exact P1991.tour_met hV.1 b
  have m' : Met r'.2.1 n' := by obtain ⟨b, rfl⟩ := hn'; exact P1991.tour_met hV'.1 b
  have hD : (K13.caller r'.2.1 n').node.domain = P1897.bk (shellShift c) (size c) (K13.caller r.2.1 n).node.domain := P2027.moved_domain hM
  have hL := real_off k k' E.base
  have B := moved_base hε h.fit h'.fit k k' (hV.1.roots true) (hV'.1.roots true) E.base
  have f := (h.whole.callers hV n hn 0).1.fits
  have f' : P223.Fits (quantum r'.2.1 n') (P1897.bk (shellShift c) (size c) (K13.caller r.2.1 n).node.domain) := hD ▸ (h'.whole.callers hV' n' hn' 0).1.fits
  -- the regions
  have hR : callerRegion (K13.alone r'.2.1) 0 n' = shellSphere c ⁻¹' callerRegion (K13.alone r.2.1) 0 n := by
    obtain ⟨A, hA⟩ := P231.exists_relative f' (P1897.mvC_fits (shellShift c) ha (quantum r.2.1 n).disk f)
    show (quantum r'.2.1 n').embed '' IGBlueprint.D = shellSphere c ⁻¹' ((quantum r.2.1 n).embed '' IGBlueprint.D)
    have eA : autMap A '' IGBlueprint.D = IGBlueprint.D := by
      have := (P104.aut_onto A).2.image_eq
      rwa [P100.ball_eq, ← P104.ball_eq] at this
    have e1 : (quantum r'.2.1 n').embed '' IGBlueprint.D = (fun v => (P1917.aff (shellShift c) (size c) ha).symm ((quantum r.2.1 n).embed (autMap A v))) '' IGBlueprint.D :=
      image_congr fun v hv => hA.2.2 v (mem_closedBall_zero_iff.2 (P88.mem_disk.1 (P100.ball_eq ▸ P104.ball_eq ▸ hv)).le)
    rw [sm, ← Homeomorph.image_symm, e1]
    conv_rhs => rw [← eA]
    rw [image_image, image_image]
  have hr' := miss hR hF
  obtain ⟨e1, e2⟩ := E.far n n' m m' hM hr'
  obtain ⟨⟨A, hA⟩, hT⟩ := P1991.twin_callers ha h.whole.able h'.whole.able h.sweeps (P1991.matched_base ha (r := (r.1.1,r.2)) (r' := (r'.1.1,r'.2)) B h.walls) B hV hV' n n' hn hn'
    (by have := hM.2.1; exact ⟨fun q => this.trans q, fun q => this.symm.trans q⟩) hR
  have hrim : (rim r'.2.1 n').map (autMap A) = ENNReal.ofReal (ratio i)⁻¹ • rim r.2.1 n := by
    have := rim_off ha f f' (h.whole.callers hV n hn 0).1.chart.2.2 (h'.whole.callers hV' n' hn' 0).1.chart.2.2 (h.disks n m) (h'.disks n' m') hL
      (fun v hv _ hb => disjoint_left.1 hr' (P2027.rim_frontier f' hv) hb) hA
    rwa [exp_ratio] at this
  refine ⟨⟨⟨A, hA, hrim⟩, e1, e2⟩, fun j T hj hC => ?_⟩
  obtain ⟨Θ, F⟩ := hT e1 j j (e2 j)
  have c1 := h.whole.callers hV n hn j
  have c2 := h'.whole.callers hV' n' hn' j
  refine run_alike c1.1 c2.1 c1.2 c2.2 m m' hD hL l g g' F ?_ hj hC
  -- the start
  have N := h.fans n m
  have N' := h'.fans n' m'
  have key : ∀ {x y x' y' : ℂ}, ‖x'‖ = 1 → ‖y'‖ = 1 → autMap A x' = x → autMap A y' = y → K13.arc (rim r'.2.1 n') x' y' = K13.arc (rim r.2.1 n) x y / ratio i := by
    rintro _ _ x y hx hy rfl rfl
    obtain ⟨s, -, c1, -⟩ := N'.disk
    have h1 := P1863.arc_move hrim.symm c1 (x := x) (y := y) hx hy
    have h2 := P1860.arc_smul (ratio i)⁻¹.toNNReal (rim r.2.1 n) (autMap A x) (autMap A y)
    rw [Real.coe_toNNReal _ (inv_pos.2 (ratio_pos i)).le] at h2
    rw [div_eq_inv_mul, ← h2, P1863.arc_val, P1863.arc_val, ← h1]
    rfl
  have mk : ∀ {x y : ℂ}, ‖x‖ = 1 → ‖y‖ = 1 → shellSphere c ((quantum r'.2.1 n').embed y) = (quantum r.2.1 n).embed x → autMap A y = x := fun {x y} hx hy e =>
    (P229.fits_emb f).inj (mem_closedBall_zero_iff.2 (P88.autMap_circle A hy).le) (mem_closedBall_zero_iff.2 hx.le) ((hA y (mem_closedBall_zero_iff.2 hy.le)).symm.trans e)
  have s1 : autMap A (source r'.2.1 n') = source r.2.1 n := mk N.ends.1 N'.ends.1 e1
  have s2 : autMap A (target r'.2.1 n' j) = target r.2.1 n j := mk (N.ends.2.2 j).1 (N'.ends.2.2 j).1 (e2 j)
  intro σ
  cases σ
  · exact (N'.left j).trans ((key N'.ends.1 (N'.ends.2.2 j).1 s1 s2).trans (congrArg (· / ratio i) (N.left j).symm))
  · exact (N'.right j).trans ((key (N'.ends.2.2 j).1 N'.ends.1 s2 s1).trans (congrArg (· / ratio i) (N.right j).symm))

/-- **`P2028.Gap3`.** -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs) (h68 : CriticalFK.S10.L6_8)
    (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (h5 : CriticalFK.S44.P5_3) (hx3 : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hc : CriticalFK.S44.Q17_clock) (hw : CriticalFK.S44.Q17_law) (hr : CriticalFK.S44.CriticalReadout_measurable) (hJ : CriticalFK.S44.R_jumpNodes)
    (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P2028.Gap3 := by
  intro 𝒢 l Ω₀ _ x₀ hx q hq ht c i _ _
  have H : P1860.CutInputs := ⟨h53, h5, h57, hx3, hd, hc⟩
  have N : P2042.Named := ⟨⟨H, hr, hw⟩, hJ, hC, h6⟩
  have W : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have M : P1758.MapInputs := ⟨P463.Q13_chart_of P201.U6_1a_new, m2, P463.Q13_transport_of, P474.critMap_exists_of h5, P460.Q13_trunk_of, P460.Q13_loops_of P201.U6_1a_new, hd⟩
  have ha := P2027.size_ne c
  have := K13.surface_finite hx
  have ox := K13.surface_onSphere hx
  obtain ⟨ε, hε, hf⟩ := P1895.fine_ae W M
  have a1 := P2042.whole_ae N hx hq
  have a2 := P1992.lower N.input hx hq ((P1991.sweeps_ae hC h6 ox hq (shellShift c) ha).and ((P1853.field_ae hC h6 (P1915.pull_walls W M (shellShift c) ha) ox hq).and
    ((P1860.disks_ae hq).and (P1860.nice_ae H hq))))
  have a3 := ae_of_ae_map K13.frameOf_measurable.aemeasurable (P1897.fit_ae W M h68 hf hx hq ht)
  refine ⟨{r | Good ε (shellShift c) (size c) ha r}, ?_, fun S ρ _ r h r' h' E g g' => callers_of hε h h' E l g g'⟩
  filter_upwards [a1, a2, a3] with r b1 b2 b3
  exact ⟨b1, b2.1, b2.2.1, b2.2.2.1, b2.2.2.2, b3⟩

end CriticalFK.P2274
#print axioms CriticalFK.P2274.Gap3_of
#check (CriticalFK.P2274.Gap3_of : CriticalFK.S02.CLE4SphereLaw → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S10.L6_8 → CriticalFK.S07.P5_3 → CriticalFK.S07.P5_7_repaired →
  CriticalFK.S44.P5_3 → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S44.Q17_law → CriticalFK.S44.CriticalReadout_measurable →
  CriticalFK.S44.R_jumpNodes → CriticalFK.S44.Q13_fresh → CriticalFK.P2028.Gap3)
