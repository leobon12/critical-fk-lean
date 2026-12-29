import CriticalFK.P220Runs
import CriticalFK.P220Separator

/-! The closed plane path of finitely many wall arcs around a point of a gasket. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209 P202 IGBlueprint.Lib
variable {J : AuxiliaryField}

/-- The time in `[0,1]` of the time `t` between `a` and `b`. -/
def unitTime (a b t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a))

theorem unitTime_mem (a b t : ℝ) : unitTime a b t ∈ Icc (0 : ℝ) 1 := (projIcc _ _ _ _).2

theorem unitTime_continuous (a b : ℝ) : Continuous (unitTime a b) :=
  continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

theorem unitTime_of {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    unitTime a b t = (t - a) / (b - a) := by
  have h : 0 < b - a := by linarith
  unfold unitTime
  rw [projIcc_of_mem]
  exact ⟨div_nonneg (by linarith [ht.1]) h.le, (div_le_one h).2 (by linarith [ht.2])⟩

theorem unitTime_low {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : unitTime a b t = 0 := by
  have h : 0 < b - a := by linarith
  unfold unitTime
  rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) h.le)]

theorem unitTime_high {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : unitTime a b t = 1 := by
  have h : 0 < b - a := by linarith
  unfold unitTime
  rw [projIcc_of_right_le _ ((one_le_div h).2 (by linarith))]

theorem unitTime_mono {a b : ℝ} (hab : a < b) : Monotone (unitTime a b) := fun s t h =>
  monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_nonneg.2 hab.le))

/-- **A gasket arc is near a path of finitely many wall arcs with the same ends.** -/
theorem near_path (N : Nice J) {g : ℝ → ℂ} (hg : Continuous g) {z : ℂ} {ρ : ℝ}
    (hd : ∀ t, dist (g t) z < ρ) {a b : ℝ} (hab : a < b) (hA : GasketArc J g a b) {ε : ℝ}
    (hε : 0 < ε) : ∃ h : ℝ → ℂ, Continuous h ∧ (∀ t ≤ a, h t = g a) ∧ (∀ t, b ≤ t → h t = g b) ∧
      (∀ t ∈ Icc a b, dist (h t) (g t) < ε) ∧
      Runs (comparisonWalls J) (fun t => pt (h t)) a b := by
  obtain ⟨W, s, hW, hin, j, hja, hjb⟩ := hA
  have hv := valid_of (N.valid false) hW.1
  let A : RawCurve := ⟨fun u => pt (g (a + (b - a) * u)), pt_cont.comp (by fun_prop)⟩
  have hAt : (Curve.ofRaw A).trace = range A := N19_2.trace_ofRaw A
  have hA0 : (Curve.ofRaw A).start = pt (g a) := by
    rw [N4_3Rep.start_ofRaw]; show pt (g (a + (b - a) * ((0 : unitInterval) : ℝ))) = _; simp
  have hA1 : (Curve.ofRaw A).finish = pt (g b) := by
    rw [N4_3Rep.finish_ofRaw]; show pt (g (a + (b - a) * ((1 : unitInterval) : ℝ))) = _; simp
  obtain ⟨δ, hδ, hnear⟩ := plane_near (isCompact_closedBall z ρ) hε
  have hO : IsOpen (pt '' ball z ρ) := hcoe.isOpenMap _ isOpen_ball
  obtain ⟨k, c, hc, hc0, hc1, hcd, hcO, -, -⟩ := N.approx W hW.1 s
    (disk_jordan hv (N.noPole false _ hW.1) hW.2) (Curve.ofRaw A)
    (by
      rw [hAt]; rintro _ ⟨u, rfl⟩
      exact hin _ ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩)
    ⟨j, by rw [hA0]; exact hja, by rw [hA1]; exact hjb⟩ δ hδ (pt '' ball z ρ) hO
    (by rw [hAt]; rintro _ ⟨u, rfl⟩; exact ⟨_, hd _, rfl⟩) ∅ isCompact_empty (by simp)
  obtain ⟨p, rfl, hp⟩ := arcs_runs hc (graphAt_vertex_trace J W s hW.1)
  rw [CurveBorel.fd_ofRaw] at hcd
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hcd
  rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw] at hc0
  rw [N4_3Rep.finish_ofRaw, N4_3Rep.finish_ofRaw] at hc1
  rw [N19_2.trace_ofRaw] at hcO
  -- the plane version of the representative
  have hq : ∀ u : unitInterval, ∃ w ∈ ball z ρ, pt w = p u := fun u => hcO ⟨u, rfl⟩
  choose q hqb hqp using hq
  have hqc : Continuous q := by
    rw [hcoe.isInducing.continuous_iff]
    exact p.continuous.congr fun u => (hqp u).symm
  let τ : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one ((t - a) / (b - a))
  have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτv : ∀ t, (τ t : ℝ) = unitTime a b t := fun _ => rfl
  refine ⟨fun t => q (e (τ t)), hqc.comp (e.continuous.comp hτ), fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_⟩
  · have : τ t = 0 := Subtype.ext (unitTime_low hab ht)
    apply pt_inj
    show pt (q (e (τ t))) = _
    rw [this, map_bot e |> fun h => (h : e 0 = 0), hqp, hc0]
    show pt (g (a + (b - a) * ((0 : unitInterval) : ℝ))) = _; simp
  · have : τ t = 1 := Subtype.ext (unitTime_high hab ht)
    apply pt_inj
    show pt (q (e (τ t))) = _
    rw [this, map_top e |> fun h => (h : e 1 = 1), hqp, hc1]
    show pt (g (a + (b - a) * ((1 : unitInterval) : ℝ))) = _; simp
  · rw [dist_comm]
    refine hnear _ (hd t).le _ (mem_ball.1 (hqb _)).le ?_
    have h1 := (CurveBorel.le_mc A p e (τ t)).trans_lt he
    rw [hqp]
    have h2 : A (τ t) = pt (g t) := by
      show pt (g (a + (b - a) * unitTime a b t)) = _
      rw [unitTime_of hab ht, mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]
      congr 2; ring
    rwa [h2] at h1
  · -- the clock change
    let χ : ℝ → ℝ := fun x => a + (b - a) * (e.symm (projIcc 0 1 zero_le_one x) : unitInterval)
    have h1 := hp.clock (φ := fun t => (e (τ t) : ℝ)) (χ := χ)
      (fun x _ y _ hxy => e.monotone (Subtype.coe_le_coe.1 (unitTime_mono hab hxy)))
      (fun x _ y _ hxy => add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Subtype.coe_le_coe.2 (e.symm.monotone (monotone_projIcc zero_le_one hxy))) (by linarith)))
      fun t ht => by
        have h2 : τ (χ t) = e.symm (projIcc 0 1 zero_le_one t) := by
          refine Subtype.ext ?_
          have h3 := (e.symm (projIcc 0 1 zero_le_one t)).2
          have h4 : χ t ∈ Icc a b := ⟨by dsimp [χ]; nlinarith [h3.1], by dsimp [χ]; nlinarith [h3.2]⟩
          rw [hτv, unitTime_of hab h4]
          dsimp [χ]
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith : b - a ≠ 0)]
        try dsimp only
        rw [h2, e.apply_symm_apply, projIcc_of_mem _ ht]
    have e0 : χ 0 = a := by
      dsimp [χ]
      rw [N1_1J.proj_zero, map_bot e.symm |> fun h => (h : e.symm 0 = 0)]; simp
    have e1 : χ 1 = b := by
      dsimp [χ]
      rw [N1_1J.proj_one, map_top e.symm |> fun h => (h : e.symm 1 = 1)]; simp
    rw [e0, e1] at h1
    refine h1.congr fun t _ => ?_
    show pt (q (e (τ t))) = line p (e (τ t))
    rw [hqp]; unfold line; rw [projIcc_val]

/-- A run has a clock with one wall in each unit of time. -/
theorem Runs.units {S : WallSystem} {f : ℝ → Sph} {a b : ℝ} (h : Runs S f a b) :
    ∃ (n : ℕ) (θ : ℝ → ℝ) (v : ℕ → ℕ), 0 < n ∧ Continuous θ ∧ (∀ t ≤ 0, θ t = a) ∧
      (∀ t : ℝ, n ≤ t → θ t = b) ∧ (∀ t, θ t ∈ Icc a b) ∧
      ∀ i < n, ∀ t ∈ Icc (i : ℝ) (i + 1), f (θ t) ∈ wallTrace S (v i) := by
  induction h with
  | @one a b i hab h =>
    have hm : ∀ t, a + (b - a) * unitTime 0 1 t ∈ Icc a b := fun t => by
      have := unitTime_mem 0 1 t
      exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
    refine ⟨1, fun t => a + (b - a) * unitTime 0 1 t, fun _ => i, one_pos,
      continuous_const.add (continuous_const.mul (unitTime_continuous _ _)), fun t ht => ?_,
      fun t ht => ?_, hm, fun _ _ t _ => h _ (hm t)⟩
    · (try dsimp only); rw [unitTime_low one_pos ht]; ring
    · (try dsimp only); rw [unitTime_high one_pos (by simpa using ht)]; ring
  | @join a b c h h' ih ih' =>
    obtain ⟨n, θ, v, hn, hθ, h0, h1, hm, hv⟩ := ih
    obtain ⟨m, θ', v', hm0, hθ', h0', h1', hm', hv'⟩ := ih'
    have low : ∀ t : ℝ, t ≤ n → θ t + θ' (t - n) - b = θ t := fun t ht => by
      rw [h0' _ (by linarith)]; ring
    have high : ∀ t : ℝ, n ≤ t → θ t + θ' (t - n) - b = θ' (t - n) := fun t ht => by
      rw [h1 _ ht]; ring
    refine ⟨n + m, fun t => θ t + θ' (t - n) - b, fun i => if i < n then v i else v' (i - n),
      by omega, by fun_prop, fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun i hi t ht => ?_⟩
    · (try dsimp only); rw [low t (ht.trans (Nat.cast_nonneg n)), h0 t ht]
    · push_cast at ht
      have hm1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      (try dsimp only); rw [high t (by linarith), h1' _ (by linarith)]
    · try dsimp only
      rcases le_total t n with ht | ht
      · rw [low t ht]; exact ⟨(hm t).1, (hm t).2.trans h'.le⟩
      · rw [high t ht]; exact ⟨h.le.trans (hm' _).1, (hm' _).2⟩
    · try dsimp only
      split_ifs with hin
      · have : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hin
        rw [low t (ht.2.trans this)]; exact hv i hin t ht
      · have hni : n ≤ i := not_lt.1 hin
        have : (n : ℝ) ≤ i := by exact_mod_cast hni
        rw [high t (this.trans ht.1)]
        refine hv' (i - n) (by omega) _ ?_
        rw [Nat.cast_sub hni]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Winding does not depend on the clock. -/
theorem Turns.clock {g : ℝ → ℂ} {z : ℂ} {n : ℤ} (h : Turns g z n) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hm : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc (0 : ℝ) 1) (h0 : θ 0 = 0)
    (h1 : θ 1 = 1) : Turns (g ∘ θ) z n := by
  obtain ⟨L, hL, e⟩ := h
  exact ⟨L ∘ θ, ⟨hL.1.comp hθ.continuousOn hm, fun t ht => hL.2 _ (hm t ht)⟩, by
    simp only [Function.comp_apply, h0, h1]; exact e⟩

/-- **The closed path of finitely many wall arcs** around a point of a gasket. -/
theorem exists_arcLoop (N : Nice J) {W : Wall} {s : Side} (hW : IsDisk (walls false J) W s)
    {z : ℂ} (hz : pt z ∈ W.side s) (hzc : pt z ∈ sideCarpet (walls false J) W s) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ (γ : ArcLoop (comparisonWalls J)) (n : ℤ), n ≠ 0 ∧ Turns γ.path z n ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (γ.path t) z < ρ := by
  obtain ⟨g, n, hg, h01, hn, hT, hd, hA⟩ := exists_gasket_path N hW hz hzc hρ
  -- room between the path, the point and the circle
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, (∀ t ∈ Icc (0 : ℝ) 1, ε ≤ dist (g t) z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (g t) z + ε ≤ ρ := by
    have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
    have hc : ContinuousOn (fun t => dist (g t) z) (Icc 0 1) := (hg.dist continuous_const).continuousOn
    obtain ⟨t₀, ht₀, h₀⟩ := isCompact_Icc.exists_isMinOn hne hc
    obtain ⟨t₁, ht₁, h₁⟩ := isCompact_Icc.exists_isMaxOn hne hc
    refine ⟨min (dist (g t₀) z) (ρ - dist (g t₁) z),
      lt_min (dist_pos.2 (hT.off ht₀)) (by linarith [hd t₁]),
      fun t ht => (min_le_left _ _).trans (h₀ ht), fun t ht => ?_⟩
    have h2 : dist (g t) z ≤ dist (g t₁) z := h₁ ht
    linarith [min_le_right (dist (g t₀) z) (ρ - dist (g t₁) z)]
  obtain ⟨h, hh, hh01, hnear, hrun⟩ : ∃ h : ℝ → ℂ, Continuous h ∧ h 0 = h 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist (h t) (g t) < ε) ∧
      Runs (comparisonWalls J) (fun t => pt (h t)) 0 1 := by
    rcases hA with hA | ⟨τ, hτ0, hτ1, hA, hB⟩
    · obtain ⟨h, h1, h2, h3, h4, h5⟩ := near_path N hg hd one_pos hA hε
      exact ⟨h, h1, by rw [h2 0 le_rfl, h3 1 le_rfl, h01], h4, h5⟩
    · obtain ⟨h, h1, h2, h3, h4, h5⟩ := near_path N hg hd hτ0 hA hε
      obtain ⟨k, k1, k2, k3, k4, k5⟩ := near_path N hg hd hτ1 hB hε
      have low : ∀ t ≤ τ, h t + k t - g τ = h t := fun t ht => by rw [k2 t ht]; ring
      have high : ∀ t, τ ≤ t → h t + k t - g τ = k t := fun t ht => by rw [h3 t ht]; ring
      refine ⟨fun t => h t + k t - g τ, by fun_prop, ?_, fun t ht => ?_,
        (h5.congr fun t ht => ?_).join (k5.congr fun t ht => ?_)⟩
      · (try dsimp only); rw [low 0 hτ0.le, high 1 hτ1.le, h2 0 le_rfl, k3 1 le_rfl, h01]
      · try dsimp only
        rcases le_total t τ with h | h
        · rw [low t h]; exact h4 t ⟨ht.1, h⟩
        · rw [high t h]; exact k4 t ⟨h, ht.2⟩
      · (try dsimp only); rw [low t ht.2]
      · (try dsimp only); rw [high t ht.1]
  have hT' : Turns h z n := hT.close hg.continuousOn hh.continuousOn h01 hh01 fun t ht => by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm]
    exact (hnear t ht).trans_le (hε1 t ht)
  obtain ⟨m, θ, v, hm, hθ, h0, h1, hmem, hv⟩ := hrun.units
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e0 : θ (m * 0) = 0 := h0 _ (by simp)
  have e1 : θ (m * 1) = 1 := h1 _ (by simp)
  refine ⟨⟨h ∘ fun t => θ (m * t), hh.comp (hθ.comp (by fun_prop)), ?_, m, hm, v,
    fun i hi t ht => hv i hi _ ?_⟩, n, hn,
    hT'.clock (hθ.comp (by fun_prop)) (fun t _ => hmem _) e0 e1, fun t _ => ?_⟩
  · simp only [Function.comp_apply, e0, e1, hh01]
  · exact ⟨by have := (div_le_iff₀ hm').1 ht.1; linarith, by have := (le_div_iff₀ hm').1 ht.2; linarith⟩
  · have h3 := hmem (m * t)
    have h4 := dist_triangle (h (θ (m * t))) (g (θ (m * t))) z
    have h5 := hnear _ h3
    have h6 := hε2 _ h3
    show dist (h (θ (m * t))) z < ρ
    linarith

end CriticalFK.P220
