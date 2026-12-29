import CriticalFK.P1674

/-! P1674: the limit of the least length over a window is the infimum over the window of the limit path. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1674
open I01 S08 P965 P1153 P1374 P1644 P1645

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

theorem side_eq (v : S12.PrimaryNode) (s : F14.Side) : sideVal (path v) s = sw v (num s) := by cases s <;> rfl

/-- The step at a jump of the limit, for a cut at its time. -/
theorem Fit.at_jump (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f : ℕ → ℕ} {c : P1645.Cut} (F : Fit p ω a v f c) {I : ℕ → ℕ}
    (h0 : G (path v) c.1 ≠ 0) (hI : At p ω a v I c.1) : ∀ᶠ j in atTop, f j = I j + if c.2 = true then 1 else 0 := by
  obtain ⟨I', h1, h2⟩ := F.jump h0
  filter_upwards [h2, h1.same g hv hI] with j q1 q2
  rw [q1, q2]

variable {f f' : ℕ → ℕ} {c c' : P1645.Cut}

/-- The limit is below all values of the window. -/
theorem below (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (F : Fit p ω a v f c) (F' : Fit p ω a v f' c')
    (hle : ∀ᶠ j in atTop, f j ≤ f' j) (s : F14.Side) {l : ℝ} (hl : Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 l)) :
    ∀ x ∈ lowSet (path v) s c c', l ≤ x := by
  have tf := F.cut.fin.tendsto g hv
  have tf' := F'.cut.fin.tendsto g hv
  have use : ∀ (k : ℕ → ℕ) (x : ℝ), (∀ᶠ j in atTop, f j ≤ k j ∧ k j ≤ f' j) →
      Tendsto (fun j => (len p ω a j (k j) (num s) : ℝ) / p.scale j) atTop (𝓝 x) → l ≤ x := fun k x h1 h2 => by
    refine le_of_tendsto_of_tendsto hl h2 ?_
    filter_upwards [h1, g.scale.eventually_gt_atTop 0] with j q1 q2
    exact div_le_div_of_nonneg_right (by exact_mod_cast mn_le q1.1 q1.2) q2.le
  rintro x (⟨r, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩)
  · rw [side_eq]
    have hr : (r : ℝ≥0∞) < life v := (ENNReal.coe_le_coe.2 h2).trans_lt F'.cut.lt
    by_cases h0 : G (path v) r = 0
    · refine use (fun j => max (f j) (min (f' j) ⌊T p j * r⌋₊)) _ ?_ (lim_flat g hv hF hr h0 le_rfl (clamp_time g tf tf' (floor_time g r) h1 h2) _)
      filter_upwards [hle] with j hj
      exact ⟨le_max_left _ _, max_le hj (min_le_left _ _)⟩
    · obtain ⟨I, hI⟩ := jump_at g hv hr h0
      have tI := (at_next h0 hI).tendsto g hv
      refine use _ _ (Eventually.and ?_ ?_) (lim_after g hv hr h0 hI le_rfl tI (.of_forall fun j => Nat.lt_succ_self _) _)
      · rcases h1.eq_or_lt with rfl | hlt
        · filter_upwards [F.at_jump g hv h0 hI] with j hj
          rw [hj]; split_ifs <;> omega
        · exact (lt_ev g tendsto_id tf tI (NNReal.coe_lt_coe.2 hlt)).mono fun j h => h.le
      · rcases h2.eq_or_lt with rfl | hlt
        · filter_upwards [F'.at_jump g hv h0 hI] with j hj
          rw [hj, ite_eq_left (h3 rfl)]
        · exact (lt_ev g tendsto_id tI tf' (NNReal.coe_lt_coe.2 hlt)).mono fun j h => h.le
  · rw [side_eq]
    have h0 : G (path v) c.1 ≠ 0 := fun h => by rw [F.flat h] at h1; cases h1
    obtain ⟨I, hI⟩ := jump_at g hv F.cut.lt h0
    refine use f _ (hle.mono fun j hj => ⟨le_rfl, hj⟩) (lim_before g hv F.cut.lt h0 hI le_rfl tf ?_ _)
    filter_upwards [F.at_jump g hv h0 hI] with j hj
    rw [hj, h1]; simp

/-- **The limit of a window.** -/
theorem win_limit (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (F : Fit p ω a v f c) (F' : Fit p ω a v f' c')
    (hle : ∀ᶠ j in atTop, f j ≤ f' j) (s : F14.Side) :
    Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (lowLim (path v) s c c')) := by
  have W : Win p ω a v f f' c.1 c'.1 := ⟨F.cut, F'.cut, hle⟩
  obtain ⟨l, -, hl⟩ := mn_limit g hv hF W (num s)
  have hb := below g hv hF F F' hle s hl
  have hbd : BddBelow (lowSet (path v) s c c') := ⟨l, hb⟩
  suffices H : ∃ x ∈ closure (lowSet (path v) s c c'), x = l by
    obtain ⟨x, hx, rfl⟩ := H
    have hne : (lowSet (path v) s c c').Nonempty := closure_nonempty_iff.1 ⟨_, hx⟩
    rwa [lowLim, le_antisymm (closure_minimal (t := Ici (sInf (lowSet (path v) s c c'))) (fun y hy => csInf_le hbd hy) isClosed_Ici hx)
      (le_csInf hne hb)]
  obtain ⟨i, hi⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' (num s)
  have hi' := hle.mono hi
  have hU : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  set U : Ultrafilter ℕ := Ultrafilter.of atTop
  have u1 : ∀ᶠ j in U, f j ≤ i j := hU (hi'.mono fun j h => h.1)
  have u2 : ∀ᶠ j in U, i j ≤ f' j := hU (hi'.mono fun j h => h.2.1)
  obtain ⟨θ, x, h1, h2, hθ, S, h4, -⟩ := seen g hv hF W (num s) hU u1 u2
  refine ⟨x, ?_, tendsto_nhds_unique (h4.congr' (hU (hi'.mono fun j h => by simp only [h.2.2]))) (hl.mono_left hU)⟩
  by_cases h0 : G (path v) θ = 0
  · refine subset_closure (.inl ⟨θ, h1, h2, ?_, by rw [side_eq, S.flat h0]⟩)
    rintro rfl
    exact F'.flat h0
  · obtain ⟨I, hI⟩ := jump_at g hv hθ h0
    rcases S.jump h0 I hI with ⟨q1, rfl⟩ | ⟨q1, rfl⟩
    · rcases h1.eq_or_lt with rfl | hlt
      · refine subset_closure (.inr ⟨?_, h2, by rw [side_eq]⟩)
        obtain ⟨j, r1, r2, r3⟩ := (q1.and (u1.and (hU (F.at_jump g hv h0 hI)))).exists
        by_contra hc
        rw [ite_eq_left (by simpa using hc)] at r3
        omega
      · have : NeBot (𝓝[<] θ) := P143.leftNeBot (zero_le.trans_lt hlt)
        refine mem_closure_of_tendsto (P1311.cd_left (path v) (num s) θ) ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
        exact .inl ⟨r, hr.1.le, hr.2.le.trans h2, fun e => absurd e (hr.2.trans_le h2).ne, by rw [side_eq]; rfl⟩
    · refine subset_closure (.inl ⟨θ, h1, h2, ?_, by rw [side_eq]⟩)
      rintro rfl
      obtain ⟨j, r1, r2, r3⟩ := (q1.and (u2.and (hU (F'.at_jump g hv h0 hI)))).exists
      by_contra hc
      rw [ite_eq_right hc] at r3
      omega

/-- A window in the wrong order has the limit 0. -/
theorem wrong_order (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (F : Fit p ω a v f c) (F' : Fit p ω a v f' c')
    (hlt : ∀ᶠ j in atTop, f' j < f j) (s : F14.Side) : lowLim (path v) s c c' = 0 := by
  have tf := F.cut.fin.tendsto g hv
  have tf' := F'.cut.fin.tendsto g hv
  have hle : c'.1 ≤ c.1 := by
    by_contra hn
    obtain ⟨j, h1, h2⟩ := (hlt.and (lt_ev g tendsto_id tf tf' (NNReal.coe_lt_coe.2 (not_le.1 hn)))).exists
    exact lt_asymm h1 h2
  have key : c.1 ≤ c'.1 → c.2 = true ∧ c'.2 = false := by
    intro h
    have e : c'.1 = c.1 := le_antisymm hle h
    have C' : P1644.Cut p ω a v f' c.1 := e ▸ F'.cut
    by_cases h0 : G (path v) c.1 = 0
    · obtain ⟨j, hj⟩ := hlt.exists
      exact absurd (F.cut.same_flat C' h0 j) hj.ne'
    · obtain ⟨I, hI⟩ := jump_at g hv F.cut.lt h0
      obtain ⟨j, h1, h2, h3⟩ := (hlt.and ((F.at_jump g hv h0 hI).and (F'.at_jump g hv (e ▸ h0) (e ▸ hI)))).exists
      rw [h2, h3] at h1
      cases h4 : c.2 <;> cases h5 : c'.2 <;> simp [h4, h5] at h1 ⊢
  have : lowSet (path v) s c c' = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x (⟨r, h1, h2, h3, -⟩ | ⟨h1, h2, -⟩)
    · have h4 := h3 (le_antisymm h2 (hle.trans h1))
      rw [(key (h1.trans h2)).2] at h4
      cases h4
    · rw [(key h2).1] at h1; cases h1
  rw [lowLim, this, Real.sInf_empty]

/-- **`P1645.Gap1`.** -/
theorem Gap1_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1645.Gap1 := by
  intro Ω _ p hp hm h
  filter_upwards [set3_ae hT hF hp hm] with z S hadm n a v hv hf
  have g := S.ready.base
  refine ⟨fun t ht => (fit_all S hv hf hadm ht).choose_spec.2.1, fun s t u ht hu => ?_⟩
  obtain ⟨f, C, -, e⟩ := fit_all S hv hf hadm ht
  obtain ⟨f', C', -, e'⟩ := fit_all S hv hf hadm hu
  have ev : ∀ᶠ j in atTop, lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s j = mn p z.1 a f f' (num s) j := by
    filter_upwards [call_ev g hv, hf, e, e'] with j ⟨c, r0⟩ r r1 r2
    simp only [lowAt, r1.1, r2.1]
    rw [low_mn (r.trans r0) r r2.2 s]
  have goal : Tendsto (fun j => (mn p z.1 a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h z.2 (path v) s t u)) := by
    by_cases hlt : ∃ᶠ j in atTop, f' j < f j
    · have h1 := P1513.order_persist g hv C'.cut.fin C.cut.fin hlt
      rw [limLow, wrong_order g hv C C' h1 s]
      refine tendsto_const_nhds.congr' (h1.mono fun j hj => ?_)
      have : mn p z.1 a f f' (num s) j = 0 := by
        refine Nat.sInf_eq_zero.2 (.inr (eq_empty_of_forall_notMem ?_))
        rintro k ⟨i, h3, h4, -⟩
        omega
      simp [this]
    · exact win_limit g hv (S.fine a v hv) C C' ((not_frequently.1 hlt).mono fun j hj => not_lt.1 hj) s
  exact goal.congr' (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])

end CriticalFK.P1674
#print axioms CriticalFK.P1674.Gap1_of
