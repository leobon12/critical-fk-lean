import CriticalFK.P2100Slot

/-! P2100: `P2012.Gap5`: the rim of the disk in use tends to the gate, near and far from the label. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2100
open I01 P579 P1491 P2012 P2013

variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}
  (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X)
  {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
  (F : Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l)
  {j : ℕ} {c : S05.PinchDisk S05.D} (hP : Pc X j c (sideOf e.half.coordinate))

/-- The place of the label on the rim, in the order of the slots. -/
def spot (e : PassageCase) (τ : ℚ) (s : ℝ) (X : S48.StepData) (c : S05.PinchDisk S05.D) : ℝ :=
  let a := sideOf e.half.coordinate
  if S48.forward c then mid τ s X a - lowEnd X.branch a c.time else lowEnd X.branch a c.time + c.perimeter - mid τ s X a

theorem side_eq {st : F14.Step} {a : Fin 2} (hs : S08.continuumSide st.side = sideOf a) : st.side = if a = 0 then .left else .right := by
  unfold sideOf at hs
  split_ifs at hs ⊢ <;> cases hst : st.side <;> rw [hst] at hs <;> first | rfl | cases hs

include S C F hP in
/-- **The slot of the label tends to the place of the label.** -/
theorem label_slot (hσ : ∀ n, σ j n = ((w n).2.aperture e (ρ n)).step) {g : ℝ} (hg : 0 < g)
    (h1 : lowEnd X.branch (sideOf e.half.coordinate) c.time + g ≤ mid τ s X (sideOf e.half.coordinate))
    (h2 : mid τ s X (sideOf e.half.coordinate) + g ≤ lowEnd X.branch (sideOf e.half.coordinate) c.time + c.perimeter) :
    Tendsto (fun n => ((((w n).2.trace.apertureSlot ((w n).2.aperture e (ρ n)).step ((w n).2.trace.label (w n).2.base e.half.coordinate)).getD 0 : ℕ) : ℝ) /
      ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U (𝓝 (spot e τ s X c)) := by
  set a := sideOf e.half.coordinate with ha
  have P0 : 0 < c.perimeter := hP.2.jordan.1
  have hk0 := F.pos
  have hv : (0 < S07.sideJump X.path a c.time ∧ S07.sideLeft X.path a c.time = lowEnd X.branch a c.time ∧ S07.sideJump X.path a c.time = c.perimeter) ∨
      (S07.sideJump X.path a c.time < 0 ∧ S07.sideLeft X.path a c.time = lowEnd X.branch a c.time + c.perimeter ∧ S07.sideJump X.path a c.time = -c.perimeter) := by
    rcases hc : c.positive with _ | _
    · obtain ⟨g1, g2⟩ := low_neg hP.2 hc
      obtain ⟨g3, g4⟩ := hP.2.neg hc
      refine .inr ⟨g4, by rw [g1]; exact g2, ?_⟩
      unfold S07.sideJump
      change S07.sideLeft X.path a c.time = S07.sidePath X.path a c.time + c.perimeter at g2
      linarith
    · obtain ⟨g1, g2⟩ := low_pos hP.2 hc
      obtain ⟨g3, g4⟩ := hP.2.posi hc
      exact .inl ⟨g4, g1.symm, g3.symm⟩
  have hf : (S48.forward c = true) ↔ (0 < S07.sideJump X.path a c.time ↔ e.half.coordinate = 0) := by
    have q1 : c.positive = true ↔ 0 < S07.sideJump X.path a c.time := hP.2.pos
    have q2 := hP.2.side
    rw [← q1]
    unfold S48.forward
    rw [← q2]
    change (S07.toBool (sideOf e.half.coordinate) != c.positive) = true ↔ _
    unfold sideOf
    by_cases h0 : e.half.coordinate = 0 <;> cases c.positive <;> simp [h0, S07.toBool]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, 20 * (c.perimeter + 2) * δ = min ε g :=
    ⟨min ε g / (20 * (c.perimeter + 2)), by positivity, by field_simp⟩
  have hK : Tendsto (fun n => 1 / (((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ))) U (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds F.lim
  filter_upwards [F.ultra (S.traced.jump j c hP.1 δ δ0), hK.eventually (gt_mem_nhds δ0),
    ((Metric.tendsto_nhds.1 (P2098.base_side S F C .left)) δ δ0), ((Metric.tendsto_nhds.1 (P2098.base_side S F C .right)) δ δ0)] with n k1 k2 k3 k4
  obtain ⟨-, ⟨a', ha', st, b, w1, w2, w3, -, -, w4, w5, w6, w7⟩, -⟩ := k1
  obtain rfl : a' = a := P2013.toBool_inj (ha'.trans hP.2.side.symm)
  have k5 : |len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n st.side (w n).2.base - mid τ s X a| < δ := by
    rw [← w3]
    cases st.side
    exacts [k3, k4]
  have hs := side_eq w3
  have hix : idx st.side = e.half.coordinate := by
    rw [hs]
    rcases Fin.exists_fin_two.1 ⟨e.half.coordinate, rfl⟩ with h0 | h0 <;> rw [h0] <;> rfl
  have k6 : len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n st.side (σ j n) = (b.get st.side : ℝ) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ) := by
    unfold len P187.sd; rw [← P187.ht_eq w2 st.side]; simp
  rw [← k6] at w6
  rw [Flow.len_zero] at k5 w6
  rw [hix] at k5 w6
  have w1' : (w n).2.trace.steps[σ j n]?.map Prod.fst = some st := by
    rw [← List.getElem?_map]; exact w1
  obtain ⟨x, hx, hx'⟩ := slot_near (b := (w n).2.base) (a := e.half.coordinate) (P := c.perimeter) (g := g) (lo := lowEnd X.branch a c.time)
    (z := mid τ s X a) w1' hs (hk0 n) k2 (L := S07.sideLeft X.path a c.time) (by
      rw [abs_lt] at k5 w6 ⊢
      rw [Int.cast_sub, sub_div]
      constructor
      · have := k5.1; have := w6.2
        simp only [drawnMain, drawTrace] at *
        linarith
      · have := k5.2; have := w6.1
        simp only [drawnMain, drawTrace] at *
        linarith) w4 w5 w7 hv h1 h2 hg (hδ.trans_le (min_le_right _ _))
  rw [← hσ n, hx, Real.dist_eq]
  refine lt_of_eq_of_lt ?_ (hx'.trans_le (hδ.trans_le (min_le_left _ _)))
  unfold spot
  simp only [Option.getD_some, hf]
  rfl

include S C F hP in
/-- **Every sequence of slots of the rim in use tends to a position of the aperture**, and its cyclic distance from the slot of the label to the
cyclic distance of the heights. -/
theorem rim_limit (hσ : ∀ n, σ j n = ((w n).2.aperture e (ρ n)).step) {g : ℝ} (hg : 0 < g)
    (h1 : lowEnd X.branch (sideOf e.half.coordinate) c.time + g ≤ mid τ s X (sideOf e.half.coordinate))
    (h2 : mid τ s X (sideOf e.half.coordinate) + g ≤ lowEnd X.branch (sideOf e.half.coordinate) c.time + c.perimeter)
    {A : ℕ → Set ℕ} {q : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val}
    (hq : ∀ᶠ n in U, q n ∈ usedArc red e (ρ n) (w n).2 (J n) (A n)) :
    ∃ r ∈ Icc (bef X.branch (sideOf e.half.coordinate) c.time) (aft X.branch (sideOf e.half.coordinate) c.time),
      Tendsto (fun n => h n (q n)) U (𝓝 (view (S09.branchPoint X.branch (sideOf e.half.coordinate) r))) ∧
      |ht X.branch (sideOf e.half.coordinate) r - mid τ s X (sideOf e.half.coordinate)| ≤ c.perimeter - g ∧
      ∃ m : ℕ → ℕ, (∀ᶠ n in U, m n ∈ A n) ∧ Tendsto (fun n => (m n : ℝ) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U
        (𝓝 (min |ht X.branch (sideOf e.half.coordinate) r - mid τ s X (sideOf e.half.coordinate)|
          (c.perimeter - |ht X.branch (sideOf e.half.coordinate) r - mid τ s X (sideOf e.half.coordinate)|))) := by
  have hx := label_slot S C F hP hσ hg h1 h2
  set a := sideOf e.half.coordinate with ha
  set x : ℕ → ℕ := fun n => ((w n).2.trace.apertureSlot ((w n).2.aperture e (ρ n)).step ((w n).2.trace.label (w n).2.base e.half.coordinate)).getD 0 with hxd
  have hP0 : 0 < c.perimeter := hP.2.jordan.1
  have hk0 := F.pos
  have fol := S.traced.follows_kid S.clock hP.1
  set K : ∀ n, EmbeddedDisk (ST1.representative (J n).sample.1) := fun n => (drawnMain red (w n).2 (J n)).child (σ j n) with hK
  have hused : ∀ n, usedDisk red e (ρ n) (w n).2 (J n) = K n := fun n => by rw [hK]; dsimp only; rw [hσ n]; rfl
  -- a slot for every point
  have ex : ∀ n, ∃ i, q n ∈ usedArc red e (ρ n) (w n).2 (J n) (A n) → i < (K n).filling.1 ∧ cyc (K n).filling.1 (x n) i ∈ A n ∧ q n ∈ (K n).slotTrace i := fun n => by
    by_cases h3 : q n ∈ usedArc red e (ρ n) (w n).2 (J n) (A n)
    · have h4 := h3
      unfold usedArc at h4
      rw [hused n] at h4
      unfold EmbeddedDisk.arc at h4
      obtain ⟨i, ⟨h5, h6⟩, h7⟩ := mem_iUnion₂.1 h4
      exact ⟨i, fun _ => ⟨h5, h6, h7⟩⟩
    · exact ⟨0, fun h4 => (h3 h4).elim⟩
  choose i hi using ex
  have hi := hq.mono fun n hn => hi n hn
  have hF : Tendsto (fun n => ((K n).filling.1 : ℝ) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U (𝓝 c.perimeter) :=
    Metric.tendsto_nhds.2 fun ε hε => Filter.Eventually.mono (F.ultra (S.traced.jump j c hP.1 ε hε)) fun n hn => hn.2.2.1
  -- the limit of the places
  obtain ⟨t, ht01, htl⟩ : ∃ t ∈ Icc (0:ℝ) 1, Tendsto (fun n => (i n : ℝ) / (K n).filling.1) U (𝓝 t) := by
    refine isCompact_Icc.ultrafilter_le_nhds' (U.map fun n => (i n : ℝ) / (K n).filling.1) ?_
    change ∀ᶠ n in (U : Filter ℕ), (i n : ℝ) / (K n).filling.1 ∈ Icc (0:ℝ) 1
    exact hi.mono fun n hn => frac_mem hn.1
  have hit : Tendsto (fun n => (i n : ℝ) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U (𝓝 (t * c.perimeter)) := by
    refine (htl.mul hF).congr' (hi.mono fun n hn => ?_)
    have : ((K n).filling.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hn.1; omega)
    exact div_mul_div_cancel₀ this
  have hhq : Tendsto (fun n => h n (q n)) U (𝓝 (turnCurve view c t)) := by
    have g1 : Tendsto (fun n => turnCurve view c ((i n : ℝ) / (K n).filling.1)) U (𝓝 (turnCurve view c t)) :=
      (fol.cont t ht01).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htl, hi.mono fun n hn => frac_mem hn.1⟩)
    refine g1.congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [F.ultra (fol.near ε hε), hi] with n g2 g3
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
    exact g2 _ g3.1 _ g3.2.2
  have hu : (if S48.forward c then t else 1 - t) * c.perimeter ∈ Icc 0 c.perimeter := by
    split_ifs
    · exact ⟨mul_nonneg ht01.1 hP0.le, by nlinarith [ht01.2]⟩
    · exact ⟨mul_nonneg (by linarith [ht01.2]) hP0.le, by nlinarith [ht01.1]⟩
  obtain ⟨r, hr, r1, r2⟩ := place S.traced.geometry.2.2.1 hP.2 hu
  have hdist : |ht X.branch a r - mid τ s X a| = |t * c.perimeter - spot e τ s X c| := by
    rw [r2]; unfold spot
    dsimp only
    rw [← ha]
    split_ifs
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring
  have hsp : g ≤ spot e τ s X c ∧ spot e τ s X c ≤ c.perimeter - g := by
    unfold spot; dsimp only; rw [← ha]
    split_ifs <;> constructor <;> linarith
  have htP : 0 ≤ t * c.perimeter ∧ t * c.perimeter ≤ c.perimeter := ⟨mul_nonneg ht01.1 hP0.le, by nlinarith [ht01.2]⟩
  refine ⟨r, hr, ?_, ?_, fun n => cyc (K n).filling.1 (x n) (i n), hi.mono fun n hn => hn.2.1, ?_⟩
  · rw [r1]; exact hhq
  · rw [hdist, abs_le]; constructor <;> linarith [hsp.1, hsp.2, htP.1, htP.2]
  · rw [hdist]
    have g1 := (hit.sub hx).abs
    refine (g1.min (hF.sub g1)).congr' ?_
    have hlt : ∀ᶠ n in U, (x n : ℝ) / (((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) < ((K n).filling.1 : ℝ) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ) := hx.eventually_lt hF (by linarith [hsp.2])
    filter_upwards [hi, hlt] with n g2 g3
    have g4 : x n < (K n).filling.1 := by exact_mod_cast (div_lt_div_iff_of_pos_right (hk0 n)).1 g3
    rw [cyc_eq g2.1, Nat.mod_eq_of_lt g4, ← min_div_div_right (hk0 n).le, sub_div, ← sub_div, abs_div, abs_of_pos (hk0 n)]

/-- **The gate is the aperture of the disk in use**, and the label lies deep inside. -/
theorem gate_read (S : Stage red d e ρ w J h τ s X view σ) {g₀ g₁ : ℝ} (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) (hh : e.hasHelper = true) :
    ∃ j c, Pc X j c (sideOf e.half.coordinate) ∧ (∀ n, σ j n = ((w n).2.aperture e (ρ n)).step) ∧
      (∀ r ∈ Icc (bef X.branch (sideOf e.half.coordinate) c.time) (aft X.branch (sideOf e.half.coordinate) c.time),
        r ∈ Icc 0 (en X.branch (sideOf e.half.coordinate)) ∧ Gate (half e) g₀ g₁ (sideOf e.half.coordinate) r) ∧
      lowEnd X.branch (sideOf e.half.coordinate) c.time + 10 * DD e s ≤ mid τ s X (sideOf e.half.coordinate) ∧
      mid τ s X (sideOf e.half.coordinate) + 10 * DD e s ≤ lowEnd X.branch (sideOf e.half.coordinate) c.time + c.perimeter := by
  obtain ⟨j, c, hc, hσ, u1, u2⟩ := D.used hh
  have hb := S.traced.geometry.2.2.1
  have hk : half e = some (sideOf e.half.coordinate, e.half.forward) := by
    have h0 : e.kind ≠ .none := fun h0 => by simp [PassageCase.hasHelper, h0] at hh
    unfold half; rw [ite_eq_right h0]
  obtain ⟨t1, t2⟩ := P142.height_tips (a := sideOf e.half.coordinate) hb.1 hc.2.jump.2.1
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 hc.2.jump
  have hDD : 0 < DD e s := by obtain ⟨v0, v1⟩ := S.nums; linarith
  refine ⟨j, c, hc, hσ, fun r hr => ⟨⟨by linarith [hr.1], hr.2.trans b3.le⟩, ⟨_, hk⟩, ?_⟩, ?_⟩
  · cases hf : e.half.forward
    · obtain ⟨e0, e1⟩ := u1 hf
      rw [e0, e1, uIcc_of_le b2.le]; exact hr
    · obtain ⟨e1, e0⟩ := u2 hf
      rw [e0, e1, uIcc_of_ge b2.le]; exact hr
  · cases hf : e.half.forward
    · obtain ⟨e0, e1⟩ := u1 hf
      obtain ⟨-, -, k3, k4, k5, -⟩ := D.past _ (hf ▸ hk)
      have k5 := k5 g₁ ⟨le_rfl, k3⟩
      rw [e0, ht, t1] at k4; rw [e1, ht, t2] at k5
      rcases hp : c.positive with _ | _
      · have := (hc.2.neg hp).2; unfold S07.sideJump at this; exfalso; linarith
      · obtain ⟨g1, g2⟩ := low_pos hc.2 hp
        rw [g1, ← g2]; exact ⟨by linarith, k5⟩
    · obtain ⟨e1, e0⟩ := u2 hf
      obtain ⟨-, -, k3, k4, k5, -⟩ := D.future _ (hf ▸ hk)
      have k5 := k5 g₁ ⟨k3, le_rfl⟩
      rw [e0, ht, t2] at k4; rw [e1, ht, t1] at k5
      rcases hp : c.positive with _ | _
      · obtain ⟨g1, g2⟩ := low_neg hc.2 hp
        rw [g1, ← g2]; exact ⟨by linarith, k5⟩
      · have := (hc.2.posi hp).2; unfold S07.sideJump at this; exfalso; linarith

/-- **The rim of the disk in use.** -/
theorem Gap5_of : CriticalFK.P2012.Gap5 := by
  intro red d e ρ w J h τ s X view σ g₀ g₁ S C D hh κ hκ hκD
  have hne : ∀ n, Nonempty (ST1.FlagSphere (ST1.representative (J n).sample.1).1.val) := fun n =>
    ⟨(slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state 0) 0).some⟩
  obtain ⟨j, c, hP, hσ, hgate, h1, h2⟩ := gate_read S D hh
  have hDD : 0 < 10 * DD e s := by obtain ⟨v0, v1⟩ := S.nums; linarith
  have unit : ∀ {U : Ultrafilter ℕ} {l}, Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l →
      Tendsto (fun n => κ * (e.regime.v : ℝ) * unitPerimeter (ρ n) / (drawnMain red (w n).2 (J n)).trace.perimeter) U (𝓝 (κ * vv e s)) := fun F => by
    have := F.unit_ratio.const_mul (κ * (e.regime.v : ℝ))
    rw [show κ * (e.regime.v : ℝ) * (1 / s) = κ * vv e s by unfold vv; ring] at this
    exact this.congr fun n => by ring
  constructor
  · refine tends_of fun U hU q hq => ?_
    obtain ⟨l, F⟩ := P2098.flow S hU
    obtain ⟨r, hr, r1, r2, m, m1, m2⟩ := rim_limit S C F hP hσ hDD h1 h2 hq
    refine ⟨_, mem_image_of_mem _ (mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨(hgate r hr).1, (hgate r hr).2, ?_⟩⟩), r1⟩
    have h3 := le_of_tendsto_of_tendsto m2 (unit F) (m1.mono fun n hn => div_le_div_of_nonneg_right hn (F.pos n).le)
    rcases min_le_iff.1 h3 with h4 | h4
    · exact h4
    · linarith
  · refine tends_of fun U hU q hq => ?_
    obtain ⟨l, F⟩ := P2098.flow S hU
    obtain ⟨r, hr, r1, r2, m, m1, m2⟩ := rim_limit S C F hP hσ hDD h1 h2 hq
    refine ⟨_, mem_image_of_mem _ (mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨(hgate r hr).1, (hgate r hr).2, ?_⟩⟩), r1⟩
    have h3 := le_of_tendsto_of_tendsto (unit F) m2 (m1.mono fun n hn => div_le_div_of_nonneg_right hn (F.pos n).le)
    exact h3.trans (min_le_left _ _)

end CriticalFK.P2100
