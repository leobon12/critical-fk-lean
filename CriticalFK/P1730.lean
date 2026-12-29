import CriticalFK.P1730Face
import CriticalFK.P1730Pin
import CriticalFK.P1730Limit
import CriticalFK.P1702Plan
import CriticalFK.P263Tours

/-! P1730: `P1702.Gap3`. The placed loop around the disk at a positive address below a root converges to the rim of its limit cell: at the time
`t` it is near the point of the rim with label `1 - t`. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1730
open I01 S48 P1637 P1480 P660

theorem address_snoc (s : Bool) (b : List ℕ) (i : ℕ) : sideAddress s (b ++ [i]) = P873.child (sideAddress s b) i := by
  cases s <;> cases b <;> simp [sideAddress, P873.child]

/-- A positive child was cut off by a face step of its parent. -/
theorem step_of_child {x : PalmSample} {A : S12.Address} {i : ℕ} {c} (hc : finiteCaller x (P873.child A i) = some c)
    (hp : c.positive = true) : ∃ l z ev side runs, requestState x A l = some z ∧ (requestTrace x A)[l]? = some ev ∧
      ev.step = .face side runs ∧ c = freshCaller x.2.1 ev.child true := by
  have hc' := hc
  rw [P873.finiteCaller_child] at hc'
  obtain ⟨d, hd, hci⟩ := Option.bind_eq_some_iff.1 hc'
  have hm := List.mem_of_getElem? hci
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at hm
  rcases hm with ⟨ev, hev, rfl⟩ | hm
  · cases hs : ev.step with
    | bridge s j =>
      exfalso
      unfold detachedCaller at hp
      rw [hs] at hp
      dsimp only at hp
      split_ifs at hp <;> simp [freshCaller] at hp
    | face side runs =>
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hev
      have ht : requestTrace x A = callerTrace x.2.1 d := P1480.trace_eq hd
      obtain ⟨z, hz⟩ : ∃ z, requestState x A l = some z := by
        simp only [requestState, hd, Bind.bind, Option.bind]
        split_ifs with h0
        · exact ⟨_, rfl⟩
        · have : l - 1 < (callerTrace x.2.1 d).length := by
            have := (List.getElem?_eq_some_iff.1 hl).1; omega
          exact ⟨_, by rw [List.getElem?_eq_getElem this]; rfl⟩
      exact ⟨l, z, ev, side, runs, hz, ht ▸ hl, hs, by simp [detachedCaller, hs]⟩
  · exfalso
    unfold terminalCaller at hm
    cases ht : d.target x.2.1 with
    | none => simp [ht] at hm
    | some t =>
      simp only [ht, Bind.bind, Option.bind] at hm
      split_ifs at hm
      cases hm
      cases hp

/-- A net of pins, after the rotation and the reflection. -/
theorem pin_window {f : ℕ → ℝ} {p : ℕ → Prop} {m c d : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, f (n + 1) ∈ Ioo u v ∧ p n) (left : Bool) (h0 : 0 ≤ c) (h1 : c < d) (h2 : d ≤ 1) :
    ∃ n, (f (n + 1) ∈ Ioo (0 : ℝ) 1 ∧ p n) ∧ turnTo left (Int.fract (f (n + 1) + m)) ∈ Ioo c d := by
  cases left
  · obtain ⟨u, v, a1, a2, a3, a4⟩ := fract_window hm h0 h1 h2
    obtain ⟨n, hn, hp⟩ := hf u v a1 a2 a3
    exact ⟨n, ⟨⟨a1.trans_lt hn.1, hn.2.trans_le a3⟩, hp⟩, a4 _ hn⟩
  · obtain ⟨u, v, a1, a2, a3, a4⟩ := fract_window hm (c := 1 - d) (d := 1 - c) (by linarith) (by linarith) (by linarith)
    obtain ⟨n, hn, hp⟩ := hf u v a1 a2 a3
    refine ⟨n, ⟨⟨a1.trans_lt hn.1, hn.2.trans_le a3⟩, hp⟩, ?_⟩
    obtain ⟨b1, b2⟩ := a4 _ hn
    change 1 - _ ∈ _
    exact ⟨by linarith, by linarith⟩

theorem turn_dist (left : Bool) (a b : ℝ) : |turnTo left a - turnTo left b| = |a - b| := by
  cases left
  · rfl
  · change |(1 - a) - (1 - b)| = _
    rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]

theorem turn_mem (left : Bool) {a : ℝ} (h : a ∈ Icc (0 : ℝ) 1) : turnTo left a ∈ Icc (0 : ℝ) 1 := by
  cases left
  · exact h
  · exact ⟨by change 0 ≤ 1 - a; linarith [h.2], by change 1 - a ≤ 1; linarith [h.1]⟩

section ready
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω} {Φ : FanSpace T Z}
  {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- From some size on the disk at a positive address below a root was cut off by a face step of its parent, always on the same side, and
the outer length of this step converges. -/
theorem faces_exist (h : P1702.Ready Φ x q e y) (hb : RingBalance (P1702.oneOf Φ x q e y) ()) (s : Bool) {b : List ℕ} {i : ℕ}
    (hp : Φ.positive ((q y).2.2 s) (b ++ [i]) = true) :
    ∃ (left : Bool) (R : ∀ j, RingPanel (ST1.representative (x.primary.finite j y).2.1.1.1)) (ρ : ℝ), 0 < ρ ∧
      (∀ᶠ j in atTop, FaceAt (x.primary.finite j y) (sideAddress s b) (sideAddress s (b ++ [i])) (R j) left) ∧
      Tendsto (fun j => ((R j).outer : ℝ) / x.primary.scale j) atTop (𝓝 ρ) := by
  set z := (q y).2.2 s
  have hP := h.seen.1
  have hr := h.seen.2.2.1
  set ρ := (q y).2.1 * Φ.size z (b ++ [i]) with hρd
  have hρ : 0 < ρ := mul_pos hr (P660.size_pos (h.fine s).step (b ++ [i]) [])
  have near : ∀ ε > 0, ∀ᶠ j in atTop, ∃ c, finiteCaller (x.primary.finite j y) (sideAddress s (b ++ [i])) = some c ∧
      CallerNear Φ ε (x.primary.scale j) (pairAreaUnit (x.primary.scale j)) (q y).2.1 (x.primary.finite j y).2.1 (x.primary.placement y j)
        (S08.closureExtension (e y s)) c z (b ++ [i]) True := fun ε hε => (h.seen.2.2.2.2.1 ε hε).2 s (b ++ [i])
  have key : ∀ᶠ j in atTop, ∃ R, FaceAt (x.primary.finite j y) (sideAddress s b) (sideAddress s (b ++ [i])) R (!Φ.rightward z (b ++ [i])) := by
    filter_upwards [near ρ hρ] with j ⟨c, h1, h2⟩
    obtain ⟨l, zz, ev, side, runs, a1, a2, a3, rfl⟩ := step_of_child (address_snoc s b i ▸ h1) (h2.2.2.2.2.1.trans hp)
    obtain ⟨hev, hz⟩ := P872.request_step a1 a2
    have hpos : 0 < ev.child.filling.1 := by
      have h3 : |(ev.child.filling.1 : ℝ) / x.primary.scale j - ρ| < ρ := h2.1
      have h4 : 0 < (ev.child.filling.1 : ℝ) / x.primary.scale j := by linarith [(abs_lt.1 h3).1]
      have h5 := (div_pos_iff_of_pos_right (hP j)).1 h4
      exact_mod_cast h5
    have hdir : (true && physicalDirection (x.primary.finite j y).2.1 ev.child.outerFlag) = Φ.rightward z (b ++ [i]) :=
      h2.2.2.2.2.2.1 (by simp)
    have hs := face_side hz hev a3 hpos
    refine ⟨_, l, zz, ev, runs, a1, a2, ?_, h1, rfl, ?_, hpos⟩
    · rw [a3, ← hdir, hs]
      generalize physicalDirection (x.primary.finite j y).2.1 ev.child.outerFlag = β
      cases β <;> rfl
    · obtain ⟨-, -, h6, -⟩ := P1351.panel_face a3 hev
      exact h6
  let R : ∀ j, RingPanel (ST1.representative (x.primary.finite j y).2.1.1.1) := fun j =>
    if hj : ∃ R, FaceAt (x.primary.finite j y) (sideAddress s b) (sideAddress s (b ++ [i])) R (!Φ.rightward z (b ++ [i]))
      then hj.choose else emptyPanel _
  have hR : ∀ᶠ j in atTop, FaceAt (x.primary.finite j y) (sideAddress s b) (sideAddress s (b ++ [i])) (R j) (!Φ.rightward z (b ++ [i])) := by
    filter_upwards [key] with j hj
    change FaceAt _ _ _ (dite _ _ _) _
    rw [dite_eq_left hj]
    exact hj.choose_spec
  refine ⟨_, R, ρ, hρ, hR, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [hR, near (ε / 2) (half_pos hε), hb (sideAddress s b) (ε / 2) (half_pos hε)] with j ⟨l, zz, ev, runs, a1, a2, a3, a4, _, a6, _⟩ ⟨c, h1, h2⟩ h3
  cases Option.some.inj (h1.symm.trans a4)
  obtain ⟨hev, -⟩ := P872.request_step a1 a2
  have h4 : |(runs.length : ℝ) - runs.sum| < ε / 2 * x.primary.scale j := h3 ev (List.mem_of_getElem? a2) _ runs a3
  have h5 : |(ev.child.filling.1 : ℝ) / x.primary.scale j - ρ| < ε / 2 := h2.1
  rw [(P1172.event_face hev a3).2.1] at h4
  have h6 : |(runs.length : ℝ) / x.primary.scale j - ev.child.filling.1 / x.primary.scale j| < ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos (hP j), div_lt_iff₀ (hP j)]; exact h4
  rw [Real.dist_eq, a6]
  linarith [abs_sub_le ((runs.length : ℝ) / x.primary.scale j) (ev.child.filling.1 / x.primary.scale j) ρ]

/-- **The convergence at one address.** -/
theorem child_near (h : P1702.Ready Φ x q e y) (s : Bool) {b : List ℕ} {i : ℕ} (hp : Φ.positive ((q y).2.2 s) (b ++ [i]) = true)
    {l : ST3.Loop} (hl : l.IsSimple)
    (ht : l.trace = S08.closureExtension (e y s) '' (Φ.view ((q y).2.2 s) (b ++ [i]) '' sphere 0 1)) :
    Tendsto (fun j => ST3.dLoop (P1702.placedLoop x y j (P1702.around (x.primary.finite j y) (sideAddress s (b ++ [i])))) l) atTop (𝓝 0) := by
  obtain ⟨-, -, hring, hbal, hsl⟩ := P1179.one_mesh_iff.1 h.mesh
  obtain ⟨left, R, ρ, hρ, hF, hRρ⟩ := faces_exist h hbal s hp
  obtain ⟨hWc, ζ, rfl, hζ⟩ := rim_loop h s hp hl ht
  have hfr := positive_fresh hp
  set z := (q y).2.2 s with hzd
  set a := b ++ [i] with had
  set W := rimAt Φ (e y s) z a
  have hP := h.seen.1
  have hPt := h.seen.2.1
  have hside : P661.sideOf (sideAddress s a) = (s, a) := by cases s <;> cases a <;> rfl
  refine Metric.tendsto_nhds.2 fun ε₀ hε₀ => ?_
  set ε := ε₀ / 4 with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hWu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hWc.continuousOn) ε hε
  obtain ⟨σ, hσ, hmesh⟩ := (hring ε hε).2 (sideAddress s b)
  set r := min δ (σ / (12 * ρ)) with hrd
  have hr : 0 < r := lt_min hδ (by positivity)
  -- the net of pins
  let X : ℕ → ℝ := fun n => Int.fract (Φ.marks z a (n + 1) + Φ.marks z a 0)
  let Pin : ℕ → Prop := fun n => ∀ᶠ j in atTop, ∀ w ∈ P1377.targetCell (P1702.oneOf Φ x q e y) (sideAddress s a) n j, dist w (W (X n)) < ε
  let N := {n : ℕ // Φ.marks z a (n + 1) ∈ Ioo (0 : ℝ) 1 ∧ Pin n}
  obtain ⟨F, hF1, hF2⟩ := finite_net zero_lt_one hr (fun n : N => turnTo left (X n.1)) (fun c d h1 h2 h3 => by
    obtain ⟨n, k1, k2⟩ := pin_window (p := Pin) ((h.fine s).side.marks.1 a 0) (fun u v g1 g2 g3 =>
      edge_pinned (L := P1702.seenLimit Φ x q e y) h.start (h.fine s) (h.good s) h.seen.2.2.2.2.1 hfr g1 g2 g3 hε) left h1 h2 h3
    exact ⟨⟨n, k1⟩, k2⟩)
  have hXm : ∀ n, X n ∈ Icc (0 : ℝ) 1 := fun n => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hOt : Tendsto (fun j => ((R j).outer : ℝ)) atTop atTop :=
    (hRρ.pos_mul_atTop hρ hPt).congr fun j => div_mul_cancel₀ _ (hP j).ne'
  have htrack : ∀ᶠ j in atTop, ∀ n ∈ F, ∃ o < (R j).outer, |(o : ℝ) / (R j).outer - turnTo left (X n.1)| < r ∧
      ∃ w ∈ x.primary.placement y j '' (R j).slice o (o + 1), dist w (W (X n.1)) < ε := by
    refine (Finset.eventually_all F).2 fun n hn => ?_
    have hX0 : 0 < X n.1 := by
      obtain ⟨y1, y2⟩ := hF1 n hn
      cases left
      · exact y1
      · have : 1 - X n.1 < 1 := y2
        linarith
    have hT := entry_track (B := sideAddress s a) (R := R) (left := left) (n := n.1) (X := X n.1) h.start h.seen hsl hρ hRρ
      (by rw [hside]; exact hfr) hF (by rw [hside]; exact n.2.1) (by rw [hside]) hX0 hr
    filter_upwards [hT, n.2.2] with j ⟨o, o1, o2, o3, w, hw⟩ g
    exact ⟨o, o1, o2, w, o3 hw, g w hw⟩
  set κ := r * ρ / 8 with hκ
  filter_upwards [htrack, hmesh, hF, (hsl κ (by positivity)).2 (sideAddress s b), hRρ.eventually (gt_mem_nhds (show ρ < 2 * ρ by linarith)),
    hRρ.eventually (lt_mem_nhds (half_lt_self hρ)), hOt.eventually_gt_atTop (6 / r), hPt.eventually_gt_atTop (2 / σ)] with j g1 g2 g3 g4 g5 g6 g7 g8
  have hPj := hP j
  have hO : (0 : ℝ) < (R j).outer := (by positivity : (0 : ℝ) < 6 / r).trans g7
  obtain ⟨η, n1, n2⟩ := face_loop g3 (E := κ * x.primary.scale j) (fun ev hev side runs hs lo hi k1 k2 => (g4 ev hev side runs hs lo hi k1 k2).le)
    (x.primary.placement y j)
  obtain ⟨m, zz, ev, runs, f1, f2, -, -, f3, -⟩ := g3
  have g2 : ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ σ * x.primary.scale j → Small ε (x.primary.placement y j '' (R j).slice lo hi) := by
    rw [f3]; exact g2 m zz ev f1 f2
  rw [div_lt_iff₀ hPj] at g5
  rw [lt_div_iff₀ hPj] at g6
  rw [div_lt_iff₀ hr] at g7
  rw [div_lt_iff₀ hσ] at g8
  have herr : (2 * (κ * x.primary.scale j) + 3) / (R j).outer ≤ r := by
    rw [div_le_iff₀ hO, hκ]
    nlinarith [mul_lt_mul_of_pos_left g6 hr]
  have hd0 : 0 ≤ ST3.dLoop (P1702.placedLoop x y j (P1702.around (x.primary.finite j y) (sideAddress s a))) (ST3.loopOf ζ) :=
    dist_nonneg (x := P1702.placedLoop x y j (P1702.around (x.primary.finite j y) (sideAddress s a))) (y := ST3.loopOf ζ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd0]
  change ST3.dLoop (ST3.loopOf (P1656.loopH _ _ _)) (ST3.loopOf ζ) < ε₀
  rw [← n1]
  refine (P263.dLoop_le_of_near η ζ (3 * ε) (by positivity) fun u => ?_).trans_lt (by rw [hεd]; linarith)
  obtain ⟨t, ht', rfl⟩ := AddCircle.eq_coe_Ico u
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht'.1, ht'.2.le⟩
  have ht2 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
  obtain ⟨o, o1, o2, o3⟩ := n2 t ht1
  obtain ⟨n, hn, k1⟩ := hF2 (turnTo left (1 - t)) (turn_mem left ht2)
  obtain ⟨o', p1, p2, w, p3, p4⟩ := g1 n hn
  rw [hζ t ht1]
  have k2 : dist (W (X n.1)) (W (1 - t)) < ε := by
    refine hWu _ (hXm _) _ ht2 ?_
    rw [Real.dist_eq, abs_sub_comm, ← turn_dist left]
    exact k1.trans_le (min_le_left _ _)
  have k3 : |(o : ℝ) - o'| ≤ 3 * r * (R j).outer := by
    have k4 : |(o : ℝ) / (R j).outer - (o' : ℝ) / (R j).outer| ≤ 3 * r := by
      have h1 := o2.trans herr
      rw [abs_lt] at k1 p2
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [k1.1, k1.2, p2.1, p2.2, h1.1, h1.2]
    rwa [← sub_div, abs_div, abs_of_pos hO, div_le_iff₀ hO] at k4
  have k5 : 3 * r * (R j).outer ≤ σ * x.primary.scale j / 2 := by
    have h1 : r * (12 * ρ) ≤ σ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : 3 * r * ((R j).outer : ℝ) ≤ 3 * r * (2 * ρ * x.primary.scale j) := mul_le_mul_of_nonneg_left g5.le (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h1 hPj.le
    linarith
  have k6 := g2 (min o o') (max o o' + 1) (by
    push_cast
    have h1 := max_sub_min_eq_abs (o : ℝ) o'
    rw [abs_sub_comm] at h1
    linarith) _ (image_mono (slice_mono (min_le_left _ _) (by omega)) o3) _ (image_mono (slice_mono (min_le_right _ _) (by omega)) p3)
  linarith [dist_triangle4 (η (t : ST3.LoopCircle)) w (W (X n.1)) (W (1 - t))]

end ready

/-- **`P1702.Gap3`**, without hypotheses. -/
theorem Gap3_of : CriticalFK.P1702.Gap3 := by
  intro Ω Z Y _ _ _ T Φ x q e y h s a ha hp l hl ht
  rcases List.eq_nil_or_concat a with rfl | ⟨b, i, rfl⟩
  · exact absurd rfl ha
  rw [List.concat_eq_append] at hp ht ⊢
  exact child_near h s hp hl ht

end CriticalFK.P1730
#print axioms CriticalFK.P1730.Gap3_of
