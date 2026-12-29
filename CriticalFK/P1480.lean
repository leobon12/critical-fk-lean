import CriticalFK.P1480Side
import CriticalFK.P1480Limit
import CriticalFK.P506Repair

/-! P1480: `P1377.Gap2`. The entries of the target list of the child of a fixed face step stand over outer bases with
convergent normalised positions (`SliceBalance`); `RingMesh` fills the intervals between them. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1480
open S48 I01 P1377
open P660 (oneData)

theorem trace_eq {y : PalmSample} {A : S12.Address} {c} (h : finiteCaller y A = some c) :
    requestTrace y A = callerTrace y.2.1 c := by simp [requestTrace, h]

theorem cell_eq {p : PrimaryData Unit} {B : S12.Address} {n j : ℕ} {c} (h : finiteCaller (p.finite j ()) B = some c) :
    targetCell p B n j = p.placement () j '' targetEdge (p.finite j ()).2.1 c n := by
  unfold targetCell; rw [h]

/-- One face step of a caller, with everything which is read of it. -/
def FaceAt (y : PalmSample) (A B : S12.Address) (R : RingPanel (ST1.representative y.2.1.1.1)) (left : Bool) : Prop :=
  ∃ (l : ℕ) (z : _) (e : _) (runs : List ℕ), requestState y A l = some z ∧ (requestTrace y A)[l]? = some e ∧
    e.step = .face (if left then .left else .right) runs ∧ finiteCaller y B = some (freshCaller y.2.1 e.child true) ∧
    R = facePanel y.2.1 z e ∧ R.outer = runs.length ∧ 0 < e.child.filling.1

/-- One entry of the list, at one size: its edge lies in the ring over one outer base at the expected place. -/
theorem entry_over {y : PalmSample} {A B : S12.Address} {R} {left : Bool} (hF : FaceAt y A B R left) {n : ℕ} {t : ℕ} {E η X : ℝ}
    (hE : 0 ≤ E)
    (hbal : ∀ e ∈ requestTrace y A, ∀ side runs, e.step = .face side runs → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
      |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| ≤ E)
    {c} (hc : finiteCaller y B = some c) (ht : c.targetAt y.2.1 n = some t) (htb : t ∈ c.disk.boundary)
    (hX : |(c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 - X| ≤ η) (h0 : η < X) :
    ∃ o < R.outer, |(o : ℝ) / R.outer - turnTo left X| ≤ (3 * E + 1) / R.outer + η ∧
      targetEdge y.2.1 c n ⊆ R.slice o (o + 1) ∧ (targetEdge y.2.1 c n).Nonempty := by
  obtain ⟨l, z, e, runs, h1, h2, h3, h4, rfl, h6, h7⟩ := hF
  cases Option.some.inj (hc.symm.trans h4)
  change t ∈ e.child.boundary at htb
  change |(e.child.boundary.idxOf t : ℝ) / e.child.filling.1 - X| ≤ η at hX
  obtain ⟨hev, hz⟩ := P872.request_step h1 h2
  set i := e.child.boundary.idxOf t with hi
  have hip : i < e.child.filling.1 := by
    have := List.idxOf_lt_length_iff.2 htb
    rwa [P656.boundary_length] at this
  obtain ⟨o, ho, hov, hl⟩ := slot_over hz hev h3 hip (List.getElem?_idxOf htb)
  have hp' : (0 : ℝ) < e.child.filling.1 := by exact_mod_cast h7
  have hi0 : 0 < i := by
    by_contra h
    have h' : i = 0 := by omega
    rw [h', Nat.cast_zero, zero_div, zero_sub, abs_neg] at hX
    linarith [le_abs_self X]
  have hsum : runs.sum = e.child.filling.1 := (P1172.event_face hev h3).2.1
  have hb := hbal e (List.mem_of_getElem? h2) _ runs h3
  rw [Nat.mod_eq_of_lt (by omega)] at hov
  have hlen : (0 : ℝ) < runs.length := by exact_mod_cast (Nat.zero_le _).trans_lt ho
  have hr : ((e.child.filling.1 - i : ℕ) : ℝ) = (e.child.filling.1 : ℝ) - i := Nat.cast_sub hip.le
  have b0 := hb 0 runs.length (Nat.zero_le _) le_rfl
  simp only [List.drop_zero, Nat.sub_zero, List.take_length, Nat.cast_zero, sub_zero, hsum] at b0
  rw [abs_sub_comm] at b0
  have hclose : |(o : ℝ) - (if left then (runs.length : ℝ) - i else i)| ≤ 2 * E + 1 := by
    cases left
    · simp only [Over, Bool.false_eq_true, ite_false, reduceCtorEq] at hov
      have b1 := hb (o + 1) runs.length ho le_rfl
      have b2 := hb o runs.length ho.le le_rfl
      rw [List.take_of_length_le (by simp)] at b1 b2
      refine over_close (left := false) (p := (e.child.filling.1 : ℝ)) (A := ((runs.drop (o+1)).sum : ℕ))
        (B := ((runs.drop o).sum : ℕ)) b0 ?_ ?_ ?_ ?_
      · simp only [Bool.false_eq_true, ite_false]; convert b1 using 2; push_cast; ring
      · simp only [Bool.false_eq_true, ite_false]; exact b2
      · rw [← hr]; exact_mod_cast hov.1
      · rw [← hr]; exact_mod_cast hov.2.le
    · simp only [Over, ite_true] at hov
      have b1 := hb 0 o (Nat.zero_le _) ho.le
      have b2 := hb 0 (o + 1) (Nat.zero_le _) ho
      simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at b1 b2
      refine over_close (left := true) (p := (e.child.filling.1 : ℝ)) (A := ((runs.take o).sum : ℕ))
        (B := ((runs.take (o+1)).sum : ℕ)) b0 ?_ ?_ ?_ ?_
      · simp only [ite_true]; exact b1
      · simp only [ite_true]; exact_mod_cast b2
      · rw [← hr]; exact_mod_cast hov.1
      · rw [← hr]; exact_mod_cast hov.2.le
  rw [h6]
  refine ⟨o, ho, position_close hlen hp' b0 (Nat.cast_nonneg _) (by exact_mod_cast hip.le) hX hclose, ?_, ?_⟩
  · intro w hw
    simp only [targetEdge, mem_iUnion] at hw
    obtain ⟨t', ht', a, ha, hw⟩ := hw
    cases Option.some.inj (ht.symm.trans ht')
    exact hl _ ha hw
  · obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 htb
    refine ⟨sideOrigin _ (e.child.dart d), ?_⟩
    simp only [targetEdge, mem_iUnion]
    exact ⟨t, ht, d, hd, P506.sideOrigin_mem_trace _ _⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {P : ℕ → ℝ}
  {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit}

/-- The side of a fixed face does not change from some size on, and its child is a fresh node. -/
theorem face_track (h0 : Φ.start = none) (hS : P660.Seen Φ P x q e H L) (hb : RingBalance (oneData P x H L) ())
    {A B : S12.Address} {R : FacePanels (oneData P x H L)} (h : FixedFace (oneData P x H L) A B R) :
    ∃ left : Bool, Φ.Fresh (q.2 (P661.sideOf B).1) (P661.sideOf B).2 ∧ ∀ᶠ j in atTop, FaceAt (x j) A B (R j) left := by
  obtain ⟨hP, -, -, -, hp, -⟩ := hS
  obtain ⟨⟨ρ, hρ, hR⟩, hF⟩ := h
  have hr := hR.eventually (lt_mem_nhds (half_lt_self hρ))
  have hn := (hp 1 one_pos).2 (P661.sideOf B).1 (P661.sideOf B).2
  rw [P661.sideAddress_sideOf] at hn
  have key : ∀ᶠ j in atTop, Φ.Fresh (q.2 (P661.sideOf B).1) (P661.sideOf B).2 ∧
      FaceAt (x j) A B (R j) (!Φ.rightward (q.2 (P661.sideOf B).1) (P661.sideOf B).2) := by
    filter_upwards [hF, hr, hb A (ρ / 2) (by positivity), hn] with j ⟨l, z, ev, c, side, runs, h1, h2, h3, h4, h5, h6⟩ h7 h8 ⟨c', h9, h10⟩
    change finiteCaller (x j) A = some c at h1
    change requestState (x j) A l = some z at h2
    change (requestTrace (x j) A)[l]? = some ev at h3
    change finiteCaller (x j) B = some (detachedCaller (x j).2.1 c ev) at h5
    change R j = facePanel (x j).2.1 z ev at h6
    change ρ / 2 < ((R j).outer : ℝ) / P j at h7
    have hPj := hP j
    obtain ⟨hev, hz⟩ := P872.request_step h2 h3
    have hou : (R j).outer = runs.length := by
      rw [h6]
      obtain ⟨-, -, h, -⟩ := P1351.panel_face h4 hev
      exact h
    have hpos : 0 < ev.child.filling.1 := by
      have h11 : |(runs.length : ℝ) - runs.sum| < ρ / 2 * P j := h8 ev (List.mem_of_getElem? h3) side runs h4
      rw [lt_div_iff₀ hPj, hou] at h7
      have h12 : (0 : ℝ) < runs.sum := by linarith [(abs_lt.1 h11).2]
      rw [← (P1172.event_face hev h4).2.1]; exact_mod_cast h12
    have hdet : detachedCaller (x j).2.1 c ev = freshCaller (x j).2.1 ev.child true := by simp [detachedCaller, h4]
    have ht : requestTrace (x j) A = callerTrace (x j).2.1 c := trace_eq h1
    have hroot := not_root h1 (ht ▸ List.mem_of_getElem? h3) h4 hpos h5
    have ha : (P661.sideOf B).2 ≠ [] := by
      intro hh
      have := P661.sideAddress_sideOf B
      rw [hh] at this
      cases hs : (P661.sideOf B).1 <;> rw [hs] at this
      · exact hroot.1 this.symm
      · exact hroot.2 this.symm
    rw [hdet] at h5
    cases Option.some.inj (h9.symm.trans h5)
    have hfr := h10.2.2.2.1
    have hdir := h10.2.2.2.2.2.1 ha
    have hs : side = if physicalDirection (x j).2.1 ev.child.outerFlag then .right else .left := face_side hz hev h4 hpos
    have hdir' : (true && physicalDirection (x j).2.1 ev.child.outerFlag) = _ := hdir
    refine ⟨of_decide_eq_true hfr.symm, l, z, ev, runs, h2, h3, ?_, h5, h6, hou, hpos⟩
    rw [h4, ← hdir', hs]
    generalize physicalDirection (x j).2.1 ev.child.outerFlag = β
    cases β <;> rfl
  obtain ⟨j, hj⟩ := key.exists
  exact ⟨_, hj.1, key.mono fun j h => h.2⟩

/-- **The place of one entry**: over an outer base whose normalised number converges to the reflected mark. -/
theorem entry_track (h0 : Φ.start = none) (hS : P660.Seen Φ P x q e H L) (hb : SliceBalance (oneData P x H L) ())
    {A B : S12.Address} {R : FacePanels (oneData P x H L)} {ρ : ℝ} (hρ : 0 < ρ)
    (hR : Tendsto (fun j => ((R j).outer : ℝ) / P j) atTop (𝓝 ρ)) {left : Bool}
    (hfr : Φ.Fresh (q.2 (P661.sideOf B).1) (P661.sideOf B).2) (hF : ∀ᶠ j in atTop, FaceAt (x j) A B (R j) left) {n : ℕ} {X : ℝ}
    (hn : Φ.marks (q.2 (P661.sideOf B).1) (P661.sideOf B).2 (n + 1) ∈ Ioo (0 : ℝ) 1)
    (hX : X = Int.fract (Φ.marks (q.2 (P661.sideOf B).1) (P661.sideOf B).2 (n + 1) + Φ.marks (q.2 (P661.sideOf B).1) (P661.sideOf B).2 0))
    (h1 : 0 < X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ o < (R j).outer, |(o : ℝ) / (R j).outer - turnTo left X| < δ ∧
      targetCell (oneData P x H L) B n j ⊆ H j '' (R j).slice o (o + 1) ∧ (targetCell (oneData P x H L) B n j).Nonempty := by
  obtain ⟨hP, hPt, -, -, hp, -⟩ := hS
  set η := min (min (δ / 4) (X / 2)) (1 / ((n : ℝ) + 1)) with hηd
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη1 : η ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ X / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : (n : ℝ) < 1 / η := by
    rw [lt_div_iff₀ hη]
    have := mul_le_mul_of_nonneg_left (min_le_right (min (δ / 4) (X / 2)) (1 / ((n : ℝ) + 1))) (Nat.cast_nonneg (α := ℝ) n)
    refine this.trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hc := (hp η hη).2 (P661.sideOf B).1 (P661.sideOf B).2
  rw [P661.sideAddress_sideOf] at hc
  filter_upwards [hF, hc, (hb (δ * ρ / 24) (by positivity)).2 A, hR.eventually (lt_mem_nhds (half_lt_self hρ)),
    hPt.eventually_gt_atTop (8 / (δ * ρ))] with j hF ⟨c, h2, h3⟩ h4 h5 h6
  have hrim := fresh_rim h0 hfr
  obtain ⟨t, ht, hif⟩ := h3.2.2.2.2.2.2.2.2.1 n hη3 (fun _ => by
    rw [h0]; unfold entryAt; rw [hrim]; exact hn)
  have hent : entryAt Φ (q.2 (P661.sideOf B).1) (P661.sideOf B).2 n = Φ.marks (q.2 (P661.sideOf B).1) (P661.sideOf B).2 (n + 1) := by
    unfold entryAt; rw [hrim]; rfl
  rw [ite_eq_left (by rw [hent, hrim]; exact hn)] at hif
  have hpl : placeAt Φ (q.2 (P661.sideOf B).1) (P661.sideOf B).2 n = X := by
    unfold placeAt; rw [ite_eq_left hfr, hent, hX]
  rw [hpl] at hif
  have hPj := hP j
  have hE : 0 ≤ δ * ρ / 24 * P j := by positivity
  obtain ⟨o, o1, o2, o3, o4⟩ := entry_over hF hE (fun e he side runs hs lo hi g1 g2 => (h4 e he side runs hs lo hi g1 g2).le) h2 ht hif.1
    hif.2.le (hη2.trans_lt (by linarith))
  have hcell : targetCell (oneData P x H L) B n j = H j '' targetEdge (x j).2.1 c n := cell_eq (p := oneData P x H L) h2
  refine ⟨o, o1, o2.trans_lt ?_, hcell ▸ image_mono o3, hcell ▸ o4.image _⟩
  rw [lt_div_iff₀ hPj] at h5
  have hO : (0 : ℝ) < (R j).outer := by nlinarith
  have h7 : (3 * (δ * ρ / 24 * P j) + 1) / ((R j).outer : ℝ) ≤ δ / 2 := by
    rw [div_le_iff₀ hO]
    rw [div_lt_iff₀ (by positivity)] at h6
    nlinarith [mul_lt_mul_of_pos_left h5 hδ]
  linarith

/-- **Coverage at one sample.** -/
theorem covered (h0 : Φ.start = none) (hS : P660.Seen Φ P x q e H L) (hm : ExplorationMesh (oneData P x H L))
    (hg : ∀ s, P661.GoodMarks Φ (q.2 s))
    (hd : ∀ s b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks (q.2 s) b (n + 1) ∈ Ioo u v) : FacesCovered (oneData P x H L) := by
  obtain ⟨-, -, hring, hbal, hsl⟩ := P1179.one_mesh_iff.1 hm
  intro A B R hR u v hu huv hv ε hε
  obtain ⟨left, hfr, hF⟩ := face_track h0 hS hbal hR
  obtain ⟨ρ, hρ, hRρ⟩ := hR.1
  change Tendsto (fun j => ((R j).outer : ℝ) / P j) atTop (𝓝 ρ) at hRρ
  obtain ⟨s, hs, hmesh⟩ := (hring ε hε).2 A
  have hP := hS.1
  have hPt := hS.2.1
  set z := q.2 (P661.sideOf B).1
  set b := (P661.sideOf B).2
  set h := s / (8 * ρ) with hh
  have hhp : 0 < h := by positivity
  -- the net of targets
  let N := {n : ℕ // Φ.marks z b (n + 1) ∈ Ioo (0 : ℝ) 1}
  let Y : N → ℝ := fun n => turnTo left (Int.fract (Φ.marks z b (n.1 + 1) + Φ.marks z b 0))
  obtain ⟨F, hF1, hF2⟩ := finite_net huv hhp Y (fun c d h1 h2 h3 => by
    obtain ⟨n, k1, k2⟩ := mark_window (f := Φ.marks z b) ((hg (P661.sideOf B).1).1 b 0) (hd (P661.sideOf B).1 b) left
      (hu.trans h1) h2 (h3.trans hv)
    exact ⟨⟨n, k1⟩, k2⟩)
  have hOt : Tendsto (fun j => ((R j).outer : ℝ)) atTop atTop :=
    (hRρ.pos_mul_atTop hρ hPt).congr fun j => div_mul_cancel₀ _ (hP j).ne'
  have htrack : ∀ᶠ j in atTop, ∀ n ∈ F, ∃ o < (R j).outer, |(o : ℝ) / (R j).outer - Y n| < h ∧
      u < (o : ℝ) / (R j).outer ∧ ((o : ℝ) + 1) / (R j).outer ≤ v ∧
      targetCell (oneData P x H L) B n.1 j ⊆ H j '' (R j).slice o (o + 1) ∧ (targetCell (oneData P x H L) B n.1 j).Nonempty := by
    refine (Finset.eventually_all F).2 fun n hn => ?_
    obtain ⟨y1, y2⟩ := hF1 n hn
    have hX0 : 0 < Int.fract (Φ.marks z b (n.1 + 1) + Φ.marks z b 0) := by
      have h3 : 0 < Y n := hu.trans_lt y1
      have h4 : Y n < 1 := y2.trans_le hv
      cases left
      · exact h3
      · have : 1 - Int.fract (Φ.marks z b (n.1 + 1) + Φ.marks z b 0) < 1 := h4
        linarith
    have hδ : 0 < min h (min (Y n - u) ((v - Y n) / 2)) := lt_min hhp (lt_min (by linarith) (by linarith))
    filter_upwards [entry_track h0 hS hsl hρ hRρ hfr hF n.2 rfl hX0 hδ, hOt.eventually_gt_atTop (2 / (v - Y n)),
      hOt.eventually_gt_atTop 0] with j ⟨o, o1, o2, o3, o4⟩ g1 g2
    have o2' : |(o : ℝ) / (R j).outer - Y n| < min h (min (Y n - u) ((v - Y n) / 2)) := o2
    obtain ⟨k1, k2⟩ := lt_min_iff.1 o2'
    obtain ⟨k2, k3⟩ := lt_min_iff.1 k2
    have k2 := (abs_lt.1 k2).1
    have k3 := (abs_lt.1 k3).2
    refine ⟨o, o1, k1, by linarith, ?_, o3, o4⟩
    have g3 : 1 / ((R j).outer : ℝ) ≤ (v - Y n) / 2 := by
      rw [div_lt_iff₀ (by linarith)] at g1
      rw [div_le_iff₀ g2]; linarith
    rw [add_div]; linarith
  refine ⟨F.image Subtype.val, ?_⟩
  filter_upwards [htrack, hmesh, hF, hOt.eventually_gt_atTop 0, hRρ.eventually (gt_mem_nhds (show ρ < 2 * ρ by linarith)),
    hPt.eventually_gt_atTop (4 / s)] with j g1 g2 g3 g4 g5 g6
  obtain ⟨l, zz, ev, runs, f1, f2, -, -, f3, -⟩ := g3
  have g2 : ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P j → Small ε (H j '' (R j).slice lo hi) := by
    rw [f3]; exact g2 l zz ev f1 f2
  change Near ε (H j '' (R j).slice ⌊((R j).outer : ℝ) * u⌋₊ ⌊((R j).outer : ℝ) * v⌋₊) _
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨o, o1, o2, hw⟩ := slice_point hw
    have a1 : ((R j).outer : ℝ) * u < o + 1 := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ o1)
    have a2 : (o : ℝ) < (R j).outer * v := by
      have h3 : ((o + 1 : ℕ) : ℝ) ≤ (R j).outer * v := (Nat.cast_le.2 (Nat.succ_le_of_lt o2)).trans (Nat.floor_le (by positivity [hu.trans huv.le]))
      push_cast at h3; linarith
    have b1 : u - 1 / (R j).outer < (o : ℝ) / (R j).outer := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ g4]; linarith
    have b2 : (o : ℝ) / (R j).outer < v := by rw [div_lt_iff₀ g4]; linarith
    obtain ⟨n, hn, h3⟩ := hF2 (max u ((o : ℝ) / (R j).outer)) ⟨le_max_left _ _, max_le huv.le b2.le⟩
    obtain ⟨o', p1, p2, p3, p4, p5, y, hy⟩ := g1 n hn
    refine ⟨y, mem_iUnion₂.2 ⟨n.1, Finset.mem_image_of_mem _ hn, hy⟩, ?_⟩
    have c1 : |(o : ℝ) / (R j).outer - max u ((o : ℝ) / (R j).outer)| ≤ 1 / (R j).outer := by
      have : 0 < 1 / ((R j).outer : ℝ) := by positivity
      rcases le_total u ((o : ℝ) / (R j).outer) with k | k
      · rw [max_eq_right k, sub_self, abs_zero]; exact this.le
      · rw [max_eq_left k, abs_le]; constructor <;> linarith
    have c2 : |(o : ℝ) / (R j).outer - (o' : ℝ) / (R j).outer| ≤ 2 * h + 1 / (R j).outer := by
      rw [abs_lt] at h3 p2
      rw [abs_le] at c1 ⊢
      constructor <;> linarith [c1.1, c1.2, h3.1, h3.2, p2.1, p2.2]
    have c3 : |(o : ℝ) - o'| ≤ s * P j / 2 + 1 := by
      rw [← sub_div, abs_div, abs_of_pos g4, div_le_iff₀ g4, add_mul, one_div_mul_cancel g4.ne'] at c2
      refine c2.trans ?_
      rw [div_lt_iff₀ (hP j)] at g5
      have c4 : 2 * h * ((R j).outer : ℝ) ≤ 2 * h * (2 * ρ * P j) := by gcongr
      have c5 : 2 * h * (2 * ρ * P j) = s * P j / 2 := by rw [hh]; field_simp; ring
      linarith
    have c6 : 2 < s * P j / 2 := by
      rw [div_lt_iff₀ hs] at g6; linarith
    refine g2 (min o o') (max o o' + 1) ?_ _ (mem_image_of_mem _ (slice_mono (min_le_left _ _) (by omega) hw)) _
      (image_mono (slice_mono (min_le_right _ _) (by omega)) (p5 hy))
    push_cast
    rcases le_total (o : ℝ) o' with k | k
    · rw [min_eq_left k, max_eq_right k]; rw [abs_of_nonpos (by linarith)] at c3; linarith
    · rw [min_eq_right k, max_eq_left k]; rw [abs_of_nonneg (by linarith)] at c3; linarith
  · intro y hy
    obtain ⟨n, hn, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨o', p1, p2, p3, p4, p5, -⟩ := g1 n' hn'
    refine ⟨y, image_mono (slice_mono ?_ ?_) (p5 hy), by rw [dist_self]; exact hε⟩
    · refine Nat.floor_le_of_le ?_
      rw [lt_div_iff₀ g4] at p3; linarith
    · refine Nat.le_floor ?_
      rw [div_le_iff₀ g4] at p4; push_cast; linarith

/-- **`P1377.Gap2`**, without hypotheses. -/
theorem Gap2_of : CriticalFK.P1377.Gap2 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  have hprob : IsProbabilityMeasure Φ.law := hΦ.2.2.2.1
  have h1 : ∀ᵐ z ∂Φ.law, P661.GoodMarks Φ z ∧ ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks z b (n + 1) ∈ Ioo u v :=
    (P661.marks_good hΦ).and (P661.marks_dense hΦ)
  have h2 : ∀ᵐ w ∂(Measure.pi fun _ : Bool => Φ.law), ∀ s, P661.GoodMarks Φ (w s) ∧
      ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks (w s) b (n + 1) ∈ Ioo u v :=
    ae_all_iff.2 fun s => (Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h1
  have h3 := (Measure.quasiMeasurePreserving_snd (μ := mixedLength) (ν := Measure.pi fun _ : Bool => Φ.law)).ae h2
  filter_upwards [h3] with q hq P x e H L hS hm _
  exact covered h0 hS hm (fun s => (hq s).1) fun s => (hq s).2

end CriticalFK.P1480
#print axioms CriticalFK.P1480.Gap2_of
