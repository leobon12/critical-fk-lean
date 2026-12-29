import CriticalFK.P1702Pin
import CriticalFK.P1480

/-! P1730: pins at a fresh address `b`. A small cell below `b` which keeps the entry `n` of the list of `b` pins the edge of this entry; the
point is the boundary label of the disk at `b`. Compare `P1378Rim`, `P1378Ring`, `P1702Pin` for `b = []`. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1730
open S48 I01 P660 P1378 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- In every generation below a fresh address some cell keeps a part of a given interval of its rim. -/
theorem deep_below {z : Z} (h0 : Φ.start = none) (hz : Fine Φ z) {b : List ℕ} (hb : Φ.Fresh z b) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : ∀ d : ℕ, ∃ a : List ℕ, a.length = d ∧ (Φ.rim z (b ++ a)).birth = b ∧ Inside (Φ.rim z (b ++ a)) ∧
      ∃ p ∈ Ioo u v, p ∈ Ioo (Φ.rim z (b ++ a)).lo (Φ.rim z (b ++ a)).hi
  | 0 => by
    have e : Φ.rim z (b ++ []) = Rim.whole b := by rw [List.append_nil]; exact P1480.fresh_rim h0 hb
    refine ⟨[], rfl, by rw [e]; rfl, ?_, ?_⟩
    · rw [e]; refine ⟨one_pos, ?_, ?_⟩ <;> simp [Rim.whole, Rim.own]
    · rw [e]
      refine ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · change (0 : ℝ) < (u + v) / 2; linarith
      · change (u + v) / 2 < (1 : ℝ); linarith
  | d + 1 => by
    obtain ⟨a, h1, h2, h3, p, h4, h5⟩ := deep_below h0 hz hb hu huv hv d
    obtain ⟨i, hi⟩ := child_meets h3 (hz.side.regular (b ++ a)) (hz.side.one (b ++ a)) (hz.onto (b ++ a)) (hz.lost (b ++ a))
      (p1 := max u (Φ.rim z (b ++ a)).lo) (p2 := min v (Φ.rim z (b ++ a)).hi)
      (lt_min (max_lt h4.1 h5.1 |>.trans h4.2) (max_lt h4.1 h5.1 |>.trans h5.2)) (le_max_right _ _) (min_le_right _ _)
    obtain ⟨k1, k2, q, k3, k4⟩ := hi ((b ++ a) ++ [i])
    refine ⟨a ++ [i], by simp [h1], ?_, ?_, q, ⟨(le_max_left _ _).trans_lt k3.1, k3.2.trans_le (min_le_left _ _)⟩, ?_⟩ <;>
      rw [← List.append_assoc, rim_snoc]
    · exact k1.trans h2
    · exact k2
    · exact k4

/-- Small cells with a listed target are dense along the rim of a fresh address. -/
theorem small_below {z : Z} (h0 : Φ.start = none) (hz : Fine Φ z) {b : List ℕ} (hb : Φ.Fresh z b) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ (a : List ℕ) (n : ℕ), (Φ.rim z (b ++ a)).birth = b ∧
      diam (Φ.view z (b ++ a) '' closedBall 0 1) < ε ∧ Φ.marks z b (n + 1) ∈ Ioo u v ∧
      Φ.marks z b (n + 1) ∈ Ioo (Φ.rim z (b ++ a)).lo (Φ.rim z (b ++ a)).hi := by
  obtain ⟨N, hN⟩ := ((hz.mesh ε hε).image List.length).bddAbove
  obtain ⟨a, h1, h2, -, p, h3, h4⟩ := deep_below h0 hz hb hu huv hv (N + 1)
  obtain ⟨n, hn⟩ := hz.side.dense b (max u (Φ.rim z (b ++ a)).lo) (min v (Φ.rim z (b ++ a)).hi) (hu.trans (le_max_left _ _))
    (lt_min (max_lt h3.1 h4.1 |>.trans h3.2) (max_lt h3.1 h4.1 |>.trans h4.2)) ((min_le_left _ _).trans hv)
  refine ⟨a, n, h2, ?_, ⟨(le_max_left _ _).trans_lt hn.1, hn.2.trans_le (min_le_left _ _)⟩,
    ⟨(le_max_right _ _).trans_lt hn.1, hn.2.trans_le (min_le_right _ _)⟩⟩
  by_contra h8
  have := hN ⟨b ++ a, not_lt.1 h8, rfl⟩
  rw [List.length_append] at this
  omega

/-- The births on the way from `b` to a cell which keeps the rim of `b`. -/
theorem birth_between {z : Z} {b : List ℕ} : ∀ {a : List ℕ}, (Φ.rim z (b ++ a)).birth = b → ∀ c, c <+: a → (Φ.rim z (b ++ c)).birth = b := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro h c hc; rw [List.prefix_nil.1 hc]; exact h
  | append_singleton a i ih =>
    intro h c hc
    rcases List.prefix_concat_iff.1 hc with rfl | hc
    · exact h
    refine ih ?_ c hc
    rw [← List.append_assoc, rim_snoc] at h
    rcases P1232.child_window (Φ.rim z (b ++ a)) (Φ.path z (b ++ a)) i ((b ++ a) ++ [i]) with h1 | ⟨h1, -⟩
    · rw [h1] at h
      have := congrArg List.length h
      simp [Rim.whole] at this
    · exact h1.symm.trans h

/-- Callers without a birth on the way read the list of the first one. -/
theorem same_below {x : PalmSample} {s : Bool} {b : List ℕ} {c0 : FanCaller (ST1.representative x.2.1.1.1)}
    (h0 : finiteCaller x (sideAddress s b) = some c0) :
    ∀ (a : List ℕ), (∀ d, d <+: a → d ≠ [] → ∀ c, finiteCaller x (sideAddress s (b ++ d)) = some c → c.fresh = false) →
      ∀ c, finiteCaller x (sideAddress s (b ++ a)) = some c → c.poolKey = c0.poolKey ∧ c.originalRim = c0.originalRim := by
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro _ c hc
    rw [List.append_nil] at hc
    obtain rfl := Option.some.inj (h0.symm.trans hc)
    exact ⟨rfl, rfl⟩
  | append_singleton a i ih =>
    intro hf c hc
    have hfc := hf _ List.prefix_rfl (by simp) c hc
    have e : sideAddress s (b ++ (a ++ [i])) = P873.child (sideAddress s (b ++ a)) i := by
      rw [← List.append_assoc]
      cases s <;> cases h : b ++ a <;> simp [sideAddress, P873.child]
    rw [e, P873.finiteCaller_child] at hc
    obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨k1, k2⟩ := ih (fun d hd => hf d (hd.trans (List.prefix_append _ _))) d hd
    rcases P1232.child_shape (List.mem_of_getElem? hc) with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · rw [h] at hfc; cases hfc
    · exact ⟨h1.trans k1, h2.trans k2⟩

/-- An edge of the list which lies on the boundary of a disk `D` lies in the cell of `D`. -/
theorem edge_in_cell {k : ℕ} {x : FiniteSample k} (c : FanCaller (ST1.representative x.1.1)) (D : EmbeddedDisk (ST1.representative x.1.1))
    {n t : ℕ} (h1 : c.targetAt x n = some t) (h2 : t ∈ D.boundary) : P1377.targetEdge x c n ⊆ D.cell := by
  intro w hw
  simp only [P1377.targetEdge, mem_iUnion] at hw
  obtain ⟨t', ht', a, ha, hw⟩ := hw
  obtain rfl := Option.some.inj (h1.symm.trans ht')
  obtain ⟨i, -, d', -, hd'⟩ := (P656.boundary_mem D).1 h2
  have hdart : D.dart d' = c.disk.dart a := P656.sideNumber_injective (hd'.trans ha.symm)
  exact Or.inl (Or.inr (mem_iUnion.2 ⟨d', by rw [hdart]; exact hw⟩))

/-- The entry `n` of the list of the fresh address `b`, on a later cell which still has it. -/
theorem place_below {z : Z} (h0 : Φ.start = none) (hs : ∀ a, GoodStep T (Φ.node z a)) (hg : P913.SampleGood Φ z) {b a : List ℕ} {n : ℕ}
    (hb : Φ.Fresh z b) (h1 : (Φ.rim z (b ++ a)).birth = b)
    (h4 : Φ.marks z b (n + 1) ∈ Ioo (Φ.rim z (b ++ a)).lo (Φ.rim z (b ++ a)).hi) :
    Φ.view z b ((Φ.rooted z b).label (Int.fract (Φ.marks z b (n + 1) + Φ.marks z b 0))) =
      Φ.view z (b ++ a) ((T.disk (Φ.node z (b ++ a))).label ((Φ.rim z (b ++ a)).own (Φ.marks z b (n + 1)))) := by
  have hd : RegularDisk (T.disk (Φ.node z b)) := (hs b).1.1
  unfold FanSpace.rooted
  rw [ite_eq_left hb, P1702.turn_label hd]
  have e2 : -Φ.marks z b 0 + Int.fract (Φ.marks z b (n + 1) + Φ.marks z b 0) =
      Φ.marks z b (n + 1) + ((-⌊Φ.marks z b (n + 1) + Φ.marks z b 0⌋ : ℤ) : ℝ) := by unfold Int.fract; push_cast; ring
  rw [e2, label_shift, (P1702.window_label h0 hg hb a h1).2 _ h4]
  change _ = Φ.viewFrom z [] (b ++ a) _
  rw [P654.viewFrom_append]; rfl

/-- **Pins at a fresh address.** -/
theorem edge_pinned {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
    {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit} (h0 : Φ.start = none) {s : Bool}
    (hz : Fine Φ (q.2 s)) (hg : P913.SampleGood Φ (q.2 s)) (hp : PlacedAt Φ P x q e H) {b : List ℕ} (hb : Φ.Fresh (q.2 s) b)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, Φ.marks (q.2 s) b (n + 1) ∈ Ioo u v ∧ ∀ᶠ j in atTop, ∀ w ∈ P1377.targetCell (oneData P x H L) (sideAddress s b) n j,
      dist w (S08.closureExtension (e s) (Φ.view (q.2 s) b ((Φ.rooted (q.2 s) b).label
        (Int.fract (Φ.marks (q.2 s) b (n + 1) + Φ.marks (q.2 s) b 0))))) < ε := by
  set z := q.2 s with hzd
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (e s).continuous) (ε / 2) (half_pos hε)
  obtain ⟨a, n, h1, h2, h3, h4⟩ := small_below h0 hz hb hu huv hv hδ
  set w0 := (T.disk (Φ.node z (b ++ a))).label ((Φ.rim z (b ++ a)).own (Φ.marks z b (n + 1))) with hw0
  have hw0m : w0 ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (label_norm (hz.step (b ++ a)).1.1 _))
  have hmaps : MapsTo (Φ.view z (b ++ a)) (closedBall 0 1) (closedBall 0 1) := view_maps hz.step (b ++ a) []
  have hsmall : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1,
      dist (S08.closureExtension (e s) (Φ.view z (b ++ a) w)) (S08.closureExtension (e s) (Φ.view z (b ++ a) w')) < ε / 2 := by
    intro w hw w' hw'
    unfold S08.closureExtension
    rw [dite_eq_left (hmaps hw), dite_eq_left (hmaps hw')]
    exact hcont ((dist_le_diam_of_mem (isBounded_closedBall.subset hmaps.image_subset) (mem_image_of_mem _ hw)
      (mem_image_of_mem _ hw')).trans_lt h2)
  refine ⟨n, h3, ?_⟩
  rw [place_below h0 hz.step hg hb h1 h4]
  set η := min (ε / 2) (1 / ((n : ℝ) + 2)) with hη
  have hη0 : 0 < η := lt_min (half_pos hε) (by positivity)
  have hn : (n : ℝ) < 1 / η := by
    have : (n : ℝ) + 2 ≤ 1 / η := by
      rw [le_div_iff₀ hη0]
      calc ((n : ℝ) + 2) * η ≤ (n + 2) * (1 / (n + 2)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 := by field_simp
    linarith
  have hall : ∀ᶠ j in atTop, ∀ d ∈ a.inits.toFinset, ∃ c, finiteCaller (x j) (sideAddress s (b ++ d)) = some c ∧
      CallerNear Φ η (P j) (pairAreaUnit (P j)) q.1 (x j).2.1 (H j) (S08.closureExtension (e s)) c z (b ++ d) True :=
    (Filter.eventually_all_finset _).2 fun d _ => (hp η hη0).2 s (b ++ d)
  filter_upwards [hall] with j hj
  have hj : ∀ d, d <+: a → _ := fun d hd => hj d (List.mem_toFinset.2 ((List.mem_inits _ _).2 hd))
  obtain ⟨c0, a1, a2⟩ := hj [] List.nil_prefix
  rw [List.append_nil] at a1
  obtain ⟨c, b1, b2⟩ := hj a List.prefix_rfl
  obtain ⟨k1, k2⟩ := same_below a1 a (fun d hd hd0 c hc => by
    obtain ⟨c', d1, d2⟩ := hj d hd
    obtain rfl := Option.some.inj (d1.symm.trans hc)
    rw [d2.2.2.2.1]
    refine decide_eq_false fun hf => hd0 ?_
    have := hf.1.symm.trans (birth_between h1 d hd)
    exact List.append_right_eq_self.1 this) c b1
  have ee : entryAt Φ z (b ++ a) n = Φ.marks z b (n + 1) := by unfold entryAt; rw [h1]
  obtain ⟨t, s1, s2⟩ := b2.2.2.2.2.2.2.2.2.1 n hn (fun _ => by rw [ee, h0]; exact hz.side.marks.1 b (n + 1))
  rw [ee, ite_eq_left h4] at s2
  rw [target_same k1 k2] at s1
  intro w hw
  rw [P1480.cell_eq (p := oneData P x H L) a1] at hw
  obtain ⟨p, hpe, rfl⟩ := hw
  obtain ⟨w', w1, w2⟩ := b2.2.2.1 p (edge_in_cell c0 c.disk s1 s2.1 hpe)
  have m1 := hsmall w' w1 w0 hw0m
  have m2 := w2.trans_le (min_le_left _ _)
  change dist (H j p) _ < ε
  linarith [dist_triangle (H j p) (S08.closureExtension (e s) (Φ.view z (b ++ a) w')) (S08.closureExtension (e s) (Φ.view z (b ++ a) w0))]

end CriticalFK.P1730
#print axioms CriticalFK.P1730.edge_pinned
