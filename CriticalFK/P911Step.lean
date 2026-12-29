import CriticalFK.P911Leaf
import CriticalFK.P911Level

/-! P911: the step of the induction, from the children of a node to the node, on any prescribed cap. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03 P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {a : List ℕ}

/-- The sample seen at the node. -/
abbrev NodeData.sample (A : NodeData X w a) (n : ℕ) : FiniteSample (A.cap n).index := seeded (A.cap n) (X (n + A.offset)).2

theorem shift_event {p : ℕ → Prop} (m : ℕ) (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n in atTop, p (n + m) :=
  (tendsto_add_atTop_nat m).eventually h

theorem node_child (A : NodeData X w a) (n i : ℕ) :
    fanFrom (A.cap n) (X (n + A.offset)).2 (w (n + A.offset)) (a ++ [i]) = (callerChildren (NodeData.sample A n) (A.caller n))[i]? :=
  P910.descend_snoc _ (A.reads n) i

theorem child_descend {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (i : ℕ) :
    descendCaller x c [i] = (callerChildren x c)[i]? := by
  simp only [descendCaller]
  cases (callerChildren x c)[i]? <;> rfl

/-- The child of a rank is the detached disk of the matched step. -/
theorem rank_detached (hR : Regular Φ z) {d : ℕ} (hN : NumberConvergence Φ X w z d) (ha : a.length < d) (A : NodeData X w a)
    (hL : Level T (Φ.node z a) A.level) (hK : Ranked Φ z A) (i : ℕ) :
    ∀ᶠ n in atTop, ∃ ev, (callerTrace (NodeData.sample A n) (A.caller n))[A.level.step (bySize (Φ.path z a) i) n]? = some ev ∧
      fanFrom (A.cap n) (X (n + A.offset)).2 (w (n + A.offset)) (a ++ [i]) =
        some (detachedCaller (NodeData.sample A n) (A.caller n) ev) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (rank_piece hR a i)
  filter_upwards [hK i, hL.steps hp, shift_event A.offset (perimeter_pos hR hN (a := a ++ [i]) (by simpa using ha))]
    with n ⟨c', h1, P, h2, h3, σ, h4⟩ h5 h6
  rw [A.word n, P910.steps_length] at h5
  obtain ⟨ev, hev⟩ : ∃ ev, (callerTrace (NodeData.sample A n) (A.caller n))[A.level.step (bySize (Φ.path z a) i) n]? = some ev :=
    ⟨_, List.getElem?_eq_getElem h5⟩
  refine ⟨ev, hev, ?_⟩
  obtain ⟨P', g2, -, σ', g4⟩ := A.trace n _ ev hev
  obtain rfl := Option.some.inj (h2.symm.trans g2)
  have hpos : 0 < P.filling.1 := h3 ▸ h6 _ c' (A.chosen n) h1
  obtain ⟨u, -⟩ := P490.bd_exists P.filling.2 hpos 0
  rw [h1]
  exact congrArg some (child_detached ((node_child A n i).symm.trans h1) (List.mem_of_getElem? hev)
    (u := σ u) (v := σ' u) ((h4 u).trans (g4 u).symm))

/-- A node of the tree is a start or a detached disk, so its source is the slot of its number. -/
theorem all_sourced (hR : Regular Φ z) {d : ℕ} (hN : NumberConvergence Φ X w z d)
    (hA : ∀ a : List ℕ, a.length < d → ∃ A : NodeData X w a, Level T (Φ.node z a) A.level ∧ Ranked Φ z A)
    (a : List ℕ) (ha : a.length ≤ d) :
    ∀ᶠ n in atTop, ∀ J c, joinedDisk (X n).1.2 = some J → fanFrom J (X n).2 (w n) a = some c → Sourced (seeded J (X n).2) c := by
  rcases List.eq_nil_or_concat a with rfl | ⟨a, i, rfl⟩
  · refine Eventually.of_forall fun n J c _ hc => ?_
    obtain rfl := Option.some.inj hc
    exact sourced_start ..
  · simp only [List.concat_eq_append] at ha ⊢
    have ha' : a.length < d := by simpa using ha
    obtain ⟨A, hL, hK⟩ := hA a ha'
    rw [← map_add_atTop_eq_nat A.offset, eventually_map]
    filter_upwards [rank_detached hR hN ha' A hL hK i] with n ⟨ev, _, h1⟩ J c hJ hc
    obtain rfl := Option.some.inj ((A.chosen n).symm.trans hJ)
    obtain rfl := Option.some.inj (h1.symm.trans hc)
    exact sourced_detached ..

/-- The source of a caller, as a fraction of the rim, is near the number of the limit; 0 if the caller is not a birth. -/
theorem source_near (hR : Regular Φ z) {d : ℕ} (hN : NumberConvergence Φ X w z d)
    (hA : ∀ a : List ℕ, a.length < d → ∃ A : NodeData X w a, Level T (Φ.node z a) A.level ∧ Ranked Φ z A)
    (ha : a.length < d) (A : NodeData X w a) (hL : Level T (Φ.node z a) A.level) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, |((A.caller n).sourceIndex : ℝ) / (A.caller n).disk.filling.1 -
      (if Φ.Fresh z a then Φ.marks z a 0 else 0)| < δ := by
  obtain ⟨m0, m1⟩ := hR.2.2.2.2.1 a 0
  have hη : 0 < min (δ / 2) (min (Φ.marks z a 0) (1 - Φ.marks z a 0)) := by
    refine lt_min (half_pos hδ) (lt_min m0 (by linarith))
  have hsz : ∀ᶠ n in atTop, 1 / ((A.level.size n : ℕ) : ℝ) < δ / 2 :=
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hL.1).eventually_lt_const (half_pos hδ)
  filter_upwards [shift_event A.offset (hN a ha.le _ hη), shift_event A.offset (all_sourced hR hN hA a ha.le), hsz]
    with n ⟨J, hJ, c, hc, hn⟩ h2 h3
  obtain rfl := Option.some.inj ((A.chosen n).symm.trans hJ)
  obtain rfl := Option.some.inj ((A.reads n).symm.trans hc)
  have hs := h2 _ _ hJ hc
  have hk : (A.level.x n).1.1 = (A.caller n).disk.filling.1 := (A.isReroot n).1
  have hk0 : 0 < (A.caller n).disk.filling.1 := hk ▸ P491.size_pos hL n
  have hfr := hn.2.1
  have hsd := hn.2.2.2.2.1
  by_cases hF : Φ.Fresh z a
  · rw [ite_eq_left hF]
    have hs1 := hs.1 (by rw [hfr]; exact decide_eq_true hF)
    have b1 := hsd.trans_le (min_le_left _ _)
    have b2 := abs_lt.1 (hsd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have b3 := abs_lt.1 (hsd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have b4 := slot_near hk0 (u := sourceSeed (X (n + A.offset)).2 (A.caller n).disk.key) (by linarith [b2.1]) (by linarith [b3.2])
    rw [hs1]
    have h3' : 1 / (((A.caller n).disk.filling.1 : ℕ) : ℝ) < δ / 2 := by
      have : A.level.size n = (A.caller n).disk.filling.1 := hk
      rw [← this]; exact h3
    refine (abs_sub_le _ (sourceSeed (X (n + A.offset)).2 (A.caller n).disk.key) _).trans_lt ?_
    linarith
  · rw [ite_eq_right hF, hs.2 (by rw [hfr]; exact decide_eq_false hF)]
    simpa using hδ

theorem rooted_label (hy : RegularDisk (T.disk (Φ.node z a))) (θ : ℝ) :
    (Φ.rooted z a).label θ = (T.disk (Φ.node z a)).label (θ - (if Φ.Fresh z a then Φ.marks z a 0 else 0)) := by
  unfold FanSpace.rooted
  split_ifs
  · rw [turn_label hy]; congr 1; ring
  · rw [sub_zero]

/-- **The step.** -/
theorem node_step (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
    (hnear : S48.LevelNear) (hR : Regular Φ z) {d : ℕ} (hN : NumberConvergence Φ X w z d)
    (hA : ∀ a : List ℕ, a.length < d → ∃ A : NodeData X w a, Level T (Φ.node z a) A.level ∧ Ranked Φ z A)
    (ha : a.length < d) (A : NodeData X w a) (hL : Level T (Φ.node z a) A.level) (hK : Ranked Φ z A)
    (hcons : Consistent T (Φ.node z a) A.level) {e : ℕ} (hG : ∀ i, Good Φ X w z (a ++ [i]) e) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2, J.Exact →
      ∃ F : Frame (A.caller n).disk.filling, F.cap = J ∧
        Fine Φ z a (e + 1) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F (Φ.rooted z a) := by
  intro ε hε
  have hk (n : ℕ) : 0 < (A.caller n).disk.filling.1 := (A.isReroot n).1 ▸ P491.size_pos hL n
  -- fitting pieces
  have hfit (n : ℕ) := fit_pieces (x := NodeData.sample A n) (P656.fan_valid _ _ _ _ _ (A.reads n)) (A.isReroot n)
    (l₀ := A.level.pieces n) (by rw [← A.split n, ← A.word n]; exact hL.2.1 n)
  choose l hl hfl using hfit
  let L : LevelData := { A.level with pieces := l }
  have hL' : Level T (Φ.node z a) L :=
    ⟨hL.1, fun n => by
      change Explores (A.level.x n) (A.level.split n) (A.level.word n) (l n)
      rw [A.split n, A.word n]; exact hl n, hL.2.2⟩
  have hcons' : Consistent T (Φ.node z a) L := hcons
  -- a bad cap at every `n`, if there is one
  let Fits (n : ℕ) (J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2) : Prop :=
    ∃ F : Frame (A.caller n).disk.filling, F.cap = J ∧
      Fine Φ z a (e + 1) ε (NodeData.sample A n) (A.caller n) (A.caller n).disk.dart F (Φ.rooted z a)
  have hbad (n : ℕ) : ∃ J : JoinedDisk (A.caller n).disk.filling.1 (A.caller n).disk.filling.2, J.Exact ∧
      (Fits n J → ∀ J', J'.Exact → Fits n J') := by
    by_cases h : ∃ J, J.Exact ∧ ¬ Fits n J
    · obtain ⟨J, h1, h2⟩ := h
      exact ⟨J, h1, fun h3 => (h2 h3).elim⟩
    · obtain ⟨J, hJ⟩ := (hcap (A.caller n).disk.filling (hk n)).1
      exact ⟨J, hJ, fun _ J' hJ' => by_contra fun h' => h ⟨J', hJ', h'⟩⟩
  choose J hJ hJbad using hbad
  suffices h : ∀ᶠ n in atTop, Fits n (J n) from h.mono fun n hn => hJbad n hn
  obtain ⟨H, hH, hnearH⟩ := glue_level (x := NodeData.sample A) (c := A.caller) (L := L)
    (f := fun n b => (A.caller n).disk.dart (A.reroot n b)) hcap hmap hlifts hhome hnear hR hL' hcons' e (by
      intro i ε hε
      filter_upwards [shift_event A.offset (hG i ε hε), rank_detached hR hN ha A hL hK i] with n ⟨J, hJ, c', hc', F, hF⟩ ⟨ev, h1, h2⟩
      obtain rfl := Option.some.inj ((A.chosen n).symm.trans hJ)
      have hcc := Option.some.inj (h2.symm.trans hc')
      have hdisk : c'.disk = ev.child := by rw [← hcc]; exact P910.detached_disk ..
      refine ⟨c', (child_descend _ _ i).trans ((node_child A n i).symm.trans hc'), ?_⟩
      obtain ⟨g, g1, g2⟩ : ∃ g, (l n)[A.level.step (bySize (Φ.path z a) i) n]? = some ⟨c'.disk.filling, g⟩ ∧
          ∀ b, (A.caller n).disk.dart (A.reroot n (g b)) = c'.disk.dart b := by
        rw [hdisk]; exact hfl n _ ev h1
      refine ⟨g, g1, g2, F, ?_⟩
      rw [← rooted_child hR (hL.2.2.2.2.1 _)]
      exact hF)
    (fun n => turnCap (A.isReroot n) (hk n) (J n)) (fun n => turnCap_exact _ _ _ (hJ n))
  -- transport to the root of the finite disk
  have hy : RegularDisk (T.disk (Φ.node z a)) := hL.2.2.2.1.1
  obtain ⟨δ₁, hδ₁, h1⟩ := P491.uniform_some (half_pos hε)
  obtain ⟨δ, hδ, h2⟩ := P482.label_near hy hδ₁
  have hball (θ : ℝ) : (T.disk (Φ.node z a)).label θ ∈ closedBall (0:ℂ) 1 := by
    have := P184.label_mem (T.disk (Φ.node z a)).length (show (T.disk (Φ.node z a)).1.2 ∈ S04.boundaryCircle by simpa [S04.boundaryCircle] using hy.1) θ
    exact sphere_subset_closedBall (by simpa [S04.boundaryCircle, LoopDisk.label] using this)
  filter_upwards [hnearH (ε / 2) (half_pos hε), source_near hR hN hA ha A hL hδ] with n ⟨h3, h4⟩ h5
  obtain ⟨F, f1, f2, f3⟩ := space_turn (A.isReroot n) (hJ n) (hk n) (hH n) hε
    (fun u v huv => h1 _ (hball u) _ (hball v) (h2 u v huv)) h3 (rooted_same a).1 (rooted_same a).2 (rooted_label hy) h5
  refine ⟨F, f1, f2, fun b hb hlab => ?_⟩
  cases b with
  | nil => exact ⟨_, rfl, id, fun _ => rfl, sits_self hcap F hε⟩
  | cons i b =>
    obtain ⟨c', k1, g, k2, k3⟩ := h4 i b (by simpa using hb) fun j hj =>
      (hlab j hj).trans_le (one_div_le_one_div_of_le (half_pos hε) (half_le_self hε.le))
    exact ⟨c', k1, A.reroot n ∘ g, k2, (f3 _ _ g _ _ k3).mono (half_le_self hε.le)⟩

#print axioms node_step
end CriticalFK.P911
