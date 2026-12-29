import CriticalFK.P1232Seq
import CriticalFK.P1232Replay
import CriticalFK.P492AreaScale

/-! P1232: the root of the finite child and the detached disk together: a kept entry of the root list is the entry of the child with the same count. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

abbrev kidIn (w : Window) (x : FanInput) (a : Tapes) (i : ℕ) : FanInput := (output w (x, a)).2 (pick (rich w x).1 i)
abbrev kidWin (w : Window) (x : FanInput) (i : ℕ) : Window := P799.windows w (rich w x).1 (pick (rich w x).1 i)

/-- The detached disk of rank `i` together with the explicit child. -/
structure Pack (w : Window) (x : FanInput) (a : Tapes) (i : ℕ) (J : JoinedDisk x.1.1 x.1.2) (ev : PeelEvent (ST1.representative J.sample.1))
    (J' : JoinedDisk (kidIn w x a i).1.1 (kidIn w x a i).1.2) (φ : ℕ → ℕ) : Prop where
  per : 2 ≤ x.1.1
  cap : joinedDisk x.1.2 = some J
  step : (callerTrace (seeded J x.2) (startCaller J x.2 w))[pick (rich w x).1 i]? = some ev
  size : ev.child.filling.1 = sizeAt (rich w x).1 (pick (rich w x).1 i)
  pos : 0 < ev.child.filling.1
  child : (callerChildren (seeded J x.2) (startCaller J x.2 w))[i]? = some (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev)
  cap' : joinedDisk (kidIn w x a i).1.2 = some J'
  fill : (kidIn w x a i).1 = ev.child.filling
  seed : P657.SeedMatch (seeded J x.2) (seeded J' (kidIn w x a i).2) (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev)
    (startCaller J' (kidIn w x a i).2 (kidWin w x i)) φ
  source : sourceSeed x.2 ev.child.key = sourceSeed (kidIn w x a i).2 J'.interior.key
  target : (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = true →
    ∀ j, targetSeed x.2 ev.child.key j = targetSeed (kidIn w x a i).2 J'.interior.key j
  unit : ∀ j, targetSeed (kidIn w x a i).2 J'.interior.key j ∈ Ico (0 : ℝ) 1

theorem exists_cap {w : Window} {x : FanInput} {a : Tapes} (hf : Fit x.1.1 w) (hg : GoodSeeds x.2) (hraw : ∀ i, GoodSeeds (rawTapes w (x, a) i))
    (hdense : ∀ i, P657.DenseSeeds (childTapes w x (rawTapes w (x, a)) i)) : ∃ J, joinedDisk x.1.2 = some J := by
  obtain ⟨J, hJ, -⟩ := P957.Gap3_of P804.Gap7_of P799.windows geometry x w a hf.1 hf.2 hg hraw hdense
  exact ⟨J, hJ⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

theorem Setup.pack (h : Setup Φ M d X w z A ν) (i : ℕ) : ∀ᶠ n in atTop, ∃ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ := by
  filter_upwards [h.at_child i, h.root.fit] with n h1 hf
  obtain ⟨hg, hraw, hdense⟩ := h.good n
  obtain ⟨J, hJ⟩ := exists_cap hf hg hraw hdense
  obtain ⟨ev, h2, h3, h4⟩ := h1.2 J hJ
  have h5 : 0 < ev.child.filling.1 := h3 ▸ h1.1
  obtain ⟨h6, J', h7, φ, h8, h9, h10, h11⟩ := root_pair hf.1 hf.2 hg hraw hdense hJ h2 h5
  exact ⟨J, ev, J', φ, hf.1, hJ, h2, h3, h5, h4, h7, h6, h8, h9, h10, h11⟩

theorem start_fresh {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window) : (startCaller J u w).fresh = w.isNone := by
  cases w <;> rfl

/-- The entry `r` of the list of a start window is eligible. -/
def Open {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window) (r : ℕ) : Prop :=
  ∃ t, (startCaller J u w).targetAt (seeded J u) r = some t ∧ t ∈ (startCaller J u w).eligible

theorem mem_window {l : List ℕ} (hl : l.Nodup) {a b t : ℕ} (ht : t ∈ l) : t ∈ (l.take b).drop a ↔ a ≤ l.idxOf t ∧ l.idxOf t < b := by
  have h0 := List.getElem?_idxOf ht
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨m, hm⟩
    rw [List.getElem?_drop, List.getElem?_take] at hm
    split_ifs at hm with h
    rw [idx_of hl hm]; omega
  · rintro ⟨h1, h2⟩
    refine ⟨l.idxOf t - a, ?_⟩
    rw [List.getElem?_drop, List.getElem?_take, show a + (l.idxOf t - a) = l.idxOf t by omega, ite_eq_left h2, h0]

theorem open_iff {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (hD : 0 < D.1) (a b r : ℕ) :
    Open J u (some (a, b)) r ↔ a ≤ slot D.1 (targetSeed u J.interior.key r) ∧ slot D.1 (targetSeed u J.interior.key r) < b := by
  obtain ⟨t, h1, h2, h3⟩ := start_entry J u (some (a, b)) hD r
  rw [show (startCaller J u (some (a, b))).sourceIndex = 0 from rfl, List.rotate_zero] at h3
  rw [← h3, ← mem_window (boundary_nodup _ (interior_inj J)) h2]
  constructor
  · rintro ⟨t', h4, h5⟩
    obtain rfl := Option.some.inj (h1.symm.trans h4)
    exact h5
  · exact fun h => ⟨t, h1, h⟩

section Fixed
variable {w : Window} {x : FanInput} {a : Tapes} {i : ℕ} {J : JoinedDisk x.1.1 x.1.2} {ev : PeelEvent (ST1.representative J.sample.1)}
  {J' : JoinedDisk (kidIn w x a i).1.1 (kidIn w x a i).1.2} {φ : ℕ → ℕ}

theorem Pack.fresh_eq (h : Pack w x a i J ev J' φ) :
    (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = (kidWin w x i).isNone := by
  rw [← start_fresh J' (kidIn w x a i).2]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, S, tw, -, -, -, -, h1, -⟩ := h.seed
  exact h1

theorem kept_shape (h : (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = false) (j : ℕ) :
    (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).targetAt (seeded J x.2) j = (startCaller J x.2 w).targetAt (seeded J x.2) j := by
  rcases P957.detached_shape (seeded J x.2) (startCaller J x.2 w) ev with ⟨pos, h1⟩ | ⟨-, h1⟩
  · rw [h1] at h; exact absurd h (by simp [freshCaller])
  · rw [h1]; rfl

/-- **The kept entries are matched in their order.** -/
theorem Pack.kept_pair (h : Pack w x a i J ev J' φ) {m j r : ℕ} (hj : Nat.nth (Kept J x.2 w ev) m = j)
    (hr : Nat.nth (Open J' (kidIn w x a i).2 (kidWin w x i)) m = r) (hk : Kept J x.2 w ev j) :
    ∃ t', (startCaller J' (kidIn w x a i).2 (kidWin w x i)).targetAt (seeded J' (kidIn w x a i).2) r = some t' ∧
      (startCaller J x.2 w).targetAt (seeded J x.2) j = some (φ t') ∧
      φ t' ∈ (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).eligible ∧
      (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = false := by
  obtain ⟨t, h1, h2, h3⟩ := hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, S, tw, -, -, -, -, -, -, hentry, -⟩ := h.seed
  have h4 := hentry m
  unfold entry at h4
  have e1 : (fun j => ∃ t, (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).targetAt (seeded J x.2) j = some t ∧
      t ∈ (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).eligible) = Kept J x.2 w ev := by
    funext j
    rw [kept_shape h2]
    exact propext ⟨fun ⟨t, a1, a2⟩ => ⟨t, a1, h2, a2⟩, fun ⟨t, a1, _, a2⟩ => ⟨t, a1, a2⟩⟩
  rw [e1, hj, kept_shape h2, h1] at h4
  change _ = Option.map φ (FanCaller.targetAt _ _ (Nat.nth (Open J' (kidIn w x a i).2 (kidWin w x i)) m)) at h4
  rw [hr] at h4
  obtain ⟨t', h5, h6⟩ := Option.map_eq_some_iff.1 h4.symm
  exact ⟨t', h5, by rw [h1, h6], by rw [h6]; exact h3, h2⟩

end Fixed

/-- The limit entry `r` of the child `i` is eligible at the start. -/
def InKid (Φ : FanSpace T Z) (M : Master T) (z : Z) (ν : ℕ → M.N) (i r : ℕ) : Prop :=
  M.marks (ν i) [] (r + 1) ∈ Ioo ((kidRim Φ z i).own (kidRim Φ z i).lo) ((kidRim Φ z i).own (kidRim Φ z i).hi)

theorem Setup.start_eq (h : Setup Φ M d X w z A ν) {i : ℕ} (hb : (kidRim Φ z i).birth = []) :
    kidStart Φ.start (Φ.path z []) i = (true, (kidRim Φ z i).own (kidRim Φ z i).lo, (kidRim Φ z i).own (kidRim Φ z i).hi) := by
  unfold kidStart
  rw [decide_eq_true ((inherits_iff (h.plain []) i).2 hb), kid_eq (h.plain [])]
  rfl

/-- The window of a child which inherits. -/
theorem Setup.window (h : Setup Φ M d X w z A ν) {i : ℕ} (hb : (kidRim Φ z i).birth = []) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ a b, kidWin (w n) (X n) i = some (a, b) ∧
      |(kidRim Φ z i).own (kidRim Φ z i).lo - (a : ℝ) / sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i)| < δ ∧
      |(kidRim Φ z i).own (kidRim Φ z i).hi - (b : ℝ) / sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i)| < δ := by
  filter_upwards [h.root.step i δ hδ] with n h1
  have h2 := h1.2.2.2.1
  rw [h.start_eq hb] at h2
  change StartClose δ _ (toStart (ratio (_, kidWin (w n) (X n) i))) at h2
  cases hw : kidWin (w n) (X n) i with
  | none => rw [hw] at h2; exact absurd h2 (by simp [toStart, ratio, StartClose])
  | some q =>
    rw [hw] at h2
    exact ⟨q.1, q.2, rfl, h2⟩

theorem Setup.size_top (h : Setup Φ M d X w z A ν) (i : ℕ) :
    Tendsto (fun n => (sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) : ℝ) / (X n).1.1) atTop
      (𝓝 (S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i))) ∧
    Tendsto (fun n => sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i)) atTop atTop := by
  have h1 : Tendsto (fun n => (sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) : ℝ) / (X n).1.1) atTop
      (𝓝 (S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i))) :=
    Metric.tendsto_nhds.2 fun ε hε => (h.root.step i ε hε).mono fun n hn => by rw [Real.dist_eq]; exact hn.2.1
  exact ⟨h1, P492.perimeter_tendsto (h.size_pos i) h.root.size h1⟩

/-- The numbers of the finite child converge. -/
theorem Setup.kid_target (h : Setup Φ M d X w z A ν) (i r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J', joinedDisk (kidIn (w n) (X n) (A n) i).1.2 = some J' →
      |targetSeed (kidIn (w n) (X n) (A n) i).2 J'.interior.key r - M.marks (ν i) [] (r + 1)| < ε := by
  have he : 0 < min ε (1 / ((r : ℝ) + 1)) := lt_min hε (by positivity)
  filter_upwards [h.child i _ he] with n ⟨J, hJ, h1⟩ J' hJ'
  obtain rfl := Option.some.inj (hJ.symm.trans hJ')
  obtain ⟨c, hc, h2, -⟩ := h1 [] (Nat.zero_le _) (by simp)
  obtain rfl := Option.some.inj hc
  have h3 := h2.2.2.2.2.2.1 r (by
    have h4 : min ε (1 / ((r : ℝ) + 1)) ≤ 1 / ((r : ℝ) + 1) := min_le_right _ _
    have h5 := one_div_le_one_div_of_le he h4
    rw [one_div_one_div] at h5; linarith)
  rw [start_pool] at h3
  have h4 : ((Below Φ M z i).rim (ν i) []).birth = [] := (start_std _).1
  rw [h4] at h3
  exact h3.trans_le (min_le_left _ _)

/-- **Same entries in the child.** -/
theorem Setup.open_iff (h : Setup Φ M d X w z A ν) {i : ℕ} (hb : (kidRim Φ z i).birth = []) (r : ℕ) :
    ∀ᶠ n in atTop, ∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ →
      (Open J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i) r ↔ InKid Φ M z ν i r) := by
  have hne := h.ends i r
  rw [h.start_eq hb] at hne
  set v := M.marks (ν i) [] (r + 1) with hv
  set lo := (kidRim Φ z i).own (kidRim Φ z i).lo with hlo
  set hi := (kidRim Φ z i).own (kidRim Φ z i).hi with hhi
  dsimp only at hne
  have h1 := abs_pos.2 (sub_ne_zero.2 hne.1)
  have h2 := abs_pos.2 (sub_ne_zero.2 hne.2)
  obtain ⟨δ, hδ, h3, h4⟩ : ∃ δ > 0, 4 * δ ≤ |v - lo| ∧ 4 * δ ≤ |v - hi| :=
    ⟨min |v - lo| |v - hi| / 4, by have := lt_min h1 h2; positivity, by have := min_le_left |v - lo| |v - hi|; linarith,
      by have := min_le_right |v - lo| |v - hi|; linarith⟩
  have hinv : Tendsto (fun n => 1 / (sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (h.size_top i).2
  filter_upwards [h.window hb hδ, h.kid_target i r hδ, hinv.eventually_lt_const hδ] with n ⟨a, b, hw, ha, hb'⟩ h5 h6 J ev J' φ hP
  have hper : (kidIn (w n) (X n) (A n) i).1.1 = sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) := by rw [hP.fill, hP.size]
  have hpos : 0 < (kidIn (w n) (X n) (A n) i).1.1 := by rw [hP.fill]; exact hP.pos
  have h7 := h5 J' hP.cap'
  obtain ⟨h8, h9⟩ := slot_near hpos (hP.unit r)
  rw [hw, P1232.open_iff J' _ hpos]
  rw [← hper] at ha hb' h6
  change _ ↔ v ∈ Ioo lo hi
  clear hP hper h5
  generalize targetSeed (kidIn (w n) (X n) (A n) i).2 J'.interior.key r = u at *
  generalize slot (kidIn (w n) (X n) (A n) i).1.1 u = s at *
  clear J'
  generalize (kidIn (w n) (X n) (A n) i).1.1 = P at *
  have hP' : (0 : ℝ) < P := by exact_mod_cast hpos
  rw [abs_lt] at ha hb' h7
  have k1 : a ≤ s ↔ (a : ℝ) / P ≤ s / P := by rw [div_le_div_iff_of_pos_right hP']; exact Nat.cast_le.symm
  have k2 : s < b ↔ (s : ℝ) / P < b / P := by rw [div_lt_div_iff_of_pos_right hP']; exact Nat.cast_lt.symm
  rw [k1, k2, mem_Ioo]
  refine and_congr ?_ ?_
  · rcases le_total 0 (v - lo) with hs | hs
    · rw [abs_of_nonneg hs] at h3
      exact iff_of_true (by linarith [ha.1, h7.1]) (by linarith)
    · rw [abs_of_nonpos hs] at h3
      exact iff_of_false (by intro h; linarith [ha.2, h7.2]) (by linarith)
  · rcases le_total 0 (v - hi) with hs | hs
    · rw [abs_of_nonneg hs] at h4
      exact iff_of_false (by intro h; linarith [hb'.1, h7.1]) (by linarith)
    · rw [abs_of_nonpos hs] at h4
      exact iff_of_true (by linarith [hb'.2, h7.2]) (by linarith)

/-- **A kept entry** is the entry `r` of the child, in the limit and finally on the finite side. -/
theorem Setup.pair (h : Setup Φ M d X w z A ν) {i : ℕ} (hb : (kidRim Φ z i).birth = []) {j : ℕ} (hj : In Φ z i j) :
    ∃ r, InKid Φ M z ν i r ∧ (kidRim Φ z i).own (Φ.marks z [] (j + 1)) = M.marks (ν i) [] (r + 1) ∧
      ∀ᶠ n in atTop, ∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ →
      ∃ t', (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)).targetAt (seeded J' (kidIn (w n) (X n) (A n) i).2) r = some t' ∧
      (startCaller J (X n).2 (w n)).targetAt (seeded J (X n).2) j = some (φ t') ∧
      φ t' ∈ (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).eligible ∧
      (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).fresh = false := by
  obtain ⟨-, hq, h1⟩ := (h.sub i).2.2.2.2 ((inherits_iff (h.plain []) i).2 hb)
  rw [kid_eq (h.plain [])] at hq h1
  change {r | InKid Φ M z ν i r}.Infinite at hq
  set m := Nat.count (In Φ z i) j with hm
  have h2 : (kidRim Φ z i).own (Φ.marks z [] (Nat.nth (In Φ z i) m + 1)) = M.marks (ν i) [] (Nat.nth (InKid Φ M z ν i) m + 1) := h1 m
  rw [Nat.nth_count hj] at h2
  set r := Nat.nth (InKid Φ M z ν i) m with hr
  have h3 : InKid Φ M z ν i r := Nat.nth_mem_of_infinite hq m
  have h4 : Nat.count (InKid Φ M z ν i) r = m := Nat.count_nth_of_infinite hq m
  refine ⟨r, h3, h2, ?_⟩
  have h5 : ∀ᶠ n in atTop, ∀ j' ∈ Finset.range (j + 1), ∀ J, joinedDisk (X n).1.2 = some J → ∀ ev,
      (callerTrace (seeded J (X n).2) (startCaller J (X n).2 (w n)))[pick (rich (w n) (X n)).1 i]? = some ev →
      (Kept J (X n).2 (w n) ev j' ↔ In Φ z i j') := (Filter.eventually_all_finset _).2 fun j' _ => h.kept_iff hb j'
  have h6 : ∀ᶠ n in atTop, ∀ r' ∈ Finset.range (r + 1), ∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ →
      (Open J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i) r' ↔ InKid Φ M z ν i r') :=
    (Filter.eventually_all_finset _).2 fun r' _ => h.open_iff hb r'
  filter_upwards [h5, h6] with n h7 h8 J ev J' φ hP
  refine hP.kept_pair (m := m) ?_ ?_ ((h7 j (by simp) J hP.cap ev hP.step).2 hj)
  · exact nth_transfer (fun j' hj' => (h7 j' (by simp; omega) J hP.cap ev hP.step).symm) hj
  · rw [← h4]
    exact nth_transfer (fun r' hr' => (h8 r' (by simp; omega) J ev J' φ hP).symm) h3

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.pair
