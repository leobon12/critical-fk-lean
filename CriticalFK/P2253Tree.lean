import CriticalFK.P2253Good
import CriticalFK.P1158Tree
import CriticalFK.P2217
import CriticalFK.P2221

/-! P2253, part 2, the tree. A `Place` of a caller is the list of its rim or the list of one of its sides at any step. **Any two places of one finite map agree** (`Two`), if w is smaller than the sides at the start of the callers between them:
one caller above the other by `Carry` along the line of children, incomparable callers have no common label. In the limit all sides at the start are positive, so w may be a small multiple of the scale (`agree_ev`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2253
open I01 S08 S03 P799 P961 P965 P872 P1647
open P873 (child)
open P865 (Under)
open P1153 P1374 P1644

variable {x : PalmSample} {w : ℕ} {S : List ℕ} {a b g l : S12.Address}

/-- The caller works, and both sides are longer than w at the start. -/
def Nice (x : PalmSample) (w : ℕ) (g : S12.Address) : Prop :=
  ∃ n c, mosaicCaller x n = some c ∧ finiteCaller x g = some c ∧ 0 < (mosaicTrace x n).length ∧ ∀ s, w < sideLen x n 0 s

/-- The child i is cut off by a step. -/
def Born (x : PalmSample) (g : S12.Address) (i : ℕ) : Prop :=
  ∃ (c : FanCaller (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) (I : ℕ), finiteCaller x g = some c ∧ (requestTrace x g)[I]? = some e ∧ finiteCaller x (child g i) = some (detachedCaller x.2.1 c e)

/-- The labels S are old in the disk of g, and good on its rim. -/
def Carry (x : PalmSample) (w : ℕ) (S : List ℕ) (g : S12.Address) : Prop := ∃ c, finiteCaller x g = some c ∧ OldBoundary S c.disk ∧ Good w S c.disk.boundary

theorem names {n : S12.Address} {c} (h1 : mosaicCaller x n = some c) (h2 : finiteCaller x g = some c) : mosaicCaller x n = finiteCaller x g := h1.trans h2.symm

/-- From the rim to all sides. -/
theorem Carry.side (H : Carry x w S g) (N : Nice x w g) {i : ℕ} {z} (hz : requestState x g i = some z) : OldBoundary S z.disk ∧ ∀ s, Good w S (z.frame.sideList s) := by
  obtain ⟨n, c, h1, h2, h0, hw⟩ := N
  obtain ⟨c', h2', hS, G⟩ := H
  cases h2.symm.trans h2'
  rw [← P873.state_same (names h1 h2)] at hz
  obtain ⟨z0, R, hd⟩ := rim_of h1 h0
  have hS0 : OldBoundary S z0.disk := hd ▸ hS
  refine ⟨old_state h1 (Nat.zero_le _) R.state hz hS0, fun s => side_step h1 h0 (Nat.zero_le _) R.state hz hS0 (G.trans (rim_side R hw s) fun v _ hv => ?_)⟩
  have := side_bd (valid_state h1 h0 R.state) hv
  rwa [R.bd] at this

/-- **To a child.** -/
theorem Carry.kid (H : Carry x w S g) (N : Nice x w g) {i : ℕ} (B : Born x g i) : Carry x w S (child g i) := by
  obtain ⟨c, e, I, b1, b2, b3⟩ := B
  obtain ⟨n, c', h1, h2, -, -⟩ := id N
  cases h2.symm.trans b1
  have hf := names h1 h2
  rw [← P873.trace_same hf] at b2
  obtain ⟨z, hz, -⟩ := step_data h1 b2
  obtain ⟨k1, k2⟩ := H.side N (P873.state_same hf I ▸ hz)
  obtain ⟨k3, k4⟩ := side_child h1 hz b2 k1 k2
  exact ⟨_, b3, by rw [P505.detachedCaller_disk]; exact k3, by rw [P505.detachedCaller_disk]; exact k4⟩

/-- A line of children from b to l. -/
def Way (x : PalmSample) (w : ℕ) (b l : S12.Address) : Prop := Relation.ReflTransGen (fun u v => Nice x w u ∧ ∃ i, v = child u i ∧ Born x u i) b l

theorem Carry.way (H : Carry x w S b) (W : Way x w b l) : Carry x w S l := by
  induction W with
  | refl => exact H
  | tail _ h ih =>
    obtain ⟨N, i, rfl, B⟩ := h
    exact ih.kid N B

theorem Carry.rim {c} (h : finiteCaller x g = some c) (hN : Nice x w g) : Carry x w c.disk.boundary g := by
  obtain ⟨n, c', h1, h2, -, -⟩ := hN
  cases h2.symm.trans h
  have hv := mosaic_valid h1
  exact ⟨c, h, oldBoundary_of_subset hv.1 fun _ h => h, .refl (P656.boundary_nodup _ hv.1)⟩

theorem side_nodup {f : SlotFrame} (hb : f.Valid) (s : F14.Side) : (f.sideList s).Nodup := by
  have h3 := (List.nodup_cons.1 hb).2
  rw [List.nodup_append] at h3
  cases s
  · exact (List.nodup_append.1 h3.1).1
  · exact List.nodup_reverse.1 h3.2.1

/-- From a side to all later sides. -/
theorem side_later (N : Nice x w g) {i i' : ℕ} (hi : i ≤ i') {z z'} (hz : requestState x g i = some z) (hz' : requestState x g i' = some z') (s : F14.Side) :
    OldBoundary (z.frame.sideList s) z'.disk ∧ ∀ s', Good w (z.frame.sideList s) (z'.frame.sideList s') := by
  obtain ⟨n, c, h1, h2, h0, hw⟩ := N
  rw [← P873.state_same (names h1 h2)] at hz hz'
  have vz := valid_state h1 h0 hz
  have hS : OldBoundary (z.frame.sideList s) z.disk := oldBoundary_of_subset vz.1 fun _ h => side_bd vz h
  refine ⟨old_state h1 hi hz hz' hS, fun s' => side_step h1 h0 hi hz hz' hS ?_⟩
  by_cases h : s = s'
  · subst h; exact .refl (side_nodup vz.2.1 s)
  · refine .none fun v k1 k2 => h ?_
    obtain ⟨_, k1⟩ := List.mem_iff_getElem?.1 k1
    obtain ⟨_, k2⟩ := List.mem_iff_getElem?.1 k2
    exact (side_unique vz.2.1 k1 k2).1

/-- From a side to every child: a child which is born earlier has no dart in common with the disk. -/
theorem Carry.start (N : Nice x w g) {i : ℕ} {z} (hz : requestState x g i = some z) (s : F14.Side) {k : ℕ} (B : Born x g k) : Carry x w (z.frame.sideList s) (child g k) := by
  obtain ⟨c, e, I, b1, b2, b3⟩ := B
  obtain ⟨n, c', h1, h2, h0, -⟩ := id N
  cases h2.symm.trans b1
  have hf := names h1 h2
  rw [← P873.trace_same hf] at b2
  obtain ⟨y, hy, -, -, hsp, hn⟩ := step_data h1 b2
  refine ⟨_, b3, ?_⟩
  rw [P505.detachedCaller_disk]
  rcases le_or_gt i I with hi | hi
  · obtain ⟨k1, k2⟩ := side_later N hi hz (P873.state_same hf I ▸ hy) s
    exact side_child h1 hy b2 k1 k2
  · have hz' := hz
    rw [← P873.state_same hf] at hz'
    have key : ∀ v ∈ z.frame.sideList s, ∀ d, sideNumber (e.child.dart d) = v → False := fun v hv d hd => by
      obtain ⟨d', q1, q2⟩ := slot_of (side_bd (valid_state h1 h0 hz') hv)
      obtain rfl := P656.sideNumber_injective (q2.trans hd.symm)
      exact Set.disjoint_left.1 hsp.disj ⟨d, rfl⟩ ((state_anti h1 hi hn hz').2 q1)
    refine ⟨fun d hd => (key _ hd d rfl).elim, .none fun v h3 h4 => ?_⟩
    obtain ⟨_, ⟨d, rfl⟩, hd⟩ := slot_of h4
    exact key v h3 d hd

/-- The list of the rim of a caller, or of one of its sides at any step. -/
def Place (x : PalmSample) (g : S12.Address) (X : List ℕ) : Prop :=
  (∃ c, finiteCaller x g = some c ∧ X = c.disk.boundary) ∨ ∃ i z s, requestState x g i = some z ∧ X = z.frame.sideList s

theorem Carry.place (H : Carry x w S g) (N : Nice x w g) {Y : List ℕ} (P : Place x g Y) : Good w S Y := by
  rcases P with ⟨c, h1, rfl⟩ | ⟨i, z, s, h1, rfl⟩
  · obtain ⟨c', h2, -, G⟩ := H
    cases h1.symm.trans h2; exact G
  · exact (H.side N h1).2 s

/-- One caller. -/
theorem two_same (N : Nice x w g) {X Y : List ℕ} (P : Place x g X) (P' : Place x g Y) : Two w X Y := by
  rcases P with ⟨c, h1, rfl⟩ | ⟨i, z, s, h1, rfl⟩
  · exact ((Carry.rim h1 N).place N P').two
  rcases P' with ⟨c, h2, rfl⟩ | ⟨i', z', s', h2, rfl⟩
  · exact ((Carry.rim h2 N).place N (.inr ⟨i, z, s, h1, rfl⟩)).two.symm
  rcases le_total i i' with h | h
  · exact ((side_later N h h1 h2 s).2 s').two
  · exact ((side_later N h h2 h1 s').2 s).two.symm

/-- One caller below the other. -/
theorem two_below (N : Nice x w a) {i : ℕ} (B : Born x a i) (W : Way x w (child a i) l) (N' : Nice x w l) {X Y : List ℕ} (P : Place x a X) (P' : Place x l Y) : Two w X Y := by
  refine Good.two (Carry.place (Carry.way ?_ W) N' P')
  rcases P with ⟨c, h1, rfl⟩ | ⟨i', z, s, h1, rfl⟩
  · exact (Carry.rim h1 N).kid N B
  · exact Carry.start N h1 s B

theorem Place.dart (N : Nice x w g) {X : List ℕ} (P : Place x g X) : ∃ c, finiteCaller x g = some c ∧ ∀ v ∈ X, ∃ d ∈ range c.disk.dart, sideNumber d = v := by
  obtain ⟨n, c, h1, h2, h0, -⟩ := N
  refine ⟨c, h2, fun v hv => ?_⟩
  rcases P with ⟨c', h3, rfl⟩ | ⟨i, z, s, h3, rfl⟩
  · cases h2.symm.trans h3; exact slot_of hv
  · rw [← P873.state_same (names h1 h2)] at h3
    obtain ⟨d, hd, e⟩ := slot_of (side_bd (valid_state h1 h0 h3) hv)
    exact ⟨d, (state_anti h1 (Nat.zero_le _) (P874.requestState_zero h1) h3).2 hd, e⟩

/-- Incomparable callers. -/
theorem two_apart (N : Nice x w a) (N' : Nice x w l) (h1 : a ≠ l) (h2 : ¬ P594.Above a l) (h3 : ¬ P594.Above l a) {X Y : List ℕ} (P : Place x a X) (P' : Place x l Y) : Two w X Y := by
  obtain ⟨c, hc, k1⟩ := P.dart N
  obtain ⟨c', hc', k2⟩ := P'.dart N'
  have D : Disjoint (range c.disk.dart) (range c'.disk.dart) := by
    by_cases h : l <+: a
    · by_cases h' : a <+: l
      · exact absurd (h'.eq_of_length_le h.length_le) h1
      · exact (P1158.callers_apart hc' hc h' h3).symm
    · exact P1158.callers_apart hc hc' h h2
  refine (Good.none fun v h h' => ?_).two
  obtain ⟨d, hd, e⟩ := k1 v h
  obtain ⟨d', hd', e'⟩ := k2 v h'
  obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
  exact Set.disjoint_left.1 D hd hd'

theorem under_append (h : a ≠ []) (t : List ℕ) : Under a (a ++ t) := by
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton t i ih =>
    refine .tail ih ⟨i, ?_⟩
    rw [child, ite_eq_right (by simp [h]), List.append_assoc]

theorem above_way (h : P594.Above a l) : ∃ i, Under (child a i) l := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, ⟨t, rfl⟩, h2⟩
  · rcases l with _ | ⟨_ | i, t⟩
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact ⟨i, under_append (a := [i + 1]) (by simp) t⟩
  · rcases t with _ | ⟨i, t⟩
    · simp at h2
    · refine ⟨i, ?_⟩
      have := under_append (a := a ++ [i]) (by simp) t
      rwa [List.append_assoc, List.singleton_append, show a ++ [i] = child a i by simp [child, h1]] at this

/-! ### In the limit -/

section limit
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- The callers between b and l are nice from some size on, for all small w. -/
theorem nice_ev (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) (g : S12.Address) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w : ℕ, (w : ℝ) ≤ δ * y.primary.scale j → Nice (y.primary.finite j ω) w g := by
  have T := S.sam.typ
  have G := T.base
  obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all S.sam.fine.good) S.sam.fine.requests g
  obtain ⟨v, hv, hg⟩ := P964.present T.conv.good g
  have hFg : Fine (side (path v), life v) := by
    have := (hF g).1; unfold P1160.val at this; rw [hv] at this; exact this
  have pos : ∀ k, 0 < sw v k 0 := fun k => by
    obtain ⟨k₁, hne, -⟩ := other k
    exact not_le.1 fun h => hFg 0 0 0 (by exact_mod_cast hg.life_pos) ⟨k, k₁, hne, .inr (.inl (.inl h))⟩
  obtain ⟨δ, d0, d1⟩ := exists_between (lt_min (pos 0) (pos 1))
  refine ⟨δ, d0, ?_⟩
  have ev : ∀ k, ∀ᶠ j in atTop, δ * y.primary.scale j < len y.primary ω g j 0 k := fun k => by
    have h : δ < sw v k 0 := by
      have := lt_min_iff.1 d1
      fin_cases k
      exacts [this.1, this.2]
    filter_upwards [(P1798.start_lim G hv hFg hg.life_pos k).eventually_const_lt h, G.scale.eventually_gt_atTop 0] with j h1 h2
    exact (lt_div_iff₀ h2).1 h1
  filter_upwards [hn, (P872.present_ae (T.conv.node g)).2 v hv hg.life_pos, ev 0, ev 1] with j h1 ⟨c, h2, h3⟩ h4 h5 w hw
  have h6 := h1.trans h2
  refine ⟨n, c, h6, h2, by simpa [mosaicTrace, h6] using h3, ?_⟩
  obtain ⟨z, hz⟩ := P2221.state_ex h6 (Nat.zero_le _)
  have key : ∀ k : Fin 2, w < sideLen (y.primary.finite j ω) n 0 (P2178.sideName k) := fun k => by
    rw [P2221.len_eq h1 hz]
    have h7 : (w : ℝ) < len y.primary ω g j 0 k := by fin_cases k; exacts [hw.trans_lt h4, hw.trans_lt h5]
    exact_mod_cast h7
  rintro (_ | _)
  exacts [key 0, key 1]

theorem born_ev (S : P1860.Fit y ω) (g : S12.Address) (i : ℕ) : ∀ᶠ j in atTop, Born (y.primary.finite j ω) g i := by
  have key : ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] → ∀ᶠ j in atTop, ∃ (c : FanCaller (ST1.representative (y.primary.finite j ω).2.1.1.1)) (e : PeelEvent (ST1.representative (y.primary.finite j ω).2.1.1.1)) (I : ℕ),
      finiteCaller (y.primary.finite j ω) a = some c ∧ (requestTrace (y.primary.finite j ω) a)[I]? = some e ∧ finiteCaller (y.primary.finite j ω) (a ++ [i]) = some (detachedCaller (y.primary.finite j ω).2.1 c e) := fun a i h => by
    obtain ⟨f, κ, κ', r, r', t, η, -, -, -, -, h⟩ := S.sam.fine.requests a i h (P1160.present_all S.sam.fine.good _)
    filter_upwards [h] with j ⟨_, s, e, c, b1, _, _, _, b5, b6⟩
    obtain ⟨I, -, h4⟩ := Option.bind_eq_some_iff.1 b1
    obtain ⟨e', h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    cases Option.some.inj h6
    exact ⟨c, e, s, b5, h5, b6⟩
  unfold Born child
  split_ifs with h
  · subst h; exact key [] (i + 1) (by simp)
  · exact key g i fun e => h (List.length_eq_zero_iff.1 (by simpa using congrArg List.length e))

theorem way_ev (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) (h : Under b l) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w : ℕ, (w : ℝ) ≤ δ * y.primary.scale j → Way (y.primary.finite j ω) w b l := by
  induction h with
  | refl => exact ⟨1, one_pos, .of_forall fun j w _ => .refl⟩
  | @tail u v _ h ih =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨δ, d0, h1⟩ := ih
    obtain ⟨δ', d0', h2⟩ := nice_ev S hF u
    refine ⟨min δ δ', lt_min d0 d0', ?_⟩
    filter_upwards [h1, h2, born_ev S u i, S.sam.fine.base.scale.eventually_gt_atTop 0] with j k1 k2 k3 k4 w hw
    exact .tail (k1 w (hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k4.le))) ⟨k2 w (hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) k4.le)), i, rfl, k3⟩

/-- **Any two places agree**, for small w. -/
theorem agree_ev (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) (a l : S12.Address) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w : ℕ, (w : ℝ) ≤ δ * y.primary.scale j →
    ∀ X Y, Place (y.primary.finite j ω) a X → Place (y.primary.finite j ω) l Y → Two w X Y := by
  have below : ∀ a l, P594.Above a l → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ w : ℕ, (w : ℝ) ≤ δ * y.primary.scale j →
      ∀ X Y, Place (y.primary.finite j ω) a X → Place (y.primary.finite j ω) l Y → Two w X Y := fun a l h => by
    obtain ⟨i, hi⟩ := above_way h
    obtain ⟨δ₁, d1, h1⟩ := nice_ev S hF a
    obtain ⟨δ₂, d2, h2⟩ := nice_ev S hF l
    obtain ⟨δ₃, d3, h3⟩ := way_ev S hF hi
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min d1 (lt_min d2 d3), ?_⟩
    filter_upwards [h1, h2, h3, born_ev S a i, S.sam.fine.base.scale.eventually_gt_atTop 0] with j k1 k2 k3 k4 k5 w hw X Y P P'
    have m : ∀ {δ}, min δ₁ (min δ₂ δ₃) ≤ δ → (w : ℝ) ≤ δ * y.primary.scale j := fun h => hw.trans (mul_le_mul_of_nonneg_right h k5.le)
    exact two_below (k1 w (m (min_le_left _ _))) k4 (k3 w (m ((min_le_right _ _).trans (min_le_right _ _)))) (k2 w (m ((min_le_right _ _).trans (min_le_left _ _)))) P P'
  by_cases e : a = l
  · subst e
    obtain ⟨δ₁, d1, h1⟩ := nice_ev S hF a
    exact ⟨δ₁, d1, h1.mono fun j k w hw X Y P P' => two_same (k w hw) P P'⟩
  by_cases h : P594.Above a l
  · exact below a l h
  by_cases h' : P594.Above l a
  · obtain ⟨δ, d, h1⟩ := below l a h'
    exact ⟨δ, d, h1.mono fun j k w hw X Y P P' => (k w hw Y X P' P).symm⟩
  obtain ⟨δ₁, d1, h1⟩ := nice_ev S hF a
  obtain ⟨δ₂, d2, h2⟩ := nice_ev S hF l
  refine ⟨min δ₁ δ₂, lt_min d1 d2, ?_⟩
  filter_upwards [h1, h2, S.sam.fine.base.scale.eventually_gt_atTop 0] with j k1 k2 k5 w hw X Y P P'
  exact two_apart (k1 w (hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k5.le))) (k2 w (hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) k5.le))) e h h' P P'

end limit
end CriticalFK.P2253
