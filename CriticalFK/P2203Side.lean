import CriticalFK.P2253Tree
import CriticalFK.P2250

/-! P2203, part 3: **a common label shows the same side.** `On x a v`: the label v is on the rim of what is left of the caller a at some step. If this holds for the callers a and c, both work inside of the same ring: `roof a = roof c` (`same_roof`).
A label on the rim of a stays on the rim of every caller below a which contains it; the rim of a positive child has only new labels (`P961.face_child_new`), so all children between a and c are negative. Callers which are not one below the other have no common label. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2203
open I01 S08 S03 P799 P961 P965 P872 P1647 P2253
open P873 (child)
open P865 (Under)
open P2153 (roof)

variable {x : PalmSample} {a g l : S12.Address} {v : ℕ}

/-- The label is on the rim of the caller a at some step. -/
def On (x : PalmSample) (a : S12.Address) (v : ℕ) : Prop := ∃ i z, requestState x a i = some z ∧ v ∈ z.disk.boundary
/-- The label belongs to the disk of the caller g. -/
def Has (x : PalmSample) (g : S12.Address) (v : ℕ) : Prop := ∃ c, finiteCaller x g = some c ∧ ∃ d ∈ range c.disk.dart, sideNumber d = v
/-- If the label belongs to the disk of g, it is on its rim. -/
def Old (x : PalmSample) (g : S12.Address) (v : ℕ) : Prop := ∃ c, finiteCaller x g = some c ∧ OldBoundary [v] c.disk
/-- The caller at g, if there is one, is positive only if p holds. -/
def Sgn (x : PalmSample) (g : S12.Address) (p : Prop) : Prop := ∀ c, finiteCaller x g = some c → c.positive = true ∨ ¬ p

theorem to_child (N : Nice x 0 g) {i : ℕ} {z} (hz : requestState x g i = some z) (hS : OldBoundary [v] z.disk) {k : ℕ} (B : Born x g k) (h : i = 0 ∨ v ∈ z.disk.boundary) {p : Prop} (hp : Sgn x (child g k) p) :
    Old x (child g k) v ∧ (Has x (child g k) v → Has x g v ∧ ¬ p) := by
  obtain ⟨c, e, I, b1, b2, b3⟩ := B
  obtain ⟨n, c', h1, h2, h0, -⟩ := id N
  cases h2.symm.trans b1
  have hf := names h1 h2
  rw [← P873.trace_same hf] at b2
  obtain ⟨y, hy, hv, -, hsp, hn⟩ := step_data h1 b2
  rw [← P873.state_same hf] at hz
  obtain ⟨f, hf', hfe⟩ := (P659.event_sub hv).1
  have up : Has x (child g k) v → Has x g v := by
    rintro ⟨d, d1, d2⟩
    cases b3.symm.trans d1
    refine ⟨_, h2, ?_⟩
    rw [P505.detachedCaller_disk] at d2
    obtain ⟨_, ⟨q, rfl⟩, d2⟩ := d2
    exact ⟨_, (state_anti h1 (Nat.zero_le _) (P874.requestState_zero h1) hy).2 ⟨f q, (hfe q).symm⟩, d2⟩
  by_cases hi : i ≤ I
  · have hS' := old_state h1 hi hz hy hS
    have k1 := oldBoundary_sub hS' hf' hfe
    refine ⟨⟨_, b3, by rw [P505.detachedCaller_disk]; exact k1⟩, fun H => ⟨up H, ?_⟩⟩
    obtain ⟨d, d1, d2⟩ := H
    cases b3.symm.trans d1
    rw [P505.detachedCaller_disk] at d2
    have k2 := old_mem k1 (List.mem_singleton_self v) d2
    refine (hp _ b3).resolve_left fun h => ?_
    cases hs : e.step with
    | face s runs => exact P961.face_child_new hv hS' hs v k2 (List.mem_singleton_self v)
    | bridge s j =>
      simp only [detachedCaller, hs] at h
      split_ifs at h <;> simp [freshCaller] at h
  · have hm : v ∈ z.disk.boundary := h.resolve_left (by omega)
    have key : ∀ d ∈ range e.child.dart, sideNumber d = v → False := fun d hd e' => by
      obtain ⟨d', q1, q2⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective (q2.trans e'.symm)
      exact Set.disjoint_left.1 hsp.disj hd ((state_anti h1 (by omega) hn hz).2 q1)
    refine ⟨⟨_, b3, ?_⟩, fun ⟨d, d1, d2⟩ => ?_⟩
    · rw [P505.detachedCaller_disk]
      exact fun q hq => (key _ ⟨q, rfl⟩ (List.mem_singleton.1 hq)).elim
    · cases b3.symm.trans d1
      rw [P505.detachedCaller_disk] at d2
      obtain ⟨q, q1, q2⟩ := d2
      exact (key q q1 q2).elim

/-- The disk of a caller is its state at the step 0. -/
theorem rim_on (N : Nice x 0 g) {c} (h : finiteCaller x g = some c) : ∃ z, requestState x g 0 = some z ∧ z.disk = c.disk := by
  obtain ⟨n, c', h1, h2, h0, -⟩ := N
  cases h2.symm.trans h
  obtain ⟨z, R, e⟩ := rim_of h1 h0
  exact ⟨z, by rw [← P873.state_same (names h1 h2)]; exact R.state, e⟩

theorem On.has (N : Nice x 0 g) (h : On x g v) : Has x g v := by
  obtain ⟨n, c, h1, h2, -, -⟩ := N
  obtain ⟨i, z, h3, h4⟩ := h
  rw [← P873.state_same (names h1 h2)] at h3
  obtain ⟨d, hd, e⟩ := slot_of h4
  exact ⟨c, h2, d, (state_anti h1 (Nat.zero_le _) (P874.requestState_zero h1) h3).2 hd, e⟩

theorem apart (H : Has x a v) (H' : Has x l v) (h1 : a ≠ l) (h2 : ¬ P594.Above a l) (h3 : ¬ P594.Above l a) : False := by
  obtain ⟨c, hc, d, hd, e⟩ := H
  obtain ⟨c', hc', d', hd', e'⟩ := H'
  have D : Disjoint (range c.disk.dart) (range c'.disk.dart) := by
    by_cases h : l <+: a
    · by_cases h' : a <+: l
      · exact absurd (h'.eq_of_length_le h.length_le) h1
      · exact (P1158.callers_apart hc' hc h' h3).symm
    · exact P1158.callers_apart hc hc' h h2
  obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
  exact Set.disjoint_left.1 D hd hd'

section limit
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

theorem nice_zero (S : P1860.Fit y ω) (hF : ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit ω) A)) (g : S12.Address) : ∀ᶠ j in atTop, Nice (y.primary.finite j ω) 0 g := by
  obtain ⟨δ, d0, h⟩ := nice_ev S hF g
  filter_upwards [h, S.sam.fine.base.scale.eventually_gt_atTop 0] with j k1 k2
  exact k1 0 (by simpa using (mul_pos d0 k2).le)

theorem sgn_ev (S : P1860.Fit y ω) (g : S12.Address) : ∀ᶠ j in atTop, Sgn (y.primary.finite j ω) g (P1823.SignAt (surfaceInput y ω).1 g) := by
  have F := P2066.facts_of S
  have hv := F.tree.node g
  filter_upwards [P1587.signs_ev (p := y.primary) hv (S.sam.fine.base.node g)] with j h c hc
  by_cases hs : P1823.SignAt (surfaceInput y ω).1 g
  · left
    unfold P1823.SignAt at hs
    rw [hv] at hs
    exact (h c hc).1.trans hs
  · exact .inr hs

theorem down (S : P1860.Fit y ω) (hF : ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit ω) A)) {b : S12.Address} (h : Under b l) :
    ∀ᶠ j in atTop, ∀ v, Old (y.primary.finite j ω) b v → Old (y.primary.finite j ω) l v ∧ (Has (y.primary.finite j ω) l v → Has (y.primary.finite j ω) b v ∧ roof (surfaceInput y ω) l = roof (surfaceInput y ω) b) := by
  induction h with
  | refl => exact .of_forall fun j v h => ⟨h, fun h => ⟨h, rfl⟩⟩
  | @tail u w _ h ih =>
    obtain ⟨i, rfl⟩ := h
    filter_upwards [ih, nice_zero S hF u, born_ev S u i, sgn_ev S (child u i)] with j k1 N B k4 v hv
    obtain ⟨⟨c, c1, c2⟩, k5⟩ := k1 v hv
    obtain ⟨z, z1, z2⟩ := rim_on N c1
    obtain ⟨k6, k7⟩ := to_child N z1 (z2 ▸ c2) B (.inl rfl) k4
    refine ⟨k6, fun H => ?_⟩
    obtain ⟨H', hs⟩ := k7 H
    obtain ⟨H'', e⟩ := k5 H'
    rw [← P2066.kid_child] at hs ⊢
    exact ⟨H'', (P2250.roof_kid hs).trans e⟩

theorem below (S : P1860.Fit y ω) (hF : ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit ω) A)) (h : P594.Above a l) :
    ∀ᶠ j in atTop, ∀ v, On (y.primary.finite j ω) a v → Has (y.primary.finite j ω) l v → roof (surfaceInput y ω) l = roof (surfaceInput y ω) a := by
  obtain ⟨i, hi⟩ := above_way h
  filter_upwards [down S hF hi, nice_zero S hF a, born_ev S a i, sgn_ev S (child a i)] with j k1 N B k4 v ⟨n, z, z1, z2⟩ H
  have hS : OldBoundary [v] z.disk := by
    obtain ⟨m, c, h1, h2, h0, -⟩ := id N
    rw [← P873.state_same (names h1 h2)] at z1
    exact oldBoundary_of_subset (valid_state h1 h0 z1).1 fun w hw => List.mem_singleton.1 hw ▸ z2
  obtain ⟨k5, k6⟩ := to_child N z1 hS B (.inr z2) k4
  obtain ⟨H', e⟩ := (k1 v k5).2 H
  have hs := (k6 H').2
  rw [← P2066.kid_child] at hs e
  exact e.trans (P2250.roof_kid hs)

/-- **A common label shows the same side.** -/
theorem same_roof (S : P1860.Fit y ω) (hF : ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit ω) A)) (a l : S12.Address) :
    ∀ᶠ j in atTop, ∀ v, On (y.primary.finite j ω) a v → On (y.primary.finite j ω) l v → roof (surfaceInput y ω) a = roof (surfaceInput y ω) l := by
  by_cases e : a = l
  · exact .of_forall fun _ _ _ _ => by rw [e]
  by_cases h : P594.Above a l
  · filter_upwards [below S hF h, nice_zero S hF l] with j k1 N v h1 h2
    exact (k1 v h1 (h2.has N)).symm
  by_cases h' : P594.Above l a
  · filter_upwards [below S hF h', nice_zero S hF a] with j k1 N v h1 h2
    exact k1 v h2 (h1.has N)
  filter_upwards [nice_zero S hF a, nice_zero S hF l] with j N N' v h1 h2
  exact (apart (h1.has N) (h2.has N') e h h').elim

end limit
end CriticalFK.P2203
