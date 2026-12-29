import CriticalFK.P1785Entries
import CriticalFK.P1785Shape
import CriticalFK.P1697Typical

/-! P1785: at finite size the entry which continues a list starts at its first label strictly inside the rim. The number
of this label stays bounded. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open S03 S08 S48 I01 P656 P1153 P1291
open P964 (Clear Rimmed Pick)

section one
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

/-- The slots of the old rim which are on the boundary are eligible. -/
def Full (c : FanCaller (ST1.representative x.1.1)) : Prop :=
  ∀ t, t ∈ c.originalRim → t ∈ c.disk.boundary → t ∈ c.eligible

/-- The target has a number at most `N` in the list of the caller. -/
def Aim (x : FiniteSample k) (N : ℕ) (c : FanCaller (ST1.representative x.1.1)) : Prop :=
  ∀ t, c.target x = some t → ∃ i ≤ N, c.targetAt x i = some t

theorem rerootAt_dart {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (i : ℕ) :
    ∀ a, ∃ a', (D.rerootAt i).dart a = D.dart a' := by
  have key : ∀ E, E = D.rerootAt i → ∀ a, ∃ a', E.dart a = D.dart a' := by
    intro E hE
    unfold EmbeddedDisk.rerootAt at hE
    split_ifs at hE <;> subst hE
    · exact fun a => ⟨_, rfl⟩
    · exact fun a => ⟨a, rfl⟩
  exact key _ rfl

theorem rerootAt_per {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (i : ℕ) :
    (D.rerootAt i).filling.1 = D.filling.1 := by
  unfold EmbeddedDisk.rerootAt
  split_ifs <;> rfl

theorem full_stopped (hc : Clear x c) {l : ℕ} {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) : Full (x := x) (stopped c z) := by
  intro t ht hb
  refine List.mem_filter.2 ⟨(hc.el t).2 ⟨ht, ?_⟩, decide_eq_true hb⟩
  have hsub : range z.disk.dart ⊆ range c.disk.dart := by
    unfold P872.before at hz
    split_ifs at hz with h0
    · obtain rfl := Option.some.inj hz
      exact subset_rfl
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz
      refine (P1374.after_keep (Q := fun D => range D.dart ⊆ range c.disk.dart) ?_ subset_rfl (List.mem_of_getElem? he)).2
      intro z a hz ha
      obtain ⟨⟨f, -, he⟩, ⟨g, -, hg⟩⟩ := P659.event_sub ha
      refine ⟨?_, ?_⟩
      · rintro _ ⟨b, rfl⟩; rw [he b]; exact hz ⟨_, rfl⟩
      · rintro _ ⟨b, rfl⟩; rw [hg b]; exact hz ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := boundary_dart hb
  obtain ⟨a', ha'⟩ := rerootAt_dart z.disk _ a
  obtain ⟨d, hd⟩ := hsub ⟨a', rfl⟩
  have h2 : sideNumber (c.disk.dart d) = t := by rw [hd, ← ha']; exact ha
  rw [← h2]
  exact P964.slot_boundary (hc.rim d (h2 ▸ ht))

theorem aim_of_pick {N : ℕ} (h : Pick x c N) : Aim x N c := by
  intro t ht
  unfold FanCaller.target at ht
  split_ifs at ht with h1
  exact ⟨_, Nat.find_min' h1 h, ht⟩

theorem aim_stopped (hc : CallerValid c) {l : ℕ} {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {N : ℕ} (h : Aim x N c) : Aim x N (stopped c z) :=
  fun t ht => h t (stopped_target hc hz ht).1

/-- A label which is absent, at the source, or outside. -/
def Flat (l : Unit ⊕ ℝ) : Prop := l = .inl () ∨ l = .inr 0 ∨ l = .inr 1

/-- Labels of a caller. -/
def lab (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (i : ℕ) : Unit ⊕ ℝ :=
  match c.targetAt x i with
  | none => .inl ()
  | some s => .inr ((c.disk.boundary.idxOf s : ℝ) / c.disk.filling.1)

theorem flat_of (hf : Full (x := x) c) (hv : CallerValid c) (hs : c.sourceIndex = 0) (hp : 0 < c.disk.filling.1) {i : ℕ}
    (h : ¬ ∃ t, c.targetAt x i = some t ∧ t ∈ c.eligible ∧ t ≠ c.active) : Flat (lab x c i) := by
  unfold lab
  cases hi : c.targetAt x i with
  | none => exact .inl rfl
  | some s =>
    have hp' : (c.disk.filling.1 : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    by_cases hb : s ∈ c.disk.boundary
    · have ha : s = c.active := by
        by_contra hn
        exact h ⟨s, hi, hf s (P964.rim_of_target hi) hb, hn⟩
      right; left
      show (Sum.inr _ : Unit ⊕ ℝ) = _
      rw [ha, P964.active_index hv hp, hs]; simp
    · right; right
      show (Sum.inr _ : Unit ⊕ ℝ) = _
      rw [List.idxOf_eq_length_iff.2 hb, boundary_length, div_self hp']

/-- **The start at finite size.** -/
theorem start_none (hv : CallerValid c) (hp : 0 < c.disk.filling.1) (hs : c.sourceIndex = 0) (hd : c.target x = none) :
    (callerTrace x c) = [] ∧ ∀ n, P661.callerSides x c n = ⟨c.disk.filling.1 - 1, 0⟩ := by
  have ht : callerTrace x c = [] := by simp [callerTrace, hd]
  refine ⟨ht, fun n => ?_⟩
  rw [sides_min, ht, List.length_nil, Nat.min_zero, sides_zero]
  have hb := boundary_length c.disk
  have h0 : c.disk.boundary.idxOf c.active = 0 := (P964.active_index hv hp).trans hs
  unfold callerSplit
  rw [hd, Option.getD_none, h0, hs]
  unfold frameAt SlotFrame.lengths
  simp [hb]

theorem start_some {t N : ℕ} (hf : Full (x := x) c) (H : Ready x c t) (hN : Aim x N c) :
    ∃ i ≤ N, (∀ l < i, Flat (lab x c l)) ∧ lab x c i = .inr ((c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1) ∧
      P661.callerSides x c 0 = ⟨c.disk.boundary.idxOf t - 1, c.disk.filling.1 - c.disk.boundary.idxOf t - 1⟩ := by
  obtain ⟨i₀, hi₀, h0⟩ := hN t H.target
  have hp : 0 < c.disk.filling.1 := by have := H.index_lt; omega
  have ht := H.target
  unfold FanCaller.target at ht
  split_ifs at ht with h1
  refine ⟨_, (Nat.find_min' h1 ⟨t, h0, target_spec H.target⟩).trans hi₀, fun l hl =>
    flat_of hf H.valid H.source hp (Nat.find_min h1 hl), ?_, (sides_zero c).trans H.split⟩
  unfold lab
  rw [ht]
end one

end CriticalFK.P1785
