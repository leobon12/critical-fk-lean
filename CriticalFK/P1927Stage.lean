import CriticalFK.P1927Named
import CriticalFK.P1492Two

/-! P1927: the drawn traces of a stage as walks, and the flags of one step: the child and the links. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The kind of step `u`; a default after the end. -/
def stp (T : SegmentTrace) (u : ℕ) : F14.Step := (T.steps[u]?.map Prod.fst).getD (.face .left [])

theorem stp_some {T : SegmentTrace} {u : ℕ} (hu : u < T.steps.length) : ∃ x, T.steps[u]? = some x ∧ stp T u = x.1 :=
  ⟨_, List.getElem?_eq_getElem hu, by simp [stp, List.getElem?_eq_getElem hu]⟩

theorem stp_map {T : SegmentTrace} {u : ℕ} {g : F14.Step} (h : T.steps[u]?.map Prod.fst = some g) : stp T u = g ∧ u < T.steps.length := by
  refine ⟨by rw [stp, h]; rfl, ?_⟩
  by_contra hn
  rw [List.getElem?_eq_none (not_lt.1 hn)] at h; cases h

section Walks
variable {G : DrawnTrace M} (h : Drawn G)
include h

theorem walkOf : Walk M G.trace.steps.length G.state G.child (stp G.trace) G.trace.height G.trace.floor := by
  refine ⟨fun u hu => (h.2.1 u hu).1, fun u hu => (h.2.1 u hu).2, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩ <;> obtain ⟨x, h1, h2⟩ := stp_some hu <;> rw [h2]
  · exact (h.2.2.1 u x h1).2
  · exact height_succ _ h1
  · exact floor_succ _ h1

theorem state_last : G.state G.trace.steps.length = G.last := by
  unfold DrawnTrace.state; rw [List.getElem?_eq_none h.1.le]; rfl
theorem child_last : G.child G.trace.steps.length = G.last := by
  unfold DrawnTrace.child; rw [List.getElem?_eq_none h.1.le]; rfl
end Walks

section One
variable {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T)
include hT

theorem child_sub (h : EmbeddedStep T g C E) : range C.dart ⊆ range T.dart ∧ Disjoint (range C.dart) (range E.dart) := by
  rcases g with ⟨_ | _, q⟩ | ⟨sd', runs⟩
  · obtain ⟨rt, h1⟩ := bridge_at hT h.2
    exact ⟨h1.subD, h1.disj⟩
  · obtain ⟨-, D, hr, h⟩ := h
    obtain ⟨rt, h1⟩ := bridge_at hT h
    rw [(reroot_sd hr).1]; exact ⟨h1.subE, h1.disj.symm⟩
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨rt, lk, h1⟩ := face_at hT h
    rw [(reroot_sd hr).1]; exact ⟨h1.subC, h1.disj⟩

theorem child_own (h : EmbeddedStep T g C E) {u : Flag n} (hu : .inl u ∈ range C.dart) : Own T E u :=
  ⟨(child_sub hT h).1 hu, disjoint_left.1 (child_sub hT h).2 hu⟩

/-- The links of a ring with their names. -/
theorem ring_at {side : F14.Side} {runs : List ℕ} (h : EmbeddedStep T (.face side runs) C E) :
    ∃ (D : EmbeddedDisk M) (rt : Bool → TutteSide M) (lk : Fin (runWord side runs).length × Bool → TutteSide M),
      EmbeddedReroot D E (ringRoot side runs.length E.filling.1) ∧ FaceAt T C D runs.length (runWord side runs) rt lk ∧
      ∀ i b u, P1488.RingFlag T C side runs i b u ↔ ∃ hi : i < (runWord side runs).length, lk (⟨i,hi⟩, b) = .inl u := by
  obtain ⟨D, hr, h⟩ := h
  obtain ⟨rt, lk, h1⟩ := face_at hT h
  exact ⟨D, rt, lk, hr, h1, fun i b u => ringFlag_iff hT h h1⟩

theorem ring_own {side : F14.Side} {runs : List ℕ} (h : EmbeddedStep T (.face side runs) C E) {i b} {u : Flag n}
    (hu : P1488.RingFlag T C side runs i b u) : Own T E u ∧ .inl u ∉ range C.dart := by
  obtain ⟨D, rt, lk, hr, h1, h2⟩ := ring_at hT h
  obtain ⟨hi, h3⟩ := (h2 i b u).1 hu
  rw [Own, (reroot_sd hr).1, ← h3]
  exact ⟨⟨h1.lkT _, h1.lkE _⟩, h1.lkC _⟩

theorem ring_inj {side : F14.Side} {runs : List ℕ} (h : EmbeddedStep T (.face side runs) C E) {i b i' b'} {u : Flag n}
    (hu : P1488.RingFlag T C side runs i b u) (hu' : P1488.RingFlag T C side runs i' b' u) : i = i' ∧ b = b' := by
  obtain ⟨D, rt, lk, hr, h1, h2⟩ := ring_at hT h
  obtain ⟨hi, h3⟩ := (h2 i b u).1 hu
  obtain ⟨hi', h3'⟩ := (h2 i' b' u).1 hu'
  have := h1.lkInj (h3.trans h3'.symm)
  simpa using this

theorem ring_fn {side : F14.Side} {runs : List ℕ} (h : EmbeddedStep T (.face side runs) C E) {i b} {u v : Flag n}
    (hu : P1488.RingFlag T C side runs i b u) (hu' : P1488.RingFlag T C side runs i b v) : u = v := by
  obtain ⟨D, rt, lk, hr, h1, h2⟩ := ring_at hT h
  obtain ⟨hi, h3⟩ := (h2 i b u).1 hu
  obtain ⟨hi', h3'⟩ := (h2 i b v).1 hu'
  exact Sum.inl.inj (h3.symm.trans h3')

theorem own_cases (h : EmbeddedStep T g C E) {u : Flag n} (hu : Own T E u) :
    .inl u ∈ range C.dart ∨ ∃ side runs i b, g = .face side runs ∧ P1488.RingFlag T C side runs i b u := by
  obtain ⟨⟨a, ha⟩, h2⟩ := hu
  have no : ∀ {rt : Bool → TutteSide M}, Rt T rt → ¬ ∃ b, T.dart a = rt b := fun hr ⟨b, hb⟩ => by
    obtain ⟨q, hq⟩ := hr.inr b
    rw [ha, hq] at hb; cases hb
  rcases g with ⟨_ | _, q⟩ | ⟨sd', runs⟩
  · obtain ⟨rt, h1⟩ := bridge_at hT h.2
    rcases h1.cover a with h3 | h3 | h3
    exacts [.inl (ha ▸ h3), (h2 (ha ▸ h3)).elim, (no h1.root h3).elim]
  · obtain ⟨-, D, hr, h⟩ := h
    obtain ⟨rt, h1⟩ := bridge_at hT h
    rw [(reroot_sd hr).1] at h2
    rcases h1.cover a with h3 | h3 | h3
    exacts [(h2 (ha ▸ h3)).elim, .inl (ha ▸ h3), (no h1.root h3).elim]
  · obtain ⟨D, rt, lk, hr, h1, h4⟩ := ring_at hT h
    rw [(reroot_sd hr).1] at h2
    rcases h1.cover a with h3 | h3 | h3 | ⟨y, h3⟩
    · exact .inl (ha ▸ h3)
    · exact (h2 (ha ▸ h3)).elim
    · exact (no h1.root h3).elim
    · exact .inr ⟨sd', runs, y.1.val, y.2, rfl, (h4 _ _ _).2 ⟨y.1.2, h3.symm.trans ha⟩⟩

/-- The flags of a step lie in the exposed piece or in the child. -/
theorem own_piece (h : EmbeddedStep T g C E) {u : Flag n} (hu : Own T E u) : range (flagInclusion M.1.val u) ⊆ expo T C E ∪ C.cell := by
  have k := (step_facts hT h).1
  by_cases hc : u ∈ C.flags
  · exact (flag_cell hc).trans subset_union_right
  · refine Subset.trans (fun x hx => .inl (.inl ?_)) subset_union_left
    refine mem_iUnion₂.2 ⟨u, ⟨((good hT).flags_iff u).2 hu.1, fun h1 => h1.elim hc fun h1 => hu.2 (((good k.gE).flags_iff u).1 h1)⟩, hx⟩
end One

/-! ### Outside of a disk -/

/-- Move from `p` towards the centre. -/
def toward (p : Triangle) (s : unitInterval) : Triangle :=
  ⟨((1 - s.1) * p.val.1 + s.1 / 3, (1 - s.1) * p.val.2 + s.1 / 3), by
    obtain ⟨h1, h2, h3⟩ := p.2
    obtain ⟨s0, s1⟩ := s.2
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only
    · have := mul_nonneg (sub_nonneg.2 s1) h1; linarith
    · have := mul_nonneg (sub_nonneg.2 s1) h2; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 h3)]⟩

theorem toward_bary (p : Triangle) (s : unitInterval) (i : Fin 3) : barycentric (toward p s) i = (1 - s.1) * barycentric p i + s.1 / 3 := by
  fin_cases i <;> simp [barycentric, toward] <;> ring

theorem bary_nonneg (p : Triangle) (i : Fin 3) : 0 ≤ barycentric p i := by
  obtain ⟨h1, h2, h3⟩ := p.2
  fin_cases i
  · change 0 ≤ 1 - p.val.1 - p.val.2; linarith
  · exact h1
  · exact h2

theorem trace_zero (s : TutteSide M) {x} (hx : x ∈ tutteSideTrace M s) : ∃ v p i, x = flagInclusion M.1.val v p ∧ barycentric p i = 0 := by
  rcases s with t | q
  · obtain ⟨p, hp, rfl⟩ := hx; exact ⟨t, p, 1, rfl, hp⟩
  · rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> exact ⟨_, p, _, rfl, hp⟩

theorem flag_outside {D : EmbeddedDisk M} (hD : DiskGeometry D) (hp : 0 < D.filling.1) {t : Flag n} (ht : .inl t ∉ range D.dart) :
    range (flagInclusion M.1.val t) ⊆ closure D.cellᶜ := by
  rintro _ ⟨p, rfl⟩
  let F : unitInterval → FlagSphere M.1.val := fun s => flagInclusion M.1.val t (toward p s)
  have hF : Continuous F := (P1287.flagInclusion_continuous _ t).comp (by unfold toward; fun_prop)
  have h0 : F 0 = flagInclusion M.1.val t p := by
    refine congrArg (flagInclusion M.1.val t) (Subtype.ext (Prod.ext ?_ ?_)) <;> simp [toward]
  rw [← h0]
  have h1 : (0 : unitInterval) ∈ closure (Ioi 0) := by
    rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact self_mem_Ici
  refine closure_mono ?_ (image_closure_subset_closure_image hF ⟨0, h1, rfl⟩)
  rintro _ ⟨s, hs, rfl⟩ hx
  have h3 : (0:ℝ) < s.1 := hs
  have pos : ∀ i, barycentric (toward p s) i ≠ 0 := fun i => by
    rw [toward_bary]
    have := mul_nonneg (sub_nonneg.2 s.2.2) (bary_nonneg p i)
    linarith
  obtain ⟨i, hi⟩ := mem_iUnion.1 (rim_of_flag hD ht ⟨⟨_, rfl⟩, hx⟩)
  obtain ⟨a, ha⟩ := bd_exists D.filling.2 hp i
  rw [slotTrace_some ha] at hi
  obtain ⟨v, q, j, e, h4⟩ := trace_zero _ hi
  obtain ⟨rfl, -⟩ := inner_unique pos e
  exact pos j h4

theorem rim_closure {D : EmbeddedDisk M} (hD : DiskGeometry D) {k : ℕ} (hk : k < D.filling.1) : D.slotTrace k ⊆ closure D.cellᶜ := by
  intro x hx
  obtain ⟨t, ht, h⟩ := P1488.rim_outside hD hk hx
  exact flag_outside hD (by omega) (fun h1 => ht (((good hD).flags_iff t).2 h1)) h

end CriticalFK.P1927
