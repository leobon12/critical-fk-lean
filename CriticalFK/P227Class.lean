import CriticalFK.P227Code

/-! P227: a family of slots with the same picture in the window O. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

/-- The union of the open crosscuts. -/
def SFan.lay (S : SFan) : Set Sph := {z | ∃ g ∈ S.E, z ∈ g.openTrace}

/-- A path which goes from W to the outside of O (or back) passes a marker in between. -/
def Band (A : List DirectedPortion) (W O : Set Sph) (P : Curve) : Prop :=
  ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, P.run s ∈ W → P.run t ∉ O → ∃ a ∈ A, ∃ r, (r ∈ Ioo s t ∨ r ∈ Ioo t s) ∧ P.run r = markerPoint a

/-- The facts of one slot: O is the window of the comparison, W a smaller one, Q the tests. -/
structure One (S : SFan) (Q : Set Sph) (A : List DirectedPortion) (W O : Set Sph) : Prop where
  ok : S.Ok
  sub : Q ⊆ S.Y
  follow : ∀ y ∈ S.Y, ∀ r ∈ Ico (0 : ℝ) 1, ∃ q ∈ Q, (S.P y).run r ∈ (S.P q).trace
  clean : ∀ a ∈ A, a.Simple ∧ ∀ y ∈ S.Y, markerPoint a ∈ (S.P y).trace → markerPoint a ∈ S.R ∧
    ∃ b, (b = a ∨ b = a.rev) ∧ ∀ y' ∈ S.Y, markerPoint a ∈ (S.P y').trace → UsesAnchor (S.P y') b
  band : ∀ y ∈ S.Y, Band A W O (S.P y)

/-- Two slots with the same picture in O. -/
structure Two (S S' : SFan) (A : List DirectedPortion) (O : Set Sph) : Prop where
  isOpen : IsOpen O
  region : S.R ∩ O = S'.R ∩ O
  layer : S.lay ∩ O = S'.lay ∩ O
  source : S.x = S'.x ∨ (S.x ∉ O ∧ S'.x ∉ O)

/-- The marker is run through forwards. -/
def Fwd (S : SFan) (a : Curve) : Prop := ∀ y ∈ S.Y, markerPoint a ∈ (S.P y).trace → UsesAnchor (S.P y) a

theorem frontier_inter_open {R S O : Set Sph} (hO : IsOpen O) (h : R ∩ O = S ∩ O) : frontier R ∩ O = frontier S ∩ O := by
  have key : ∀ {R S : Set Sph}, R ∩ O = S ∩ O → frontier R ∩ O ⊆ frontier S ∩ O := by
    rintro R S h z ⟨hz, hzO⟩
    refine ⟨?_, hzO⟩
    have hn : ∀ᶠ y in 𝓝 z, y ∈ O := hO.mem_nhds hzO
    have he : ∀ᶠ y in 𝓝 z, (y ∈ R ↔ y ∈ S) := hn.mono fun y hy =>
      ⟨fun hh => (h.subset ⟨hh, hy⟩).1, fun hh => (h.superset ⟨hh, hy⟩).1⟩
    rw [frontier_eq_closure_inter_closure] at hz ⊢
    refine ⟨mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 hz.1).mp (he.mono fun y hy => hy.1)),
      mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 hz.2).mp (he.mono fun y hy hh hy' => hh (hy.2 hy')))⟩
  exact Subset.antisymm (key h) (key h.symm)

variable {S S' : SFan} {Q Q' : Set Sph} {A : List DirectedPortion} {W O : Set Sph}

theorem linked_paths (H : One S Q A W O) (H' : One S' Q' A W O) (hd : ∀ a ∈ A, Fwd S a ↔ Fwd S' a) {y z : Sph} (hy : y ∈ S.Y) (hz : z ∈ S'.Y) :
    Linked A (S.P y) (S'.P z) := by
  intro a ha k1 k2
  obtain ⟨has, h1⟩ := H.clean a ha
  obtain ⟨-, h2⟩ := H'.clean a ha
  obtain ⟨-, b, hb, hb'⟩ := h1 y hy k1
  obtain ⟨-, b', hbb, hbb'⟩ := h2 z hz k2
  have key : ∃ c, markerPoint a ∈ c.openTrace ∧ UsesAnchor (S.P y) c ∧ UsesAnchor (S'.P z) c := by
    by_cases hf : Fwd S a
    · exact ⟨a, marker_open a, hf y hy k1, (hd a ha).1 hf z hz k2⟩
    · have hf' : ¬ Fwd S' a := fun hh => hf ((hd a ha).2 hh)
      have e1 : b = a.rev := hb.resolve_left fun e => hf (e ▸ hb')
      have e2 : b' = a.rev := hbb.resolve_left fun e => hf' (e ▸ hbb')
      exact ⟨a.rev, by rw [open_rev has]; exact marker_open a, e1 ▸ hb' y hy k1, e2 ▸ hbb' z hz k2⟩
  obtain ⟨c, c1, c2, c3⟩ := key
  obtain ⟨g1, g2⟩ := point_germs (H.ok.simple y hy) (H'.ok.simple z hz) c1 c2 c3
  exact ⟨fun _ _ => g1, fun _ _ => g2⟩

theorem time_eq {P : Curve} (hP : P.Simple) {u : Tok} {t : ℝ} (ht : t ∈ unitInterval) (h : P.run t = u.at P) : u.time P = t := by
  unfold Tok.time; rw [← h]; exact P222.firstTime_run hP ht

/-- A portion between consecutive tokens which meets W stays in O. -/
theorem next_stays {P : Curve} (hP : P.Simple) (hB : Band A W O P) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {u v : Tok} (n : Next A (P.part 0 ρ) u v)
    (h : (piece (P.part 0 ρ) u v ∩ W).Nonempty) : piece (P.part 0 ρ) u v ⊆ O := by
  have hC := simple_part' hP le_rfl h0 h1
  obtain ⟨_, ⟨s, hs, rfl⟩, hsW⟩ := h
  rintro _ ⟨t, ht, rfl⟩
  by_contra hO
  have u1 := (Tok.time_spec hC n.left).1
  have v1 := (Tok.time_spec hC n.right).1
  have ρI : ρ ∈ unitInterval := ⟨h0.le, h1⟩
  have sI : s ∈ unitInterval := ⟨u1.1.trans hs.1, hs.2.trans v1.2⟩
  have tI : t ∈ unitInterval := ⟨u1.1.trans ht.1, ht.2.trans v1.2⟩
  rw [N1_1.part_run P ρI sI] at hsW
  rw [N1_1.part_run P ρI tI] at hO
  have mI : ∀ {x : ℝ}, x ∈ unitInterval → ρ * x ∈ unitInterval := fun hx => ⟨mul_nonneg h0.le hx.1, by nlinarith [hx.1, hx.2]⟩
  obtain ⟨a, ha, r, hr, hra⟩ := hB _ (mI sI) _ (mI tI) hsW hO
  have hr' : r / ρ ∈ Ioo (u.time (P.part 0 ρ)) (v.time (P.part 0 ρ)) := by
    have e : ρ * (r / ρ) = r := mul_div_cancel₀ _ h0.ne'
    rcases hr with hr | hr
    · constructor
      · exact hs.1.trans_lt (lt_of_mul_lt_mul_left (by rw [e]; exact hr.1) h0.le)
      · exact (lt_of_mul_lt_mul_left (by rw [e]; exact hr.2) h0.le).trans_le ht.2
    · constructor
      · exact ht.1.trans_lt (lt_of_mul_lt_mul_left (by rw [e]; exact hr.1) h0.le)
      · exact (lt_of_mul_lt_mul_left (by rw [e]; exact hr.2) h0.le).trans_le hs.2
  have rI : r / ρ ∈ unitInterval := ⟨u1.1.trans hr'.1.le, hr'.2.le.trans v1.2⟩
  have hrun : (P.part 0 ρ).run (r / ρ) = markerPoint a := by rw [N1_1.part_run P ρI rI, mul_div_cancel₀ _ h0.ne']; exact hra
  have hm : Tok.mk a ∈ toks A (P.part 0 ρ) := mk_mem ha ⟨_, rI, hrun⟩
  have ht' : (Tok.mk a).time (P.part 0 ρ) = r / ρ := by
    exact time_eq hC rI hrun
  rcases n.none _ hm with h | h
  · rw [ht'] at h; exact absurd hr'.1 (not_lt.2 h)
  · rw [ht'] at h; exact absurd hr'.2 (not_lt.2 h)

theorem next_stays' {P : Curve} (hP : P.Simple) (hB : Band A W O P) {u v : Tok} (n : Next A P u v) (h : (piece P u v ∩ W).Nonempty) : piece P u v ⊆ O := by
  have := next_stays hP hB zero_lt_one le_rfl (u := u) (v := v)
  rw [N1_1.part_zero_one] at this
  exact this n h

/-! ### The legs to the markers -/

def Marked (S : SFan) (a : Curve) : Prop := ∃ y ∈ S.Y, markerPoint a ∈ (S.P y).trace

def mt (P : Curve) (a : Curve) : ℝ := P.firstTime {markerPoint a}

theorem mt_spec (H : One S Q A W O) {a : Curve} (ha : a ∈ A) {y : Sph} (hy : y ∈ S.Y) (hm : markerPoint a ∈ (S.P y).trace) :
    0 < mt (S.P y) a ∧ mt (S.P y) a < 1 ∧ (S.P y).run (mt (S.P y) a) = markerPoint a := by
  obtain ⟨t, ht, hte⟩ := hm
  have hP := H.ok.simple y hy
  have e : mt (S.P y) a = t := by unfold mt; rw [← hte]; exact P222.firstTime_run hP ht
  have hR := (((H.clean a ha).2 y hy) ⟨t, ht, hte⟩).1
  have off : ∀ {z : Sph}, z ∈ frontier S.R → z ∉ S.R := fun hz hh => (H.ok.isOpen.frontier_eq ▸ hz).2 hh
  rw [e]
  refine ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h1 => ?_, hte⟩
  · rw [← hte, ← h0] at hR
    exact off H.ok.source ((H.ok.start y hy) ▸ hR)
  · rw [← hte, h1] at hR
    exact off (H.ok.target y hy).1 ((H.ok.finish y hy) ▸ hR)

/-- A marker met by a path is met by a test path. -/
theorem marked_test (H : One S Q A W O) {a : Curve} (ha : a ∈ A) (h : Marked S a) : ∃ q ∈ Q, markerPoint a ∈ (S.P q).trace := by
  obtain ⟨y, hy, hm⟩ := h
  obtain ⟨h0, h1, h2⟩ := mt_spec H ha hy hm
  have := H.follow y hy _ ⟨h0.le, h1⟩
  rwa [h2] at this

def rep (S : SFan) (Q : Set Sph) (a : Curve) : Sph := if h : ∃ q ∈ Q, markerPoint a ∈ (S.P q).trace then h.choose else S.x

theorem rep_spec (H : One S Q A W O) {a : Curve} (ha : a ∈ A) (h : Marked S a) : rep S Q a ∈ Q ∧ markerPoint a ∈ (S.P (rep S Q a)).trace := by
  have h1 := marked_test H ha h
  unfold rep
  rw [dite_eq_left h1]
  exact h1.choose_spec

def leg (S : SFan) (y : Sph) (a : Curve) : Curve := (S.P y).part 0 (mt (S.P y) a)

theorem leg_indep (H : One S Q A W O) {a : Curve} (ha : a ∈ A) {y z : Sph} (hy : y ∈ S.Y) (hz : z ∈ S.Y) (h1 : markerPoint a ∈ (S.P y).trace)
    (h2 : markerPoint a ∈ (S.P z).trace) : leg S y a = leg S z a := by
  obtain ⟨a0, a1, a2⟩ := mt_spec H ha hy h1
  obtain ⟨b0, b1, b2⟩ := mt_spec H ha hz h2
  exact H.ok.meet y hy z hz _ ⟨a0.le, a1.le⟩ _ ⟨b0.le, b1.le⟩ (a2.trans b2.symm)

end CriticalFK.P227
#print axioms CriticalFK.P227.linked_paths
#print axioms CriticalFK.P227.next_stays
