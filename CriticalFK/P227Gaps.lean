import CriticalFK.P227Ends

/-! P227: the target intervals of the markers near the window. In one first class, there are finitely many ends of these
intervals near the window, and finitely many parts of the intervals in the window. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {S S' : SFan} {Q Q' : Set Sph} {A : List DirectedPortion} {W O : Set Sph} {V : Window}

/-- The crosscut through the marker. -/
def exc (S : SFan) (a : Curve) : Curve := if h : ∃ g ∈ S.E, markerPoint a ∈ g.openTrace then h.choose else Curve.const S.x

theorem exc_spec (H : One S Q A W O) {a : Curve} (ha : a ∈ A) (h : Marked S a) : exc S a ∈ S.E ∧ markerPoint a ∈ (exc S a).openTrace := by
  obtain ⟨y, hy, hm⟩ := h
  obtain ⟨g, hg, hmg, -⟩ := exc_at H ha hy hm
  have h1 : ∃ g ∈ S.E, markerPoint a ∈ g.openTrace := ⟨g, hg, hmg⟩
  unfold exc
  rw [dite_eq_left h1]
  exact h1.choose_spec

/-- Every path through the marker runs through the whole crosscut, always in the same direction. -/
theorem exc_run (H : One S Q A W O) {a : Curve} (ha : a ∈ A) {y : Sph} (hy : y ∈ S.Y) (hm : markerPoint a ∈ (S.P y).trace) :
    ∃ s t, 0 ≤ s ∧ t ≤ 1 ∧ mt (S.P y) a ∈ Ioo s t ∧ (S.P y).part s t = exc S a := by
  obtain ⟨hg, hmg⟩ := exc_spec H ha ⟨y, hy, hm⟩
  obtain ⟨s, t, h0, h1, h2, e⟩ := H.ok.runs y hy _ hg ⟨_, hm, hmg⟩
  have hP := H.ok.simple y hy
  have h3 := hmg
  rw [← e, P222.openTrace_part hP h0 h1 h2] at h3
  obtain ⟨r, hr, hre⟩ := h3
  have : mt (S.P y) a = r := by unfold mt; rw [← hre]; exact P222.firstTime_run hP ⟨h0.trans hr.1.le, hr.2.le.trans h2⟩
  exact ⟨s, t, h0, h2, this ▸ hr, e⟩

def GapSpec (S : SFan) (Q : Set Sph) (a : Curve) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 1 ∧ (∀ y ∈ S.Y, markerPoint a ∈ (S.P y).trace ↔ p.1 < S.T y ∧ S.T y < p.2) ∧
  (∀ w ∈ frontier S.R, w ∈ (leg S (rep S Q a) a).trace → ¬ (p.1 < S.T w ∧ S.T w < p.2)) ∧
  S.pos p.1 ∈ (leg S (rep S Q a) a).trace ∧ S.pos p.2 ∈ (leg S (rep S Q a) a).trace ∧
  ((S.pos p.1 = (exc S a).start ∨ S.pos p.1 = (exc S a).finish) ∨ (S.pos p.2 = (exc S a).start ∨ S.pos p.2 = (exc S a).finish))

theorem exists_gap (H : One S Q A W O) {a : Curve} (ha : a ∈ A) (h : Marked S a) : ∃ p, GapSpec S Q a p := by
  obtain ⟨r1, r2⟩ := rep_spec H ha h
  have hy := H.sub r1
  obtain ⟨m0, m1, m2⟩ := mt_spec H ha hy r2
  have hR := (((H.clean a ha).2 _ hy) r2).1
  obtain ⟨l, r, h0, h1, h2, h3, h4, h5, h6, ρ, hρ, hc, hin⟩ := H.ok.gap _ hy _ ⟨m0.le, m1.le⟩ (m2 ▸ hR)
  have htr : (leg S (rep S Q a) a).trace = (S.P (rep S Q a)).run '' Icc 0 (mt (S.P (rep S Q a)) a) := cut_trace _ m0.le m1.le
  obtain ⟨s, t, s0, t1, hst, e⟩ := exc_run H ha hy r2
  have hP := H.ok.simple _ hy
  have key : (S.P (rep S Q a)).run ρ = (exc S a).start := by
    obtain ⟨hg, -⟩ := exc_spec H ha h
    have k1 : (S.P (rep S Q a)).run s = (exc S a).start := by rw [← e, N31_6.start_part]
    have k2 : (S.P (rep S Q a)).run s ∉ S.R := fun hh => (H.ok.isOpen.frontier_eq ▸ (H.ok.cross _ hg).2.1).2 (k1 ▸ hh)
    have k3 : s ≤ ρ := not_lt.1 fun hlt => k2 (hin s ⟨hlt, hst.1.le⟩)
    have k4 : (S.P (rep S Q a)).run ρ ∉ S.R := by
      have : ∀ x ∈ Ico (0 : ℝ) 1, S.pos x ∉ S.R := fun x hx hh => (H.ok.isOpen.frontier_eq ▸ (H.ok.place x hx).1).2 hh
      rcases hc with hc | hc <;> rw [hc]
      · exact this l ⟨h0, h1.trans h2⟩
      · exact this r ⟨h0.trans h1.le, h2⟩
    rcases k3.eq_or_lt with k5 | k5
    · rw [← k5]; exact k1
    · refine absurd ((H.ok.cross _ hg).2.2.2 ?_) k4
      rw [← e, P222.openTrace_part hP s0 (hst.1.trans hst.2) t1]
      exact ⟨ρ, ⟨k5, hρ.2.trans hst.2⟩, rfl⟩
  refine ⟨(l, r), h0, h1, h2, fun y' hy' => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← m2]; exact h3 y' hy'
  · rintro w hw hwl
    rw [htr] at hwl
    obtain ⟨x, hx, rfl⟩ := hwl
    exact h4 x hx hw
  · rw [htr]; obtain ⟨x, hx, e1⟩ := h5; exact ⟨x, hx, e1⟩
  · rw [htr]; obtain ⟨x, hx, e1⟩ := h6; exact ⟨x, hx, e1⟩
  · exact hc.imp (fun hh => Or.inl (hh.symm.trans key)) (fun hh => Or.inl (hh.symm.trans key))

def gapOf (S : SFan) (Q : Set Sph) (a : Curve) : ℝ × ℝ := if h : ∃ p, GapSpec S Q a p then h.choose else (0, 0)

theorem gapOf_spec (H : One S Q A W O) {a : Curve} (ha : a ∈ A) (h : Marked S a) : GapSpec S Q a (gapOf S Q a) := by
  have h1 := exists_gap H ha h
  unfold gapOf
  rw [dite_eq_left h1]
  exact h1.choose_spec

def arcOf (S : SFan) (p : ℝ × ℝ) : Set Sph := {z | z ∈ frontier S.R ∧ p.1 < S.T z ∧ S.T z < p.2}

/-- The targets on the near side of the first contact after the marker. -/
def sideOf (S : SFan) (a : Curve) : Set Sph := arcOf S (0, S.T (exc S a).finish)

theorem finish_turn (H : One S Q A W O) {a : Curve} (ha : a ∈ A) (h : Marked S a) :
    0 < S.T (exc S a).finish ∧ S.T (exc S a).finish < 1 ∧ S.pos (S.T (exc S a).finish) = (exc S a).finish := by
  obtain ⟨y, hy, hm⟩ := h
  obtain ⟨hg, -⟩ := exc_spec H ha ⟨y, hy, hm⟩
  have hf := (H.ok.cross _ hg).2.2.1
  obtain ⟨h1, h2⟩ := H.ok.turn _ hf
  refine ⟨lt_of_le_of_ne h1.1 fun h0 => ?_, h1.2, h2⟩
  obtain ⟨s, t, s0, t1, hst, e⟩ := exc_run H ha hy hm
  have h3 : (exc S a).finish = S.x := by
    have h4 := (H.ok.turn _ H.ok.source).2
    rw [H.ok.zero, h0, h2] at h4
    exact h4
  rw [← e, N31_6.finish_part, ← H.ok.start y hy] at h3
  have := H.ok.simple y hy ⟨s0.trans (hst.1.trans hst.2).le, t1⟩ ⟨le_rfl, zero_le_one⟩ h3
  linarith [hst.1, hst.2]

/-! ### Finiteness -/

section family
variable {ι : Type*} {F : ι → SFan} {q : ι → Set Sph}

/-- All slots of the family are in one first class. -/
structure Fam (F : ι → SFan) (q : ι → Set Sph) (A : List DirectedPortion) (W : Set Sph) (V : Window) : Prop where
  one : ∀ i, One (F i) (q i) A W (onSphere V)
  two : ∀ i j, Two (F i) (F j) A (onSphere V)
  sub : W ⊆ onSphere V
  match_ : ∀ i j, AllMatch (F i) (F j) (q i) (q j) V
  code : ∀ i j, kap1 (F i) (q i) A (onSphere V) = kap1 (F j) (q j) A (onSphere V)

theorem Fam.front (H : Fam F q A W V) (i j : ι) : frontier (F i).R ∩ W = frontier (F j).R ∩ W := by
  have := frontier_inter_open (H.two i j).isOpen (H.two i j).region
  rw [← inter_eq_self_of_subset_right H.sub, ← inter_assoc, ← inter_assoc, this]

/-- The finite set of ends of the crosscuts of one slot. -/
def excEnds (S : SFan) (A : List DirectedPortion) : Set Sph := ⋃ a ∈ {a | a ∈ A}, {(exc S a).start, (exc S a).finish}

theorem excEnds_finite (S : SFan) (A : List DirectedPortion) : (excEnds S A).Finite :=
  A.finite_toSet.biUnion fun _ _ => (Set.finite_singleton _).insert _

theorem Fam.ends (H : Fam F q A W V) (i j : ι) {a : Curve} (ha : a ∈ A) (h : Marked (F i) a) {z : Sph}
    (hz : z = (exc (F i) a).start ∨ z = (exc (F i) a).finish) (hzW : z ∈ W) : z ∈ excEnds (F j) A := by
  obtain ⟨r1, r2⟩ := rep_spec (H.one i) ha h
  obtain ⟨hg, hmg⟩ := exc_spec (H.one i) ha h
  obtain ⟨b, hb, hbm, hb'⟩ := exc_ends (H.one i) (H.one j) (H.two i j) H.sub (fun a ha hh => (kap1_spec (H.code i j) ha).2.1.1 hh) ha
    ((H.one i).sub r1) r2 hg hmg hz hzW
  obtain ⟨hg', hmg'⟩ := exc_spec (H.one j) hb hbm
  exact mem_iUnion₂.2 ⟨b, hb, by simpa using hb' _ hg' hmg'⟩

/-- **Finitely many ends of intervals near the window.** -/
theorem Fam.gap_finite (H : Fam F q A W V) (hW : IsOpen W) {K : Set Sph} (hK : IsCompact K) (hKW : K ⊆ W) {a : Curve} (ha : a ∈ A)
    (hm : ∀ i, Marked (F i) a) :
    ∃ E : Set Sph, E.Finite ∧ ∀ i, ((F i).pos (gapOf (F i) (q i) a).1 ∈ K → (F i).pos (gapOf (F i) (q i) a).1 ∈ E) ∧
      ((F i).pos (gapOf (F i) (q i) a).2 ∈ K → (F i).pos (gapOf (F i) (q i) a).2 ∈ E) := by
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨j⟩⟩
  · exact ⟨∅, finite_empty, fun i => (h0.false i).elim⟩
  have G := fun i => gapOf_spec (H.one i) ha (hm i)
  let p : ι → ℝ × ℝ := fun i => gapOf (F i) (q i) a
  let L : ι → Prop := fun i => (F i).pos (p i).1 = (exc (F i) a).start ∨ (F i).pos (p i).1 = (exc (F i) a).finish
  let near : ι → Sph := fun i => if L i then (F i).pos (p i).1 else (F i).pos (p i).2
  let far : ι → Sph := fun i => if L i then (F i).pos (p i).2 else (F i).pos (p i).1
  let C : Set Sph := {w | w ∈ frontier (F j).R ∧ w ∈ (leg (F j) (rep (F j) (q j) a) a).trace}
  have place : ∀ i, (F i).pos (p i).1 ∈ frontier (F i).R ∧ (F i).pos (p i).2 ∈ frontier (F i).R := fun i =>
    ⟨((H.one i).ok.place _ ⟨(G i).1, (G i).2.1.trans (G i).2.2.1⟩).1, ((H.one i).ok.place _ ⟨(G i).1.trans (G i).2.1.le, (G i).2.2.1⟩).1⟩
  have hJ : ∀ i, RimArc (frontier (F i).R) (arcOf (F i) (p i)) (near i) (far i) := fun i => by
    have h1 := (H.one i).ok.arcs (p i).1 (p i).2 (G i).1 (G i).2.1 (G i).2.2.1
    by_cases hL : L i
    · simp only [near, far, ite_eq_left hL]; exact h1
    · simp only [near, far, ite_eq_right hL]; exact h1.symm
  have hnear : ∀ i, near i ∈ W → near i ∈ excEnds (F j) A := fun i hi => by
    refine H.ends i j ha (hm i) ?_ hi
    by_cases hL : L i
    · simp only [near, ite_eq_left hL]; exact hL
    · simp only [near, ite_eq_right hL]; exact (G i).2.2.2.2.2.2.2.resolve_left hL
  have hfar : ∀ i, far i ∈ W → far i ∈ C := fun i hi => by
    have h1 : far i ∈ frontier (F i).R ∧ far i ∈ (leg (F i) (rep (F i) (q i) a) a).trace := by
      by_cases hL : L i
      · simp only [far, ite_eq_left hL]; exact ⟨(place i).2, (G i).2.2.2.2.2.2.1⟩
      · simp only [far, ite_eq_right hL]; exact ⟨(place i).1, (G i).2.2.2.2.2.1⟩
    exact ⟨((H.front i j).subset ⟨h1.1, hi⟩).1, leg_near (H.one i) (H.one j) (H.two i j) (H.match_ i j) (H.code i j) ha (hm i) h1.2 hi⟩
  have hC : ∀ i, Disjoint (arcOf (F i) (p i)) (C ∩ W) := fun i => by
    rw [Set.disjoint_left]
    rintro w ⟨h1, h2⟩ ⟨⟨h3, h4⟩, h5⟩
    exact (G i).2.2.2.2.1 w h1 (leg_near (H.one j) (H.one i) (H.two j i) (H.match_ j i) (H.code j i) ha (hm j) h4 h5) h2
  have fin := ends_finite (R := fun i => frontier (F i).R) isClosed_frontier (H.one j).ok.charted hW hK hKW (fun i => H.front i j) (excEnds_finite (F j) A) hJ hnear hfar hC
  refine ⟨excEnds (F j) A ∪ (range far ∩ K), (excEnds_finite _ _).union fin, fun i => ?_⟩
  by_cases hL : L i
  · have e1 : near i = (F i).pos (p i).1 := ite_eq_left hL
    have e2 : far i = (F i).pos (p i).2 := ite_eq_left hL
    exact ⟨fun hh => Or.inl (e1 ▸ hnear i (e1.symm ▸ hKW hh)), fun hh => Or.inr ⟨⟨i, e2⟩, hh⟩⟩
  · have e1 : near i = (F i).pos (p i).2 := ite_eq_right hL
    have e2 : far i = (F i).pos (p i).1 := ite_eq_right hL
    exact ⟨fun hh => Or.inr ⟨⟨i, e2⟩, hh⟩, fun hh => Or.inl (e1 ▸ hnear i (e1.symm ▸ hKW hh))⟩

/-- **Finitely many parts of intervals in the window.** -/
theorem Fam.arcs_finite (H : Fam F q A W V) (hW : IsOpen W) {K₁ K W' : Set Sph} (hK₁ : IsCompact K₁) (hKW : K₁ ⊆ W) (hW' : IsOpen W') (hW'K : W' ⊆ K₁)
    (hK : IsCompact K) (hKW' : K ⊆ W') {a : Curve} (ha : a ∈ A) (hm : ∀ i, Marked (F i) a) :
    (range fun i => arcOf (F i) (gapOf (F i) (q i) a) ∩ K).Finite ∧ (range fun i => sideOf (F i) a ∩ K).Finite := by
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨j⟩⟩
  · constructor <;> exact Set.toFinite _
  have G := fun i => gapOf_spec (H.one i) ha (hm i)
  obtain ⟨E, hE, hE'⟩ := H.gap_finite hW hK₁ hKW ha hm
  have front : ∀ i, frontier (F i).R ∩ W' = frontier (F j).R ∩ W' := fun i => by
    have := H.front i j
    have h1 : W' ⊆ W := hW'K.trans hKW
    rw [← inter_eq_self_of_subset_right h1, ← inter_assoc, ← inter_assoc, this]
  constructor
  · exact P227.arcs_finite (R := fun i => frontier (F i).R) isClosed_frontier (H.one j).ok.charted hW' hK hKW' front hE
      (fun i => (H.one i).ok.arcs _ _ (G i).1 (G i).2.1 (G i).2.2.1) (fun i hi => (hE' i).1 (hW'K hi)) (fun i hi => (hE' i).2 (hW'K hi))
  · refine P227.arcs_finite (R := fun i => frontier (F i).R) isClosed_frontier (H.one j).ok.charted hW' hK hKW' front
      ((excEnds_finite (F j) A).insert (F j).x) (fun i => (H.one i).ok.arcs 0 _ le_rfl (finish_turn (H.one i) ha (hm i)).1 (finish_turn (H.one i) ha (hm i)).2.1)
      (fun i hi => ?_) (fun i hi => ?_)
    · have h1 : (F i).pos 0 = (F i).x := by
        have := ((H.one i).ok.turn _ (H.one i).ok.source).2
        rwa [(H.one i).ok.zero] at this
      rw [h1] at hi ⊢
      exact Or.inl ((H.two i j).source.resolve_right fun hh => hh.1 (H.sub (hKW (hW'K hi))))
    · rw [(finish_turn (H.one i) ha (hm i)).2.2] at hi ⊢
      exact Or.inr (H.ends i j ha (hm i) (Or.inr rfl) (hKW (hW'K hi)))

end family

end CriticalFK.P227
#print axioms CriticalFK.P227.Fam.gap_finite
#print axioms CriticalFK.P227.Fam.arcs_finite
