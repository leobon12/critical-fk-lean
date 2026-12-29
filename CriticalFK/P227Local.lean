import CriticalFK.P227Gaps

/-! P227: the paths of two slots to one common target near the window are alike, if both codes agree. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {S S' : SFan} {Q Q' : Set Sph} {A : List DirectedPortion} {W O : Set Sph} {V : Window}

def kap2 (S : SFan) (Q : Set Sph) (A : List DirectedPortion) (K : Set Sph) : Anc A → Set Sph × Set Sph := fun a =>
  if Marked S a then (arcOf S (gapOf S Q a) ∩ K, sideOf S a ∩ K) else (∅, ∅)

theorem dir_signs {R : Set Sph} {f g : SphereMap} {C : Curve} (hC : C.Simple) (h : SameSigns R f g C.trace) {s t : ℝ}
    (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) : firstDirectionIn R f C s t = firstDirectionIn R g C s t := by
  have h1 : Shared C C 1 1 := ⟨hC, hC, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have := h1.direction (f := f) (g := g) (R := R) (by rw [N1_1.part_zero_one]; exact h) (a := C.run s) (b := C.run t)
    (by rw [N1_1.part_zero_one]; exact mem_image_of_mem _ hs) (by rw [N1_1.part_zero_one]; exact mem_image_of_mem _ ht)
  rwa [P222.firstTime_run hC hs, P222.firstTime_run hC ht] at this

/-- The first contact after the source is the source: it is on no side. -/
theorem dir_src (H : S.Ok) {y : Sph} (hy : y ∈ S.Y) {t : ℝ} (h0 : 0 < t) : firstDirectionIn S.R (S.chart y) (S.P y) 0 t = some false := by
  have acc := H.acc y hy
  obtain ⟨r, hr, -, hrc⟩ := acc t h0
  have e : sInf (insert t {u | u ∈ Ioc 0 t ∧ (S.P y).run u ∈ frontier S.R}) = 0 := by
    have bd : BddBelow (insert t {u | u ∈ Ioc 0 t ∧ (S.P y).run u ∈ frontier S.R}) := ⟨0, by
      rintro x (rfl | hx)
      · exact h0.le
      · exact hx.1.1.le⟩
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_csInf (insert_nonempty _ _) ?_)
    · obtain ⟨r', hr', -, hrc'⟩ := acc (min t ε) (lt_min h0 hε)
      exact (csInf_le bd (Or.inr ⟨⟨hr'.1, hr'.2.le.trans (min_le_left _ _)⟩, hrc'⟩)).trans_lt (by
        rw [zero_add]; exact hr'.2.trans_le (min_le_right _ _))
    · rintro x (rfl | hx)
      · exact h0.le
      · exact hx.1.1.le
  unfold firstDirectionIn
  rw [ite_eq_left ⟨r, ⟨hr.1, hr.2.le⟩, hrc⟩, e]
  have h1 : (S.P y).run 0 = S.x := H.start y hy
  rw [h1]
  congr 1
  rw [decide_eq_false_iff_not, H.sign y hy _ H.source (H.target y hy).2.symm, H.zero]
  exact fun hh => lt_irrefl _ hh.1

/-- The first contact after the last marker is the end of its crosscut. -/
theorem dir_last (H : One S Q A W O) {a : Curve} (ha : a ∈ A) {y : Sph} (hy : y ∈ S.Y) (hm : markerPoint a ∈ (S.P y).trace) :
    firstDirectionIn S.R (S.chart y) (S.P y) (mt (S.P y) a) 1 = some (decide (y ∉ sideOf S a)) := by
  obtain ⟨s, t, s0, t1, hst, e⟩ := exc_run H ha hy hm
  obtain ⟨hg, -⟩ := exc_spec H ha ⟨y, hy, hm⟩
  have hP := H.ok.simple y hy
  have h1 : (S.P y).run t = (exc S a).finish := by rw [← e, N31_6.finish_part]
  have hf := (H.ok.cross _ hg).2.2.1
  have h2 : sInf (insert 1 {u | u ∈ Ioc (mt (S.P y) a) 1 ∧ (S.P y).run u ∈ frontier S.R}) = t := by
    have bd : BddBelow (insert 1 {u | u ∈ Ioc (mt (S.P y) a) 1 ∧ (S.P y).run u ∈ frontier S.R}) := ⟨t, by
      rintro x (rfl | hx)
      · exact t1
      · by_contra hlt
        rw [not_le] at hlt
        refine (H.ok.isOpen.frontier_eq ▸ hx.2).2 ((H.ok.cross _ hg).2.2.2 ?_)
        rw [← e, P222.openTrace_part hP s0 (hst.1.trans hst.2) t1]
        exact ⟨x, ⟨hst.1.trans hx.1.1, hlt⟩, rfl⟩⟩
    refine le_antisymm (csInf_le bd (Or.inr ⟨⟨hst.2, t1⟩, h1 ▸ hf⟩)) (le_csInf (insert_nonempty _ _) ?_)
    rintro x (rfl | hx)
    · exact t1
    · by_contra hlt
      rw [not_le] at hlt
      refine (H.ok.isOpen.frontier_eq ▸ hx.2).2 ((H.ok.cross _ hg).2.2.2 ?_)
      rw [← e, P222.openTrace_part hP s0 (hst.1.trans hst.2) t1]
      exact ⟨x, ⟨hst.1.trans hx.1.1, hlt⟩, rfl⟩
  have hne : (exc S a).finish ≠ y := fun hh => H.ok.offE y hy _ hg (hh ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  obtain ⟨p0, p1, p2⟩ := finish_turn H ha ⟨y, hy, hm⟩
  obtain ⟨y1, y2⟩ := H.ok.turn _ (H.ok.target y hy).1
  have hTne : S.T (exc S a).finish ≠ S.T y := fun hh => hne (by rw [← p2, hh, y2])
  have hy0 : 0 < S.T y := lt_of_le_of_ne y1.1 fun h0 => (H.ok.target y hy).2 (by
    rw [← y2, ← h0, ← H.ok.zero]; exact (H.ok.turn _ H.ok.source).2)
  unfold firstDirectionIn
  rw [ite_eq_left ⟨t, ⟨hst.2, t1⟩, h1 ▸ hf⟩, h2, h1]
  congr 1
  rw [decide_eq_decide, H.ok.sign y hy _ hf hne]
  constructor
  · rintro ⟨-, k⟩ ⟨-, -, k'⟩
    exact lt_asymm k k'
  · intro k
    refine ⟨p0, lt_of_le_of_ne (not_lt.1 fun k' => k ⟨(H.ok.target y hy).1, hy0, k'⟩) hTne⟩

/-- On a leg the two charts of two targets behind the marker have the same signs. -/
theorem leg_signs (H : One S Q A W O) {b : Curve} (hb : b ∈ A) {y : Sph} (hy : y ∈ S.Y) (hm : markerPoint b ∈ (S.P y).trace) :
    SameSigns S.R (S.chart y) (S.chart (rep S Q b)) (leg S (rep S Q b) b).trace := by
  have hM : Marked S b := ⟨y, hy, hm⟩
  obtain ⟨r1, r2⟩ := rep_spec H hb hM
  have hr := H.sub r1
  have G := gapOf_spec H hb hM
  have g1 := (G.2.2.2.1 y hy).1 hm
  have g2 := (G.2.2.2.1 _ hr).1 r2
  have off : ∀ {z : Sph}, z ∈ S.Y → markerPoint b ∈ (S.P z).trace → z ∉ (leg S z b).trace := by
    intro z hz hmz hh
    obtain ⟨m0, m1, -⟩ := mt_spec H hb hz hmz
    unfold leg at hh
    rw [cut_trace _ m0.le m1.le] at hh
    obtain ⟨x, hx, e⟩ := hh
    have := H.ok.simple z hz ⟨hx.1, hx.2.trans m1.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (H.ok.finish z hz).symm)
    linarith [hx.2]
  have e := leg_indep H hb hy hr hm r2
  intro w hw hwf
  rw [H.ok.sign y hy w hwf (fun hh => off hy hm (by rw [e, ← hh]; exact hw)), H.ok.sign _ hr w hwf (fun hh => off hr r2 (hh ▸ hw))]
  have h3 := G.2.2.2.2.1 w hwf hw
  constructor
  · rintro ⟨k0, k1⟩
    exact ⟨k0, by by_contra hh; exact h3 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨k0, k1⟩
    exact ⟨k0, by by_contra hh; exact h3 ⟨by linarith, by linarith⟩⟩

/-- A portion which ends at a marker, read on the leg to this marker. -/
theorem piece_leg (H : One S Q A W O) {b : Curve} (hb : b ∈ A) {y : Sph} (hy : y ∈ S.Y) (hm : markerPoint b ∈ (S.P y).trace) {u : Tok}
    (hu : u ∈ toks A (S.P y)) (hut : u ≠ Tok.tgt) (h : u.time (S.P y) ≤ mt (S.P y) b) :
    let C := leg S (rep S Q b) b
    u ∈ toks A C ∧ Tok.mk b ∈ toks A C ∧ piece (S.P y) u (Tok.mk b) = piece C u (Tok.mk b) ∧
      firstDirectionIn S.R (S.chart y) (S.P y) (u.time (S.P y)) ((Tok.mk b).time (S.P y)) =
        firstDirectionIn S.R (S.chart (rep S Q b)) C (u.time C) ((Tok.mk b).time C) := by
  obtain ⟨r1, r2⟩ := rep_spec H hb ⟨y, hy, hm⟩
  obtain ⟨m0, m1, m2⟩ := mt_spec H hb hy hm
  have hP := H.ok.simple y hy
  have e : leg S (rep S Q b) b = (S.P y).part 0 (mt (S.P y) b) := (leg_indep H hb hy (H.sub r1) hm r2).symm
  have hs := leg_signs H hb hy hm
  intro C
  have k1 : u ∈ toks A C := by rw [show C = _ from e]; exact cut_tok' hP m0 m1.le hu hut h
  have k2 : Tok.mk b ∈ toks A C := by rw [show C = _ from e]; exact cut_tok' hP m0 m1.le (mk_mem hb hm) (by simp) le_rfl
  have hC : C.Simple := by rw [show C = _ from e]; exact simple_part' hP le_rfl m0 m1.le
  have t1 : u.time (S.P y) = mt (S.P y) b * u.time C := by
    have := (cut_tok hP m0 m1.le (show u ∈ toks A ((S.P y).part 0 (mt (S.P y) b)) from e ▸ k1) hut).2
    rw [this, ← e]
  have t2 : (Tok.mk b).time (S.P y) = mt (S.P y) b * (Tok.mk b).time C := by
    have := (cut_tok hP m0 m1.le (show Tok.mk b ∈ toks A ((S.P y).part 0 (mt (S.P y) b)) from e ▸ k2) (by simp)).2
    rw [this, ← e]
  have I1 := (Tok.time_spec hC k1).1
  have I2 := (Tok.time_spec hC k2).1
  refine ⟨k1, k2, ?_, ?_⟩
  · unfold piece
    rw [t1, t2]
    have := cut_run (S.P y) ⟨m0.le, m1.le⟩ I1.1 I2.2
    rw [image_mul_left_Icc' m0] at this
    rw [← this, ← e]
  · rw [t1, t2, ← cut_dir (S.P y) m0 m1.le I1 I2, ← e]
    exact dir_signs hC hs I1 I2

/-- **Both codes agree: the paths to a common local target are alike.** -/
theorem local_alike (H : One S Q A W (onSphere V)) (H' : One S' Q' A W (onSphere V)) {K : Set Sph} (hKW : K ⊆ W)
    (hk : kap1 S Q A (onSphere V) = kap1 S' Q' A (onSphere V)) (hk2 : kap2 S Q A K = kap2 S' Q' A K) {y : Sph} (hy : y ∈ S.Y) (hy' : y ∈ S'.Y) (hyK : y ∈ K) :
    Alike A S.R S'.R (S.chart y) (S'.chart y) (onSphere V) (S.P y) (S'.P y) := by
  have hP := H.ok.simple y hy
  have hP' := H'.ok.simple y hy'
  have mk1 : ∀ a ∈ A, (Marked S a ↔ Marked S' a) := fun a ha => (kap1_spec hk ha).2.1
  have mark : ∀ {S : SFan} {Q : Set Sph}, One S Q A W (onSphere V) → y ∈ S.Y → ∀ (a : DirectedPortion) (ha : a ∈ A),
      (markerPoint a ∈ (S.P y).trace ↔ Marked S a ∧ y ∈ (kap2 S Q A K ⟨a, ha⟩).1) := by
    intro S Q H hy a ha
    constructor
    · intro hm
      have hM : Marked S a := ⟨y, hy, hm⟩
      unfold kap2
      rw [ite_eq_left hM]
      exact ⟨hM, ⟨(H.ok.target y hy).1, ((gapOf_spec H ha hM).2.2.2.1 y hy).1 hm⟩, hyK⟩
    · rintro ⟨hM, h2⟩
      unfold kap2 at h2
      rw [ite_eq_left hM] at h2
      exact ((gapOf_spec H ha hM).2.2.2.1 y hy).2 h2.1.2
  have hm : SameMarks A (S.P y) (S'.P y) := fun a ha => by rw [mark H hy a ha, mark H' hy' a ha, mk1 a ha, hk2]
  have side : ∀ a ∈ A, markerPoint a ∈ (S.P y).trace → (y ∈ sideOf S a ↔ y ∈ sideOf S' a) := fun a ha hma => by
    have hM : Marked S a := ⟨y, hy, hma⟩
    have := congrArg Prod.snd (congrFun hk2 ⟨a, ha⟩)
    unfold kap2 at this
    rw [ite_eq_left hM, ite_eq_left ((mk1 a ha).1 hM)] at this
    exact ⟨fun hh => (this.subset ⟨hh, hyK⟩).1, fun hh => (this.superset ⟨hh, hyK⟩).1⟩
  have cd := fun {b : Curve} (hb : b ∈ A) => (kap1_spec hk hb).2.2
  -- times of tokens
  have pos : ∀ {S : SFan} {Q : Set Sph}, One S Q A W (onSphere V) → y ∈ S.Y → ∀ a ∈ A, markerPoint a ∈ (S.P y).trace →
      0 < (Tok.mk a).time (S.P y) ∧ (Tok.mk a).time (S.P y) < 1 := fun H hy a ha hma => ⟨(mt_spec H ha hy hma).1, (mt_spec H ha hy hma).2.1⟩
  have ordm : ∀ {S : SFan} {Q : Set Sph}, One S Q A W (onSphere V) → y ∈ S.Y → ∀ a ∈ A, ∀ b ∈ A, markerPoint a ∈ (S.P y).trace → markerPoint b ∈ (S.P y).trace →
      ((Tok.mk a).time (S.P y) ≤ (Tok.mk b).time (S.P y) ↔ Tok.mk a ∈ toks A (leg S (rep S Q b) b)) := by
    intro S Q H hy a ha b hb hma hmb
    have hP := H.ok.simple y hy
    constructor
    · exact fun h => (piece_leg H hb hy hmb (mk_mem ha hma) (by simp) h).1
    · intro h
      obtain ⟨r1, r2⟩ := rep_spec H hb ⟨y, hy, hmb⟩
      obtain ⟨m0, m1, -⟩ := mt_spec H hb hy hmb
      rw [← leg_indep H hb hy (H.sub r1) hmb r2] at h
      have h2 := cut_tok hP m0 m1.le h (by simp)
      have h3 := (Tok.time_spec (simple_part' hP le_rfl m0 m1.le) h).1.2
      rw [h2.2]
      show mt (S.P y) b * _ ≤ mt (S.P y) b
      nlinarith
  have ho : SameOrder A (S.P y) (S'.P y) := by
    intro u hu v hv
    have hu' : u ∈ toks A (S'.P y) := hm.toks ▸ hu
    have hv' : v ∈ toks A (S'.P y) := hm.toks ▸ hv
    rcases mem_toks.1 hu with rfl | rfl | ⟨a, ha, hma, rfl⟩
    · rw [time_src hP, time_src hP']
      exact iff_of_true (Tok.time_spec hP hv).1.1 (Tok.time_spec hP' hv').1.1
    · rw [time_tgt hP, time_tgt hP']
      rcases mem_toks.1 hv with rfl | rfl | ⟨b, hb, hmb, rfl⟩
      · rw [time_src hP, time_src hP']
      · rw [time_tgt hP, time_tgt hP']
      · exact iff_of_false (not_le.2 (pos H hy b hb hmb).2) (not_le.2 (pos H' hy' b hb ((hm b hb).1 hmb)).2)
    · have hma' := (hm a ha).1 hma
      rcases mem_toks.1 hv with rfl | rfl | ⟨b, hb, hmb, rfl⟩
      · rw [time_src hP, time_src hP']
        exact iff_of_false (not_le.2 (pos H hy a ha hma).1) (not_le.2 (pos H' hy' a ha hma').1)
      · rw [time_tgt hP, time_tgt hP']
        exact iff_of_true (pos H hy a ha hma).2.le (pos H' hy' a ha hma').2.le
      · rw [ordm H hy a ha b hb hma hmb, ordm H' hy' a ha b hb hma' ((hm b hb).1 hmb)]
        exact iff_of_eq (congrFun (congrArg Prod.fst (cd hb)) ⟨Tok.mk a, Or.inr (Or.inr ⟨a, ha, rfl⟩)⟩)
  have main : ∀ u v, Next A (S.P y) u v → u.time (S.P y) < v.time (S.P y) → (piece (S.P y) u v ⊆ onSphere V ↔ piece (S'.P y) u v ⊆ onSphere V) ∧
      firstDirectionIn S.R (S.chart y) (S.P y) (u.time (S.P y)) (v.time (S.P y)) =
        firstDirectionIn S'.R (S'.chart y) (S'.P y) (u.time (S'.P y)) (v.time (S'.P y)) := by
    intro u v n h
    have n' := n.other hm ho
    have h' := lt_other hm ho n h
    have hut := Next.not_tgt hP h n.right
    rcases mem_toks.1 n.right with rfl | rfl | ⟨b, hb, hmb, rfl⟩
    · exact absurd rfl (Next.not_src hP h n.left)
    · constructor
      · refine iff_of_true (next_stays' hP (H.band y hy) n ⟨y, ⟨1, ⟨?_, ?_⟩, H.ok.finish y hy⟩, hKW hyK⟩)
          (next_stays' hP' (H'.band y hy') n' ⟨y, ⟨1, ⟨?_, ?_⟩, H'.ok.finish y hy'⟩, hKW hyK⟩)
        · exact (Tok.time_spec hP n.left).1.2
        · rw [time_tgt hP]
        · exact (Tok.time_spec hP' n'.left).1.2
        · rw [time_tgt hP']
      · rw [time_tgt hP, time_tgt hP'] at *
        rcases mem_toks.1 n.left with rfl | rfl | ⟨a, ha, hma, rfl⟩
        · rw [time_src hP, time_src hP', dir_src H.ok hy one_pos, dir_src H'.ok hy' one_pos]
        · exact absurd rfl hut
        · have := dir_last H ha hy hma
          have h2 := dir_last H' ha hy' ((hm a ha).1 hma)
          show firstDirectionIn _ _ _ (mt (S.P y) a) 1 = firstDirectionIn _ _ _ (mt (S'.P y) a) 1
          rw [this, h2]
          congr 1
          rw [decide_eq_decide, side a ha hma]
    · have hmb' := (hm b hb).1 hmb
      obtain ⟨p1, p2, p3, p4⟩ := piece_leg H hb hy hmb n.left hut n.le
      obtain ⟨p1', p2', p3', p4'⟩ := piece_leg H' hb hy' hmb' n'.left hut n'.le
      let U : AllTok A := ⟨u, toks_all p1⟩
      let B : AllTok A := ⟨Tok.mk b, toks_all p2⟩
      rw [p3, p3', p4, p4']
      exact ⟨iff_of_eq (congrFun (congrFun (congrArg (fun c => c.2.2.1) (cd hb)) U) B), congrFun (congrFun (congrArg (fun c => c.2.2.2) (cd hb)) U) B⟩
  exact ⟨hm, ho, fun u v n h => (main u v n h).1, fun u v n h _ => (main u v n h).2⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.local_alike
