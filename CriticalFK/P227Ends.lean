import CriticalFK.P227Class

/-! P227: the legs of two slots with the same first code; their contacts near the window; the ends of the crosscuts
through the markers. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {S S' : SFan} {Q Q' : Set Sph} {A : List DirectedPortion} {W O : Set Sph} {V : Window}

abbrev Anc (A : List DirectedPortion) := {a : Curve // a ∈ A}

instance (A : List DirectedPortion) : Finite (Anc A) := A.finite_toSet.to_subtype

def kap1 (S : SFan) (Q : Set Sph) (A : List DirectedPortion) (O : Set Sph) : Anc A → Prop × Prop × LCode A := fun a =>
  (Fwd S a, Marked S a, lcode A S.R (S.chart (rep S Q a)) O (leg S (rep S Q a) a))

/-- All pairs of tests of two slots satisfy P6.13. -/
def AllMatch (S S' : SFan) (Q Q' : Set Sph) (V : Window) : Prop :=
  ∀ q ∈ Q, ∀ q' ∈ Q', Matches S.R S'.R V (S.chart q) (S'.chart q') (S.P q) (S'.P q')

theorem kap1_spec (h : kap1 S Q A O = kap1 S' Q' A O) {a : Curve} (ha : a ∈ A) : (Fwd S a ↔ Fwd S' a) ∧ (Marked S a ↔ Marked S' a) ∧
    lcode A S.R (S.chart (rep S Q a)) O (leg S (rep S Q a) a) = lcode A S'.R (S'.chart (rep S' Q' a)) O (leg S' (rep S' Q' a) a) := by
  have := congrFun h ⟨a, ha⟩
  exact ⟨iff_of_eq (congrArg Prod.fst this), iff_of_eq (congrArg (fun c => c.2.1) this), congrArg (fun c => c.2.2) this⟩

/-- The legs of two slots to the same marker: all that the comparison of legs needs. -/
theorem leg_data (H : One S Q A W (onSphere V)) (H' : One S' Q' A W (onSphere V)) (T : Two S S' A (onSphere V)) (hM : AllMatch S S' Q Q' V)
    (hk : kap1 S Q A (onSphere V) = kap1 S' Q' A (onSphere V)) {a : Curve} (ha : a ∈ A) (hm : Marked S a) :
    Duo S.R S'.R (S.chart (rep S Q a)) (S'.chart (rep S' Q' a)) (onSphere V) True (leg S (rep S Q a) a) (leg S' (rep S' Q' a) a) ∧
      Linked A (leg S (rep S Q a) a) (leg S' (rep S' Q' a) a) ∧
      Alike A S.R S'.R (S.chart (rep S Q a)) (S'.chart (rep S' Q' a)) (onSphere V) (leg S (rep S Q a) a) (leg S' (rep S' Q' a) a) ∧
      ((leg S (rep S Q a) a).start = (leg S' (rep S' Q' a) a).start ∨ (leg S (rep S Q a) a).start ∉ onSphere V) := by
  have hm' := (kap1_spec hk ha).2.1.1 hm
  obtain ⟨r1, r2⟩ := rep_spec H ha hm
  obtain ⟨r1', r2'⟩ := rep_spec H' ha hm'
  have y1 := H.sub r1
  have y1' := H'.sub r1'
  obtain ⟨a0, a1, -⟩ := mt_spec H ha y1 r2
  obtain ⟨b0, b1, -⟩ := mt_spec H' ha y1' r2'
  have L := linked_paths H H' (fun a ha => (kap1_spec hk ha).1) y1 y1'
  refine ⟨duo_cut (hM _ r1 _ r1') (H.ok.simple _ y1) (H'.ok.simple _ y1') a0 a1.le b0 b1.le fun _ => Or.inr ((L a ha r2 r2').2 a0 b0),
    linked_cut (H.ok.simple _ y1) (H'.ok.simple _ y1') L a0 a1.le b0 b1.le, code_alike (kap1_spec hk ha).2.2, ?_⟩
  unfold leg
  rw [N31_6.start_part, N31_6.start_part]
  have e1 := H.ok.start _ y1
  have e2 := H'.ok.start _ y1'
  change (S.P _).run 0 = _ at e1
  change (S'.P _).run 0 = _ at e2
  rw [e1, e2]
  exact T.source.imp id And.left

/-- Each time lies between two consecutive tokens. -/
theorem between_tokens {C : Curve} (hC : C.Simple) {r : ℝ} (hr : r ∈ unitInterval) :
    ∃ u v, Next A C u v ∧ r ∈ Icc (u.time C) (v.time C) ∧ u.time C < v.time C := by
  have key : ∀ p : ℝ → Prop, p 0 → ¬ p 1 → (∀ s t, s ≤ t → p t → p s) → ∃ u v, Next A C u v ∧ p (u.time C) ∧ ¬ p (v.time C) := by
    intro p p0 p1 hp
    obtain ⟨u, hu, hmax⟩ := ((toks A C).toFinset.filter fun c => p (c.time C)).exists_max_image (fun c => c.time C)
      ⟨Tok.src, Finset.mem_filter.2 ⟨List.mem_toFinset.2 src_mem, by rw [time_src hC]; exact p0⟩⟩
    obtain ⟨v, hv, hmin⟩ := ((toks A C).toFinset.filter fun c => ¬ p (c.time C)).exists_min_image (fun c => c.time C)
      ⟨Tok.tgt, Finset.mem_filter.2 ⟨List.mem_toFinset.2 tgt_mem, by rw [time_tgt hC]; exact p1⟩⟩
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    refine ⟨u, v, ⟨List.mem_toFinset.1 hu1, List.mem_toFinset.1 hv1, not_lt.1 fun h => hv2 (hp _ _ h.le hu2), fun c hc => ?_⟩, hu2, hv2⟩
    by_cases h : p (c.time C)
    · exact Or.inl (hmax c (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hc, h⟩))
    · exact Or.inr (hmin c (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hc, h⟩))
  rcases hr.2.lt_or_eq with h1 | h1
  · obtain ⟨u, v, n, h2, h3⟩ := key (· ≤ r) hr.1 (not_le.2 h1) fun s t h h' => h.trans h'
    exact ⟨u, v, n, ⟨h2, (not_le.1 h3).le⟩, h2.trans_lt (not_le.1 h3)⟩
  · obtain ⟨u, v, n, h2, h3⟩ := key (· < 1) one_pos (lt_irrefl _) fun s t h h' => h.trans_lt h'
    exact ⟨u, v, n, ⟨h1 ▸ h2.le, h1 ▸ not_lt.1 h3⟩, h2.trans_le (not_lt.1 h3)⟩

/-- **The part of a leg near the window is common.** -/
theorem leg_near (H : One S Q A W (onSphere V)) (H' : One S' Q' A W (onSphere V)) (T : Two S S' A (onSphere V)) (hM : AllMatch S S' Q Q' V)
    (hk : kap1 S Q A (onSphere V) = kap1 S' Q' A (onSphere V)) {a : Curve} (ha : a ∈ A) (hm : Marked S a) {w : Sph}
    (hw : w ∈ (leg S (rep S Q a) a).trace) (hwW : w ∈ W) : w ∈ (leg S' (rep S' Q' a) a).trace := by
  obtain ⟨D, L, al, hs⟩ := leg_data H H' T hM hk ha hm
  obtain ⟨r, hr, rfl⟩ := hw
  obtain ⟨u, v, n, h1, h2⟩ := between_tokens (A := A) D.left hr
  obtain ⟨r1, r2⟩ := rep_spec H ha hm
  obtain ⟨a0, a1, -⟩ := mt_spec H ha (H.sub r1) r2
  have hi : piece (leg S (rep S Q a) a) u v ⊆ onSphere V := next_stays (H.ok.simple _ (H.sub r1)) (H.band _ (H.sub r1)) a0 a1.le n
    ⟨_, ⟨r, h1, rfl⟩, hwW⟩
  have e := duo_piece D L al hs n h2 hi fun _ => trivial
  have n' := n.other al.marks al.order
  have h3 : (leg S (rep S Q a) a).run r ∈ piece (leg S (rep S Q a) a) u v := ⟨r, h1, rfl⟩
  rw [← piece_part D.left n, e, piece_part D.right n'] at h3
  obtain ⟨t, ht, e2⟩ := h3
  exact ⟨t, ⟨(Tok.time_spec D.right n'.left).1.1.trans ht.1, ht.2.trans (Tok.time_spec D.right n'.right).1.2⟩, e2⟩

/-- The crosscut through a marker, on a path. -/
theorem exc_at (H : One S Q A W O) {a : Curve} (ha : a ∈ A) {y : Sph} (hy : y ∈ S.Y) (hm : markerPoint a ∈ (S.P y).trace) :
    ∃ g ∈ S.E, markerPoint a ∈ g.openTrace ∧ ∃ s t, 0 ≤ s ∧ t ≤ 1 ∧ mt (S.P y) a ∈ Ioo s t ∧ (S.P y).part s t = g := by
  obtain ⟨g, hg, hmg⟩ := H.ok.onE y hy _ hm (((H.clean a ha).2 y hy) hm).1
  obtain ⟨s, t, h0, h1, h2, e⟩ := H.ok.runs y hy g hg ⟨_, hm, hmg⟩
  have hP := H.ok.simple y hy
  have h3 := hmg
  rw [← e, P222.openTrace_part hP h0 h1 h2] at h3
  obtain ⟨r, hr, hre⟩ := h3
  have : mt (S.P y) a = r := by unfold mt; rw [← hre]; exact P222.firstTime_run hP ⟨h0.trans hr.1.le, hr.2.le.trans h2⟩
  exact ⟨g, hg, hmg, s, t, h0, h2, this ▸ hr, e⟩

theorem exc_unique (H : S.Ok) {g g' : Curve} (hg : g ∈ S.E) (hg' : g' ∈ S.E) {m : Sph} (h : m ∈ g.openTrace) (h' : m ∈ g'.openTrace) :
    g.openTrace = g'.openTrace := by
  have conn : ∀ c : Curve, IsPreconnected c.openTrace := fun c => isPreconnected_Ioo.image _ (P222.continuous_run c).continuousOn
  exact Subset.antisymm (H.conn _ (conn g) (fun z hz => ⟨g, hg, hz⟩) g' hg' ⟨m, h, h'⟩) (H.conn _ (conn g') (fun z hz => ⟨g', hg', hz⟩) g hg ⟨m, h', h⟩)

theorem closure_open (c : Curve) : c.trace ⊆ closure c.openTrace := by
  have := image_closure_subset_closure_image (s := Ioo (0:ℝ) 1) (P222.continuous_run c)
  rwa [closure_Ioo zero_ne_one] at this

theorem trace_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (P222.continuous_run c)).isClosed

theorem ends_of_frontier (H : S.Ok) {g : Curve} (hg : g ∈ S.E) {z : Sph} (hz : z ∈ g.trace) (hf : z ∈ frontier S.R) : z = g.start ∨ z = g.finish := by
  obtain ⟨-, -, -, ho⟩ := H.cross g hg
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.eq_or_lt with h0 | h0
  · exact Or.inl (by rw [← h0]; rfl)
  rcases ht.2.eq_or_lt with h1 | h1
  · exact Or.inr (by rw [h1]; rfl)
  · exact absurd (ho ⟨t, ⟨h0, h1⟩, rfl⟩) (H.isOpen.frontier_eq ▸ hf).2

/-- **An end near the window of a crosscut through a marker is an end of a crosscut of the other slot through some
marker.** -/
theorem exc_ends (H : One S Q A W O) (H' : One S' Q' A W O) (T : Two S S' A O) (hWO : W ⊆ O) (hmk : ∀ a ∈ A, Marked S a → Marked S' a)
    {a : Curve} (ha : a ∈ A) {y : Sph} (hy : y ∈ S.Y) (hm : markerPoint a ∈ (S.P y).trace) {g : Curve} (hg : g ∈ S.E) (hmg : markerPoint a ∈ g.openTrace)
    {z : Sph} (hz : z = g.start ∨ z = g.finish) (hzW : z ∈ W) :
    ∃ b ∈ A, Marked S' b ∧ ∀ g' ∈ S'.E, markerPoint b ∈ g'.openTrace → z = g'.start ∨ z = g'.finish := by
  have hP := H.ok.simple y hy
  obtain ⟨g₀, hg₀, hmg₀, s, t, h0, h2, hr, e⟩ := exc_at H ha hy hm
  have h1 : s < t := hr.1.trans hr.2
  have ho := exc_unique H.ok hg hg₀ hmg hmg₀
  have hzg : z ∈ g₀.trace := by
    have hzg : z ∈ g.trace := by rcases hz with rfl | rfl <;> [exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩]
    exact closure_minimal (ho ▸ image_mono Ioo_subset_Icc_self) (trace_closed g₀) (closure_open g hzg)
  have hzf : z ∈ frontier S.R := by rcases hz with rfl | rfl <;> [exact (H.ok.cross g hg).2.1; exact (H.ok.cross g hg).2.2.1]
  have hz₀ := ends_of_frontier H.ok hg₀ hzg hzf
  have hends : z = (S.P y).run s ∨ z = (S.P y).run t := by
    rwa [← e, N31_6.start_part, N31_6.finish_part] at hz₀
  -- the marker nearest to z on this crosscut
  obtain ⟨c, hc, hcI⟩ : ∃ c, (c = s ∨ c = t) ∧ (S.P y).run c = z := by rcases hends with h | h <;> [exact ⟨s, Or.inl rfl, h.symm⟩; exact ⟨t, Or.inr rfl, h.symm⟩]
  let N : Finset (Anc A) := (Set.toFinite {b : Anc A | markerPoint b.1 ∈ (S.P y).trace ∧ mt (S.P y) b.1 ∈ Ioo s t}).toFinset
  obtain ⟨⟨b, hb⟩, hbN, hmin⟩ := N.exists_min_image (fun b => |mt (S.P y) b.1 - c|) ⟨⟨a, ha⟩, by simp only [N, Set.Finite.mem_toFinset]; exact ⟨hm, hr⟩⟩
  simp only [N, Set.Finite.mem_toFinset, mem_ofPred_eq] at hbN hmin
  obtain ⟨hbm, hbt⟩ := hbN
  set τ := mt (S.P y) b with hτ
  have cI : c ∈ Icc s t := by rcases hc with rfl | rfl <;> [exact ⟨le_rfl, h1.le⟩; exact ⟨h1.le, le_rfl⟩]
  have hτc : τ ≠ c := by rcases hc with rfl | rfl <;> [exact hbt.1.ne'; exact hbt.2.ne]
  have sub : uIcc τ c ⊆ Icc s t := uIcc_subset_Icc ⟨hbt.1.le, hbt.2.le⟩ cI
  have inI : ∀ {x}, x ∈ Icc s t → x ∈ unitInterval := fun hx => ⟨h0.trans hx.1, hx.2.trans h2⟩
  have strict : ∀ x ∈ uIcc τ c, x ≠ c → x ∈ Ioo s t := by
    intro x hx hxc
    have h3 := sub hx
    rcases hc with rfl | rfl
    · exact ⟨lt_of_le_of_ne h3.1 hxc.symm, by rw [uIcc_of_ge hbt.1.le] at hx; exact hx.2.trans_lt hbt.2⟩
    · exact ⟨by rw [uIcc_of_le hbt.2.le] at hx; exact hbt.1.trans_le hx.1, lt_of_le_of_ne h3.2 hxc⟩
  have inO : ∀ x ∈ uIcc τ c, (S.P y).run x ∈ O := by
    intro x hx
    by_contra hxO
    obtain ⟨b', hb', r, hrr, hre⟩ := H.band y hy c (inI cI) x (inI (sub hx)) (hcI ▸ hzW) hxO
    have hxc : x ≠ c := by rintro rfl; rw [hcI] at hxO; exact hxO (hWO hzW)
    have hr1 : r ∈ uIcc τ c ∧ r ≠ c ∧ r ≠ τ ∧ |r - c| < |τ - c| := by
      rcases le_total τ c with hle | hle
      · rw [uIcc_of_le hle] at hx ⊢
        have hr2 : r ∈ Ioo x c := by
          rcases hrr with h | h
          · exact absurd (h.1.trans h.2) (not_lt.2 hx.2)
          · exact h
        refine ⟨⟨hx.1.trans hr2.1.le, hr2.2.le⟩, hr2.2.ne, (hx.1.trans_lt hr2.1).ne', ?_⟩
        rw [abs_sub_comm, abs_sub_comm τ, abs_of_pos (sub_pos.2 hr2.2), abs_of_nonneg (sub_nonneg.2 hle)]
        linarith [hx.1, hr2.1]
      · rw [uIcc_of_ge hle] at hx ⊢
        have hr2 : r ∈ Ioo c x := by
          rcases hrr with h | h
          · exact h
          · exact absurd (h.1.trans h.2) (not_lt.2 hx.1)
        refine ⟨⟨hr2.1.le, hr2.2.le.trans hx.2⟩, hr2.1.ne', (hr2.2.trans_le hx.2).ne, ?_⟩
        rw [abs_of_pos (sub_pos.2 hr2.1), abs_of_nonneg (sub_nonneg.2 hle)]
        linarith [hx.2, hr2.2]
    have hrI := inI (sub hr1.1)
    have hrt : mt (S.P y) b' = r := by unfold mt; rw [← hre]; exact P222.firstTime_run hP hrI
    have := hmin ⟨b', hb'⟩ ⟨⟨r, hrI, hre⟩, by show mt (S.P y) b' ∈ _; rw [hrt]; exact strict r hr1.1 hr1.2.1⟩
    simp only [hrt] at this
    exact absurd hr1.2.2.2 (not_lt.2 this)
  refine ⟨b, hb, hmk b hb ⟨y, hy, hbm⟩, fun g' hg' hmg' => ?_⟩
  let J : Set ℝ := uIcc τ c \ {c}
  have hJ : IsPreconnected J := by
    refine (convex_iff_ordConnected.2 ?_ : Convex ℝ J).isPreconnected
    refine ⟨fun x hx x' hx' w hw => ⟨ordConnected_uIcc.out hx.1 hx'.1 hw, fun hwc => ?_⟩⟩
    rw [mem_singleton_iff] at hwc
    subst hwc
    rcases le_total τ w with hle | hle
    · have h3 := hx'.1
      rw [uIcc_of_le hle] at h3
      exact hx'.2 (le_antisymm h3.2 hw.2)
    · have h3 := hx.1
      rw [uIcc_of_ge hle] at h3
      exact hx.2 (le_antisymm hw.1 h3.1)
  have hJ1 : ∀ z ∈ (S.P y).run '' J, ∃ g ∈ S'.E, z ∈ g.openTrace := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := strict x hx.1 hx.2
    have h3 : (S.P y).run x ∈ S.lay := ⟨g₀, hg₀, by rw [← e, P222.openTrace_part hP h0 h1 h2]; exact ⟨x, hx', rfl⟩⟩
    exact (T.layer.subset ⟨h3, inO x hx.1⟩).1
  have hτr : (S.P y).run τ = markerPoint b := (mt_spec H hb hy hbm).2.2
  have h4 := H'.ok.conn _ (hJ.image _ (P222.continuous_run _).continuousOn) hJ1 g' hg' ⟨_, ⟨τ, ⟨left_mem_uIcc, hτc⟩, rfl⟩, hτr ▸ hmg'⟩
  have h5 : z ∈ g'.trace := by
    have h6 : c ∈ closure J := by
      rcases lt_or_gt_of_ne hτc with h | h
      · have : Ioo τ c ⊆ J := fun x hx => ⟨by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hx, hx.2.ne⟩
        exact closure_mono this (by rw [closure_Ioo h.ne]; exact ⟨h.le, le_rfl⟩)
      · have : Ioo c τ ⊆ J := fun x hx => ⟨by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hx, hx.1.ne'⟩
        exact closure_mono this (by rw [closure_Ioo h.ne]; exact ⟨le_rfl, h.le⟩)
    rw [← hcI]
    exact closure_minimal (h4.trans (image_mono Ioo_subset_Icc_self)) (trace_closed g')
      (image_closure_subset_closure_image (P222.continuous_run _) (mem_image_of_mem _ h6))
  exact ends_of_frontier H'.ok hg' h5 ((frontier_inter_open T.isOpen T.region).subset ⟨hzf, hWO hzW⟩).1

end CriticalFK.P227
#print axioms CriticalFK.P227.leg_near
#print axioms CriticalFK.P227.exc_ends
