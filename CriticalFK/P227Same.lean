import CriticalFK.P227Local

/-! P227: two slots with the same codes have the same readings: local targets, common prefixes, order of the markers,
exterior targets, prefixes of the markers. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {S S' : SFan} {Q Q' : Set Sph} {A : List DirectedPortion} {W O : Set Sph} {V : Window}

/-- Two slots with the same picture and the same first code. -/
structure Pair (S S' : SFan) (Q Q' : Set Sph) (A : List DirectedPortion) (W : Set Sph) (V : Window) : Prop where
  l : One S Q A W (onSphere V)
  r : One S' Q' A W (onSphere V)
  t : Two S S' A (onSphere V)
  sub : W ⊆ onSphere V
  m : AllMatch S S' Q Q' V
  k : kap1 S Q A (onSphere V) = kap1 S' Q' A (onSphere V)

theorem Pair.link (H : Pair S S' Q Q' A W V) {y z : Sph} (hy : y ∈ S.Y) (hz : z ∈ S'.Y) : Linked A (S.P y) (S'.P z) :=
  linked_paths H.l H.r (fun _ ha => (kap1_spec H.k ha).1) hy hz

theorem Pair.start (H : Pair S S' Q Q' A W V) {y z : Sph} (hy : y ∈ S.Y) (hz : z ∈ S'.Y) :
    (S.P y).start = (S'.P z).start ∨ (S.P y).start ∉ onSphere V := by
  rw [H.l.ok.start y hy, H.r.ok.start z hz]; exact H.t.source.imp id And.left

theorem whole_duo (H : Pair S S' Q Q' A W V) {y z : Sph} (hy : y ∈ S.Y) (hz : z ∈ S'.Y) (hm : Matches S.R S'.R V (S.chart y) (S'.chart z) (S.P y) (S'.P z))
    {E : Prop} (hE : E → y = z) : Duo S.R S'.R (S.chart y) (S'.chart z) (onSphere V) E (S.P y) (S'.P z) := by
  have := duo_cut hm (H.l.ok.simple y hy) (H.r.ok.simple z hz) one_pos le_rfl one_pos le_rfl (E := E)
    fun h => Or.inl ⟨rfl, rfl, by rw [H.l.ok.finish y hy, H.r.ok.finish z hz]; exact hE h⟩
  rwa [N1_1.part_zero_one, N1_1.part_zero_one] at this

section local_
variable {K₂ K : Set Sph} {V₀ : Window}

/-- One common local target. -/
theorem Pair.read (H : Pair S S' Q Q' A W V) (h2 : K₂ ⊆ W) (hk : kap2 S Q A K₂ = kap2 S' Q' A K₂) (h0 : onSphere V₀ ⊆ onSphere V) {y : Sph}
    (hy : y ∈ S.Y) (hy' : y ∈ S'.Y) (hyK : y ∈ K₂) (hm : Matches S.R S'.R V (S.chart y) (S'.chart y) (S.P y) (S'.P y)) :
    anchoredReadout K V₀ S.R (S.chart y) A (S.P y) = anchoredReadout K V₀ S'.R (S'.chart y) A (S'.P y) :=
  duo_read (whole_duo H hy hy' hm (E := True) fun _ => rfl) (H.link hy hy') (local_alike H.l H.r h2 H.k hk hy hy' hyK) (H.start hy hy') K h0
    (Or.inl ⟨trivial, by rw [H.l.ok.finish y hy, H.r.ok.finish y hy']⟩)

/-- Two common local targets. -/
theorem Pair.joint (H : Pair S S' Q Q' A W V) (h2 : K₂ ⊆ W) (hk : kap2 S Q A K₂ = kap2 S' Q' A K₂) (h0 : onSphere V₀ ⊆ onSphere V) (hK : K ⊆ W) {y z : Sph}
    (hy : y ∈ S.Y) (hy' : y ∈ S'.Y) (hyK : y ∈ K₂) (hm : Matches S.R S'.R V (S.chart y) (S'.chart y) (S.P y) (S'.P y))
    (hz : z ∈ S.Y) (hz' : z ∈ S'.Y) (hzK : z ∈ K₂) (hmz : Matches S.R S'.R V (S.chart z) (S'.chart z) (S.P z) (S'.P z)) :
    anchoredReadout K V₀ S.R (S.chart y) A (commonPrefix (S.P y) (S.P z)) = anchoredReadout K V₀ S'.R (S'.chart y) A (commonPrefix (S'.P y) (S'.P z)) := by
  have stay : ∀ {S : SFan} {Q : Set Sph}, One S Q A W (onSphere V) → ∀ x ∈ S.Y, ∀ u v, Next A (S.P x) u v → (piece (S.P x) u v ∩ K).Nonempty → piece (S.P x) u v ⊆ onSphere V :=
    fun h x hx u v n hh => next_stays' (h.ok.simple x hx) (h.band x hx) n (hh.mono (inter_subset_inter_right _ hK))
  exact joint_read (whole_duo H hy hy' hm (E := True) fun _ => rfl) (whole_duo H hz hz' hmz (E := True) fun _ => rfl) (H.link hy hy') (H.link hz hz')
    (local_alike H.l H.r h2 H.k hk hy hy' hyK) (local_alike H.l H.r h2 H.k hk hz hz' hzK) trivial trivial (H.start hy hy')
    (by rw [H.l.ok.start y hy, H.l.ok.start z hz]) (by rw [H.r.ok.start y hy', H.r.ok.start z hz']) (H.l.ok.meet y hy z hz) (H.r.ok.meet y hy' z hz')
    (H.l.ok.pre y hy z hz) (H.r.ok.pre y hy' z hz') (frontier_inter_open H.t.isOpen H.t.region) K h0 (stay H.l y hy) (stay H.l z hz) (stay H.r y hy') (stay H.r z hz')

theorem uses_mem {P a : Curve} (h : UsesAnchor P a) : markerPoint a ∈ P.trace := by
  obtain ⟨s, t, h0, h1, h2, rfl⟩ := h
  have := N15_1.trace_part P h0 h1.le h2
  have hm : markerPoint (P.part s t) ∈ (P.part s t).trace := image_mono Ioo_subset_Icc_self (marker_open _)
  rw [this] at hm
  obtain ⟨r, hr, e⟩ := hm
  exact ⟨r, ⟨h0.trans hr.1, hr.2.trans h2⟩, e⟩


/-- A simple path does not run through a marker in both directions. -/
theorem not_both {P a : Curve} (hP : P.Simple) (ha : a.Simple) (h : UsesAnchor P a) (h' : UsesAnchor P a.rev) : False := by
  obtain ⟨s, t, h0, h1, h2, e⟩ := h
  obtain ⟨s', t', h0', h1', h2', e'⟩ := h'
  have a1 : P.run s = a.start := by rw [← e, N31_6.start_part]
  have a2 : P.run t = a.finish := by rw [← e, N31_6.finish_part]
  have a3 : P.run s' = a.finish := by rw [← N31_6.start_rev a, ← e', N31_6.start_part]
  have a4 : P.run t' = a.start := by rw [← N31_6.finish_rev a, ← e', N31_6.finish_part]
  have b1 := hP ⟨h0, h1.le.trans h2⟩ ⟨h0'.trans h1'.le, h2'⟩ (a1.trans a4.symm)
  have b2 := hP ⟨h0.trans h1.le, h2⟩ ⟨h0', h1'.le.trans h2'⟩ (a2.trans a3.symm)
  linarith

theorem uses_fwd (H : One S Q A W O) {a : Curve} (ha : a ∈ A) {y : Sph} (hy : y ∈ S.Y) :
    UsesAnchor (S.P y) a ↔ markerPoint a ∈ (S.P y).trace ∧ Fwd S a := by
  refine ⟨fun hh => ⟨uses_mem hh, ?_⟩, fun hh => hh.2 y hy hh.1⟩
  obtain ⟨has, h1⟩ := H.clean a ha
  obtain ⟨-, b, hb, hb'⟩ := h1 y hy (uses_mem hh)
  rcases hb with rfl | rfl
  · exact hb'
  · exact (not_both (H.ok.simple y hy) has hh (hb' y hy (uses_mem hh))).elim

/-- The markers of a common local target and their order. -/
theorem Pair.order (H : Pair S S' Q Q' A W V) (h2 : K₂ ⊆ W) (hk : kap2 S Q A K₂ = kap2 S' Q' A K₂) {y : Sph}
    (hy : y ∈ S.Y) (hy' : y ∈ S'.Y) (hyK : y ∈ K₂) :
    (∀ a ∈ A, UsesAnchor (S.P y) a ↔ UsesAnchor (S'.P y) a) ∧
      ∀ a ∈ A, ∀ b ∈ A, UsesAnchor (S.P y) a → UsesAnchor (S.P y) b →
        ((S.P y).firstTime {markerPoint a} ≤ (S.P y).firstTime {markerPoint b} ↔ (S'.P y).firstTime {markerPoint a} ≤ (S'.P y).firstTime {markerPoint b}) := by
  have al := local_alike H.l H.r h2 H.k hk hy hy' hyK
  refine ⟨fun a ha => ?_, fun a ha b hb ua ub => al.order (Tok.mk a) (mk_mem ha (uses_mem ua)) (Tok.mk b) (mk_mem hb (uses_mem ub))⟩
  rw [uses_fwd H.l ha hy, uses_fwd H.r ha hy', al.marks a ha, (kap1_spec H.k ha).1]

end local_

/-! ### Exterior targets -/

def kap3 (S : SFan) (Q : Set Sph) (A : List DirectedPortion) (O : Set Sph) (V₀ : Window) : Set (LCode A) :=
  {c | ∃ q ∈ Q, q ∉ onSphere V₀ ∧ c = lcode A S.R (S.chart q) O (S.P q)}

def exteriorSet (S : SFan) (Q : Set Sph) (A : List DirectedPortion) (K : Set Sph) (V₀ : Window) : Set (List (DirectedRecord Sph)) :=
  {r | ∃ q ∈ Q, q ∉ onSphere V₀ ∧ r = anchoredReadout K V₀ S.R (S.chart q) A (S.P q)}

theorem exterior_sub (H : Pair S S' Q Q' A W V) {V₀ : Window} (h0 : onSphere V₀ ⊆ onSphere V) (K : Set Sph)
    (h : kap3 S Q A (onSphere V) V₀ ⊆ kap3 S' Q' A (onSphere V) V₀) : exteriorSet S Q A K V₀ ⊆ exteriorSet S' Q' A K V₀ := by
  rintro r ⟨q, hq, hqV, rfl⟩
  obtain ⟨q', hq', hqV', e⟩ := h ⟨q, hq, hqV, rfl⟩
  refine ⟨q', hq', hqV', ?_⟩
  have hy := H.l.sub hq
  have hy' := H.r.sub hq'
  exact duo_read (whole_duo H hy hy' (H.m q hq q' hq') (E := False) False.elim) (H.link hy hy') (code_alike e) (H.start hy hy') K h0
    (Or.inr (by rw [H.l.ok.finish q hy, H.r.ok.finish q' hy']; exact ⟨hqV, hqV'⟩))

theorem kap1_symm_match (H : Pair S S' Q Q' A W V) (h : AllMatch S' S Q' Q V) : Pair S' S Q' Q A W V where
  l := H.r
  r := H.l
  t := ⟨H.t.isOpen, H.t.region.symm, H.t.layer.symm, H.t.source.imp Eq.symm fun h => ⟨h.2, h.1⟩⟩
  sub := H.sub
  m := h
  k := H.k.symm

/-! ### The prefixes of the markers -/

theorem through_time {P a : Curve} (hP : P.Simple) (h : UsesAnchor P a) : ∃ t, 0 < t ∧ t ≤ 1 ∧ P.through {a.finish} = P.part 0 t ∧ ∃ s, 0 ≤ s ∧ s < t ∧ P.part s t = a := by
  obtain ⟨s, t, h0, h1, h2, e⟩ := h
  refine ⟨t, h0.trans_lt h1, h2, ?_, s, h0, h1, e⟩
  have : P.run t = a.finish := by rw [← e, N31_6.finish_part]
  unfold Curve.through
  rw [← this, P222.firstTime_run hP ⟨h0.trans h1.le, h2⟩]

def Used (S : SFan) (Q : Set Sph) (a : Curve) : Prop := ∃ q ∈ Q, UsesAnchor (S.P q) a

def kap4 (S : SFan) (Q : Set Sph) (pick : Curve → Sph) (A : List DirectedPortion) (O : Set Sph) : Anc A → Prop × LCode A := fun a =>
  (Used S Q a, lcode A S.R (S.chart (pick a)) O ((S.P (pick a)).through {a.1.finish}))

def Picks (S : SFan) (Q : Set Sph) (A : List DirectedPortion) (pick : Curve → Sph) : Prop :=
  ∀ a ∈ A, Used S Q a → pick a ∈ Q ∧ UsesAnchor (S.P (pick a)) a

theorem cut_pre {P P' : Curve} (hP : P.Simple) (hP' : P'.Simple) (h : ∃ c : Curve, c.Nontrivial ∧ c.Prefix P ∧ c.Prefix P') {t t' : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (h0' : 0 < t') (h1' : t' ≤ 1) : ∃ c : Curve, c.Nontrivial ∧ c.Prefix (P.part 0 t) ∧ c.Prefix (P'.part 0 t') := by
  obtain ⟨c, hc, ⟨r, hr, e⟩, r', hr', e'⟩ := h
  have r0 := prefix_pos hr e hc
  have r0' := prefix_pos hr' e' hc
  obtain ⟨s, hs, s', hs', s1, s1', e2⟩ := GermOut.small hP hP' le_rfl le_rfl ⟨r, r', r0, hr.2, r0', hr'.2, e.trans e'.symm⟩ h0 h0'
  refine ⟨P.part 0 s, nontrivial_part hP le_rfl hs.1 s1, prefix_sub ⟨hs.1.le, s1⟩ ⟨h0.le, h1⟩ hs.2 h0, ?_⟩
  rw [e2]
  exact prefix_sub ⟨hs'.1.le, s1'⟩ ⟨h0'.le, h1'⟩ hs'.2 h0'

theorem cut_meets {P P' : Curve} (h : Meets P P') {t t' : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (h0' : 0 < t') (h1' : t' ≤ 1) : Meets (P.part 0 t) (P'.part 0 t') := by
  intro r hr q hq e
  have I : t ∈ unitInterval := ⟨h0.le, h1⟩
  have I' : t' ∈ unitInterval := ⟨h0'.le, h1'⟩
  rw [N1_1.part_run P I hr, N1_1.part_run P' I' hq] at e
  rw [cut_part P I ⟨le_rfl, zero_le_one⟩ hr, cut_part P' I' ⟨le_rfl, zero_le_one⟩ hq, mul_zero, mul_zero]
  exact h _ ⟨mul_nonneg h0.le hr.1, by nlinarith [hr.1, hr.2]⟩ _ ⟨mul_nonneg h0'.le hq.1, by nlinarith [hq.1, hq.2]⟩ e

theorem Pair.anchor (H : Pair S S' Q Q' A W V) {V₀ : Window} {K : Set Sph} (h0 : onSphere V₀ ⊆ onSphere V) (hK : K ⊆ W) {pick pick' : Curve → Sph}
    (hp : Picks S Q A pick) (hp' : Picks S' Q' A pick') (hk : kap4 S Q pick A (onSphere V) = kap4 S' Q' pick' A (onSphere V)) {a b : Curve} (ha : a ∈ A) (hb : b ∈ A)
    (ua : Used S Q a) (ub : Used S Q b) :
    anchoredReadout K V₀ S.R (S.chart (pick a)) A (commonPrefix ((S.P (pick a)).through {a.finish}) ((S.P (pick b)).through {b.finish})) =
      anchoredReadout K V₀ S'.R (S'.chart (pick' a)) A (commonPrefix ((S'.P (pick' a)).through {a.finish}) ((S'.P (pick' b)).through {b.finish})) := by
  have one : ∀ {a : Curve}, a ∈ A → Used S Q a → ∃ t t', 0 < t ∧ t ≤ 1 ∧ 0 < t' ∧ t' ≤ 1 ∧ pick a ∈ S.Y ∧ pick' a ∈ S'.Y ∧
      (S.P (pick a)).through {a.finish} = (S.P (pick a)).part 0 t ∧ (S'.P (pick' a)).through {a.finish} = (S'.P (pick' a)).part 0 t' ∧
      Duo S.R S'.R (S.chart (pick a)) (S'.chart (pick' a)) (onSphere V) True ((S.P (pick a)).part 0 t) ((S'.P (pick' a)).part 0 t') ∧
      Linked A ((S.P (pick a)).part 0 t) ((S'.P (pick' a)).part 0 t') ∧
      Alike A S.R S'.R (S.chart (pick a)) (S'.chart (pick' a)) (onSphere V) ((S.P (pick a)).part 0 t) ((S'.P (pick' a)).part 0 t') := by
    intro a ha ua
    have e := congrFun hk ⟨a, ha⟩
    have ua' : Used S' Q' a := (iff_of_eq (congrArg Prod.fst e)).1 ua
    obtain ⟨h1, h2⟩ := hp a ha ua
    obtain ⟨h1', h2'⟩ := hp' a ha ua'
    have hy := H.l.sub h1
    have hy' := H.r.sub h1'
    obtain ⟨t, t0, t1, et, s, s0, st, es⟩ := through_time (H.l.ok.simple _ hy) h2
    obtain ⟨t', t0', t1', et', s', s0', st', es'⟩ := through_time (H.r.ok.simple _ hy') h2'
    refine ⟨t, t', t0, t1, t0', t1', hy, hy', et, et',
      duo_cut (H.m _ h1 _ h1') (H.l.ok.simple _ hy) (H.r.ok.simple _ hy') t0 t1 t0' t1' fun _ => Or.inr ⟨s, s', s0, st, s0', st', es.trans es'.symm⟩,
      linked_cut (H.l.ok.simple _ hy) (H.r.ok.simple _ hy') (H.link hy hy') t0 t1 t0' t1', ?_⟩
    rw [← et, ← et']
    exact code_alike (congrArg Prod.snd e)
  obtain ⟨t, t', t0, t1, t0', t1', y, y', e, e', D, L, al⟩ := one ha ua
  obtain ⟨r, r', r0, r1, r0', r1', z, z', i, i', D2, L2, al2⟩ := one hb ub
  rw [e, e', i, i']
  have st : ∀ (P : Curve) (t : ℝ), (P.part 0 t).start = P.start := fun P t => by rw [N31_6.start_part]; rfl
  have stay : ∀ {S : SFan} {Q : Set Sph}, One S Q A W (onSphere V) → ∀ x ∈ S.Y, ∀ t, 0 < t → t ≤ 1 → ∀ u v, Next A ((S.P x).part 0 t) u v →
      (piece ((S.P x).part 0 t) u v ∩ K).Nonempty → piece ((S.P x).part 0 t) u v ⊆ onSphere V :=
    fun h x hx t t0 t1 u v n hh => next_stays (h.ok.simple x hx) (h.band x hx) t0 t1 n (hh.mono (inter_subset_inter_right _ hK))
  exact joint_read D D2 L L2 al al2 trivial trivial (by rw [st, st]; exact H.start y y') (by rw [st, st, H.l.ok.start _ y, H.l.ok.start _ z])
    (by rw [st, st, H.r.ok.start _ y', H.r.ok.start _ z']) (cut_meets (H.l.ok.meet _ y _ z) t0 t1 r0 r1) (cut_meets (H.r.ok.meet _ y' _ z') t0' t1' r0' r1')
    (cut_pre (H.l.ok.simple _ y) (H.l.ok.simple _ z) (H.l.ok.pre _ y _ z) t0 t1 r0 r1)
    (cut_pre (H.r.ok.simple _ y') (H.r.ok.simple _ z') (H.r.ok.pre _ y' _ z') t0' t1' r0' r1') (frontier_inter_open H.t.isOpen H.t.region) K h0
    (stay H.l _ y t t0 t1) (stay H.l _ z r r0 r1) (stay H.r _ y' t' t0' t1') (stay H.r _ z' r' r0' r1')

end CriticalFK.P227
#print axioms CriticalFK.P227.Pair.read
#print axioms CriticalFK.P227.Pair.joint
#print axioms CriticalFK.P227.Pair.order
#print axioms CriticalFK.P227.exterior_sub
#print axioms CriticalFK.P227.Pair.anchor
