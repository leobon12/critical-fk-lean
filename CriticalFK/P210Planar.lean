import CriticalFK.P210Branch

/-! P210 (Lemma 6.5): two branches from the same source. Where one of them leaves the other, it goes
into the pocket with its own target in the base. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y y' : Sph} {P Q : ℝ → Sph} {s : Side} {a b : ℝ} {D : Set Sph}

theorem Br.x_cl (h : Br Ω K V g x y P) : x ∈ closure Ω := h.start ▸ h.mem 0

theorem Br.ne_x (h : Br Ω K V g x y P) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : P t ≠ x := fun e =>
  h0.ne' (h.inj ⟨h0.le, h1⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.start.symm))

theorem pair_cases {A B C E : Sph} (h : ({A, B} : Set Sph) = {C, E}) (hne : C ≠ E) : (A = C ∧ B = E) ∨ (A = E ∧ B = C) := by
  have h1 : A ∈ ({C, E} : Set Sph) := h ▸ Or.inl rfl
  have h3 : C ∈ ({A, B} : Set Sph) := h ▸ Or.inl rfl
  have h4 : E ∈ ({A, B} : Set Sph) := h ▸ Or.inr rfl
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h3 h4
  rcases h1 with e | e
  · rcases h4 with e' | e'
    · exact absurd (e.symm.trans e'.symm) hne
    · exact Or.inl ⟨e, e'.symm⟩
  · rcases h3 with e' | e'
    · exact absurd (e'.trans e) hne
    · exact Or.inr ⟨e, e'.symm⟩

theorem miss_of (hQ : Br Ω K V g x y' Q) {S : Set Sph} (h : ∀ u ∈ S, u ∉ Q '' Icc 0 1) (t : ℝ) : Q t ∉ S := fun hs => by
  obtain ⟨u, hu, e⟩ := hQ.proj t
  exact h _ hs ⟨u, hu, e⟩

/-- Off the other branch: the last common time, and the pocket. -/
theorem gap_left (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hn : P w ∉ Q '' Icc 0 1) :
    ∃ r, 0 ≤ r ∧ r < w ∧ P r ∈ Q '' Icc 0 1 ∧ (∀ u ∈ Ioc r w, P u ∉ Q '' Icc 0 1) ∧
      ∃ s a b D, Pkt Ω K V g x y' Q s a b D ∧ P '' Ioc r w ⊆ D ∪ Bas Ω g x s (Q a) (Q b) ∧ (P r = Q a ∨ P r = Q b) := by
  have hcl : IsClosed {u : ℝ | P u ∈ Q '' Icc 0 1} := (isCompact_Icc.image hQ.cont).isClosed.preimage hP.cont
  obtain ⟨r, ⟨⟨hr, hrQ⟩, hrM⟩⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := w)).inter_right hcl).exists_isGreatest
    ⟨0, ⟨le_rfl, hw.1⟩, 0, ⟨le_rfl, zero_le_one⟩, hQ.start.trans hP.start.symm⟩
  have hrw : r < w := lt_of_le_of_ne hr.2 fun e => hn (e ▸ hrQ)
  have hoff : ∀ u ∈ Ioc r w, P u ∉ Q '' Icc 0 1 := fun u hu h => absurd (hrM ⟨⟨hr.1.trans hu.1.le, hu.2⟩, h⟩) (not_le.2 hu.1)
  obtain ⟨s, a, b, D, hD, hS⟩ := hQ.loc _ (isPreconnected_Ioc.image _ hP.cont.continuousOn) ((nonempty_Ioc.2 hrw).image _)
    (by rintro _ ⟨u, -, rfl⟩; exact hP.mem u) (miss_of hQ (by rintro _ ⟨u, hu, rfl⟩; exact hoff u hu))
  refine ⟨r, hr.1, hrw, hrQ, hoff, s, a, b, D, hD, hS, ?_⟩
  obtain ⟨q, -, e⟩ := hrQ
  rw [← e]
  refine hD.back hS (hP.path_off _) ?_
  rw [e]
  exact image_closure_subset_closure_image hP.cont (mem_image_of_mem _ (by rw [closure_Ioc hrw.ne]; exact ⟨le_rfl, hrw.le⟩))

/-- An inner gap, with its pocket. -/
structure Gap (Ω K : Set Sph) (V g : Sph → ℝ) (x y' : Sph) (P Q : ℝ → Sph) (r t : ℝ) (s : Side) (a b : ℝ) (D : Set Sph) : Prop where
  pos : 0 ≤ r
  lt : r < t
  le : t ≤ 1
  left : P r ∈ Q '' Icc 0 1
  right : P t ∈ Q '' Icc 0 1
  off : ∀ u ∈ Ioo r t, P u ∉ Q '' Icc 0 1
  pkt : Pkt Ω K V g x y' Q s a b D
  sub : P '' Ioo r t ⊆ D ∪ Bas Ω g x s (Q a) (Q b)
  ends : (P r = Q a ∧ P t = Q b) ∨ (P r = Q b ∧ P t = Q a)

theorem gap_inner (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) {w w' : ℝ} (hw : 0 ≤ w) (hww : w < w') (hw' : w' ≤ 1) (hn : P w ∉ Q '' Icc 0 1)
    (hn' : P w' ∈ Q '' Icc 0 1) : ∃ r t s a b D, Gap Ω K V g x y' P Q r t s a b D ∧ r < w ∧ w < t ∧ t ≤ w' := by
  have hcl : IsClosed {u : ℝ | P u ∈ Q '' Icc 0 1} := (isCompact_Icc.image hQ.cont).isClosed.preimage hP.cont
  obtain ⟨t, ⟨⟨ht, htQ⟩, htM⟩⟩ := ((isCompact_Icc (a := w) (b := w')).inter_right hcl).exists_isLeast ⟨w', ⟨hww.le, le_rfl⟩, hn'⟩
  have hwt : w < t := lt_of_le_of_ne ht.1 fun e => hn (e ▸ htQ)
  obtain ⟨r, r0, r1, r2, r3, -⟩ := gap_left hP hQ ⟨hw, hww.le.trans hw'⟩ hn
  have hrt := r1.trans hwt
  have hoff : ∀ u ∈ Ioo r t, P u ∉ Q '' Icc 0 1 := fun u hu => by
    rcases le_total u w with h | h
    · exact r3 u ⟨hu.1, h⟩
    · exact fun h' => absurd (htM ⟨⟨h, hu.2.le.trans ht.2⟩, h'⟩) (not_le.2 hu.2)
  obtain ⟨s, a, b, D, hD, hS⟩ := hQ.loc _ (ioo_conn hP.cont) ((nonempty_Ioo.2 hrt).image _)
    (by rintro _ ⟨u, -, rfl⟩; exact hP.mem u) (miss_of hQ (by rintro _ ⟨u, hu, rfl⟩; exact hoff u hu))
  have key : ∀ u ∈ Icc r t, P u ∈ Q '' Icc 0 1 → P u = Q a ∨ P u = Q b := by
    rintro u hu ⟨q, -, e⟩
    rw [← e]
    refine hD.back hS (hP.path_off _) ?_
    rw [e, ioo_closure hP.cont hrt]; exact ⟨u, hu, rfl⟩
  have hne : P r ≠ P t := fun e => hrt.ne (hP.inj ⟨r0, hrt.le.trans (ht.2.trans hw')⟩ ⟨hw.trans hwt.le, ht.2.trans hw'⟩ e)
  refine ⟨r, t, s, a, b, D, ⟨r0, hrt, ht.2.trans hw', r2, htQ, hoff, hD, hS, ?_⟩, r1, hwt, ht.2⟩
  rcases key r ⟨le_rfl, hrt.le⟩ r2 with e | e <;> rcases key t ⟨hrt.le, le_rfl⟩ htQ with e' | e'
  · exact absurd (e.trans e'.symm) hne
  · exact Or.inl ⟨e, e'⟩
  · exact Or.inr ⟨e, e'⟩
  · exact absurd (e.trans e'.symm) hne

/-- Two pockets over the same base with crossed arcs would fill the domain. -/
theorem no_nest (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) {r t : ℝ} (h : Gap Ω K V g x y' P Q r t s a b D) (hy : ∀ u ∈ Icc (0 : ℝ) 1, Q u ≠ y)
    (he : Exc Ω Q a b) : False := by
  have hD := h.pkt
  have h0 : Q '' Ioo a b ⊆ Ω := by rintro _ ⟨r, hr, rfl⟩; exact he.inside r hr
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨h.pos, h.lt.le.trans h.le⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨h.pos.trans h.lt.le, h.le⟩
  have hoffP : ∀ u, P u ∉ Q '' Ioo a b := by
    rintro u ⟨q, hq, e⟩
    obtain ⟨u', hu', e'⟩ := hP.proj u
    obtain ⟨v, w, hvw, huv, h4, h5⟩ := share hP hQ he hq hu' (e'.trans e.symm)
    have h6 : ({P v, P w} : Set Sph) = {P r, P t} := by
      rw [h5]; rcases h.ends with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, pair_comm]
    have hvI := hvw.icc ⟨le_rfl, hvw.lt.le⟩
    have hwI := hvw.icc ⟨hvw.lt.le, le_rfl⟩
    have h7 : v = r ∧ w = t := by
      rcases pair_cases h6 (fun e => h.lt.ne (hP.inj hrI htI e)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨hP.inj hvI hrI e1, hP.inj hwI htI e2⟩
      · have e3 := hP.inj hvI htI e1
        have e4 := hP.inj hwI hrI e2
        have := hvw.lt; have := h.lt; linarith
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 hvw.lt
    have h8 : P m ∈ Q '' Ioo a b := h4 ▸ mem_image_of_mem _ hm
    exact h.off m (h7.1 ▸ h7.2 ▸ hm) (image_mono (fun u hu => he.ioo hu) h8)
  obtain ⟨τ, a', b', D', hD', hS'⟩ := hP.loc _ (ioo_conn hQ.cont) ((nonempty_Ioo.2 he.lt).image _) (h0.trans subset_closure) hoffP
  have hSD : Q '' Ioo a b ⊆ D' := fun w hw => (hS' hw).resolve_right fun h => h.2.1 (h0 hw)
  have hK := hQ.path_off (Ioo a b)
  have key : ∀ u, P u ∈ ({Q a, Q b} : Set Sph) → P u = P a' ∨ P u = P b' := fun u hu => by
    rw [← he.ends hQ.cont] at hu
    exact hD'.back hS' hK hu.1
  have hrs : P r ∈ ({Q a, Q b} : Set Sph) ∧ P t ∈ ({Q a, Q b} : Set Sph) := by
    rcases h.ends with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨Or.inl e1, Or.inr e2⟩
    · exact ⟨Or.inr e1, Or.inl e2⟩
  have ha' := hD'.icc (t := a') ⟨le_rfl, hD'.lt.le⟩
  have hb' := hD'.icc (t := b') ⟨hD'.lt.le, le_rfl⟩
  have e1 : r = a' := (key r hrs.1).elim (hP.inj hrI ha') fun e => by
    have e3 := hP.inj hrI hb' e
    rcases key t hrs.2 with e4 | e4
    · have := hP.inj htI ha' e4; have := h.lt; have := hD'.lt; linarith
    · have := hP.inj htI hb' e4; have := h.lt; linarith
  have e2 : t = b' := (key t hrs.2).elim (fun e => by have := hP.inj htI ha' e; have := h.lt; linarith) (hP.inj htI hb')
  subst e1 e2
  have hin : ∀ u ∈ Ioo r t, P u ∈ D := fun u hu => (h.sub ⟨u, hu, rfl⟩).resolve_right fun hB => by
    refine hD'.misB u ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
    have h1 := hB.2.2.2
    have h2 := hD'.sab
    rcases h.ends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h2 ⊢ <;> cases s <;> cases τ <;> simp only [Side.sign] at h1 h2 ⊢ <;>
      constructor <;> linarith [h1.1, h1.2]
  have hall : Ω ⊆ D ∪ D' := by
    refine conn_sub hP.con (fun w hw => ⟨D ∪ D', hD.opn.union hD'.opn, hw.2, inter_subset_left⟩) (fun w hw hcl => ?_) ?_
    · rw [closure_union] at hcl
      rcases hcl with hcl | hcl
      · rcases hD.cl hcl with (h1 | h1) | ⟨u, hu, rfl⟩
        · exact Or.inl h1
        · exact absurd hw h1.2.1
        · exact Or.inr (hSD ⟨u, he.inner hu hw, rfl⟩)
      · rcases hD'.cl hcl with (h1 | h1) | ⟨u, hu, rfl⟩
        · exact Or.inr h1
        · exact absurd hw h1.2.1
        · refine Or.inl (hin u ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩)
          · rw [← e] at hw; exact hD'.ca hw
          · rw [e] at hw; exact hD'.cb hw
    · obtain ⟨w, hw⟩ := hD.con.nonempty
      exact ⟨w, hD.sub hw, Or.inl hw⟩
  have hx := closure_mono hall hP.x_cl
  rw [closure_union] at hx
  rcases hx with hx | hx
  · rcases hD.cl hx with (h1 | h1) | ⟨u, hu, e⟩
    · exact hP.x_off (hD.sub h1)
    · exact h1.2.2.1 rfl
    · exact hQ.ne_x (hD.lo.trans_le hu.1) (hD.icc hu).2 e
  · rcases hD'.cl hx with (h1 | h1) | ⟨u, hu, e⟩
    · exact hP.x_off (hD'.sub h1)
    · exact h1.2.2.1 rfl
    · exact hP.ne_x (hD'.lo.trans_le hu.1) (hD'.icc hu).2 e

end CriticalFK.P210
