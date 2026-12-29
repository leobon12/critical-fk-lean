import CriticalFK.P210Local
import CriticalFK.P210Limit

/-! P210 (Lemma 6.5): close to the arc of a pocket there is only one cell, whose sign is the side
of the pocket. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

/-- The sure properties of the tree of curves. -/
structure Nice (z : Cvs) : Prop where
  thin : Thin z
  touch : ∀ n i, Touch (ty n i) (z n i)
  slim : ∀ n i, (ty n i).live → Slim (z n i)

variable {z : Cvs} {c : Curve} {p q : Pocket}

theorem Nice.fit (h : Nice z) {n : ℕ} {i : Idx n} (hl : (ty n i).live) : Fit (z n i) := h.thin.1 (n + 1) n (by omega) i hl

theorem Nice.cht (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) : Cht (cht z n i) := cht_ok (h.thin.1 n) hi

/-- Pockets with the same region agree. -/
theorem same_dom (hc : Good c) (hp : p.ofChord c) (hq : q.ofChord c) (h : p.dom = q.dom) :
    p.side = q.side ∧ p.first = q.first ∧ p.last = q.last := by
  refine ⟨?_, times_of_dom hc hp hq h⟩
  have h1 : p.chart (realPt p.side.sign) ∈ p.base := ⟨_, ⟨p.side.sign, by show 0 < p.side.sign * p.side.sign; rw [N6_6.sign_mul_self]; exact one_pos, rfl⟩, rfl⟩
  obtain ⟨x, hx, e⟩ := hp.2.2.2.2.2.1 h1
  have h2 := N6_6Region.base_closure hp h1
  rw [h] at h2
  rcases N6_6Region.closed_cases hq h2 with h3 | h3 | ⟨t, -, e2⟩
  · obtain ⟨w, hw, e2⟩ := (N6_6Region.dom_in hq h3).1
    have h4 : w = (x : ℂ) := OnePoint.coe_injective (e2.trans e.symm)
    rw [h4] at hw
    exact absurd (show (0 : ℝ) < (x : ℂ).im from hw) (by simp)
  · obtain ⟨y, hy, e2⟩ := hq.2.2.2.2.2.1 h3
    have h4 : y = x := by exact_mod_cast OnePoint.coe_injective (e2.trans e.symm)
    rw [h4] at hy
    have h5 : 0 < p.side.sign * x := hx
    have h6 : 0 < q.side.sign * x := hy
    cases hs : p.side <;> cases ht : q.side <;> rw [hs] at h5 <;> rw [ht] at h6 <;> simp only [Side.sign] at h5 h6 <;> first | rfl | (exfalso; linarith)
  · exact (disjoint_left.1 hp.2.2.2.2.2.2.1 h1 (e2 ▸ N9_8.run_mem_trace c t)).elim

/-- Every pocket belongs to a child. -/
theorem child_of {τ : Ty} (hl : τ.live) (hc : Good c) (hp : p.ofChord c) :
    ∃ m, val τ c m ∧ (poc c m).ofChord c ∧ (poc c m).dom = p.dom ∧ (poc c m).side = p.side ∧ (poc c m).first = p.first ∧ (poc c m).last = p.last ∧
      cty τ m = τ.ct p.side := by
  obtain ⟨n, hn, he⟩ := marked_rep hc ⟨p.dom, p, hp, rfl⟩
  have h1 := (all_rep_info (c := c) ⟨p.dom, p, hp, rfl⟩).2
  rw [he] at h1
  have h2 := same_dom hc (poc_of hc hn.1) hp h1
  refine ⟨n, by unfold val; rwa [ite_eq_left hl], poc_of hc hn.1, h1, h2.1, h2.2.1, h2.2.2, ?_⟩
  rw [cty, ← poc_side hc hn.1, h2.1]

/-- A pocket with the whole ray as base. -/
theorem whole_pocket {s : Side} (hc : Good c) (h : Disjoint c.realTrace s.ray) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 ∧ ∀ x ∈ s.ray, realPt x ∈ p.base := by
  have h1 : (s.sign : ℝ) ∈ s.ray := by show 0 < s.sign * s.sign; rw [N6_6.sign_mul_self]; exact one_pos
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (x := s.sign) fun hx => disjoint_left.1 h hx h1
  have hs : p.side = s := by
    obtain ⟨y, hy, e⟩ := hp.1.2.2.2.2.2.1 hp.2.1
    have h4 : y = s.sign := by exact_mod_cast OnePoint.coe_injective e
    have h5 : 0 < p.side.sign * s.sign := h4 ▸ hy
    revert h5
    cases p.side <;> cases s <;> simp [Side.sign]
  exact ⟨p, hp.1, hs, whole_base hc h hp.1 hs⟩

/-- An open image of the part of the closed half-plane in an open set. -/
theorem push_nbhd {G : SphereMap} (hG : Cht G) {U : Set Sph} (hU : IsOpen U) {w : Sph} (hw : w ∈ closure half) (hwU : w ∈ U) :
    ∃ N, IsOpen N ∧ G w ∈ N ∧ ∀ v ∈ closure half, G v ∈ N → v ∈ U := by
  refine ⟨(G '' (closure half \ U))ᶜ, ?_, ?_, fun v hv h => by_contra fun h' => h ⟨v, ⟨hv, h'⟩, rfl⟩⟩
  · exact ((isClosed_closure.sdiff hU).isCompact.image_of_continuousOn (hG.cont.mono sdiff_subset)).isClosed.isOpen_compl
  · rintro ⟨v, hv, e⟩
    exact hv.2 (hG.inj hv.1 hw e ▸ hwU)

theorem exch_opp {s : Side} {x : Sph} (h : x ∈ s.opp.physicalRay) : ∃ y ∈ s.ray, exchange (realPt y) = x := by
  have h1 := N6_5.exchange_physicalRay s
  rw [← h1] at h
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h
  exact ⟨y, hy, e⟩

/-- **Near the arc of a pocket there is one cell.** -/
theorem cell_near (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) (hp : p.ofChord (z n i)) :
    ∃ K ⊆ onSphere p.dom, (∃ m j, ok z m j ∧ ty m j = .cell p.side ∧ cht z n i '' K = cht z m j '' half) ∧
      ∀ t ∈ Ioo p.first p.last, ∃ N, IsOpen N ∧ (z n i).run t ∈ N ∧ N ∩ onSphere p.dom ⊆ K := by
  have hc := (h.fit hl).1
  obtain ⟨m, hm, hq, hd, hs, hf, hla, hty⟩ := child_of hl hc hp
  set q := poc (z n i) m with hqd
  have hG : Cht (q.chart ∘ exchange) := (Cht.pocket hq).comp .exch
  have e0 : cht z (n + 1) (i, m) = cht z n i ∘ (q.chart ∘ exchange) := by
    show cht z n i ∘ sch (ty n i) (z n i) m = _
    rw [sch, ite_eq_left hl]
  have hdom : (q.chart ∘ exchange) '' half = onSphere p.dom := by
    rw [← hG.pt_reg, Cht.reg_pocket hq, hd]; rfl
  have hok : ok z (n + 1) (i, m) := ⟨hi, hm⟩
  by_cases hcl : (ty (n + 1) (i, m)).live
  · have ht : ty (n + 1) (i, m) = .side p.side.opp := by
      have h1 : ty (n + 1) (i, m) = (ty n i).ct p.side := hty
      rw [h1] at hcl ⊢
      rcases hτ : ty n i with _ | s | s
      · rfl
      · rw [hτ] at hcl
        by_cases hps : p.side = s
        · show (if p.side = s then Ty.side s.opp else _) = _
          rw [ite_eq_left hps, hps]
        · exact absurd hcl (by show ¬ (if p.side = s then Ty.side s.opp else Ty.cell p.side).live; rw [ite_eq_right hps]; exact id)
      · rw [hτ] at hcl; exact absurd hcl id
    have hc' := (h.fit hcl).1
    have htch := h.touch (n + 1) (i, m)
    rw [ht] at htch
    have hmiss : Disjoint (z (n + 1) (i, m)).realTrace p.side.ray := by
      have := htch.1
      rwa [show p.side.opp.opp = p.side by cases p.side <;> rfl] at this
    obtain ⟨r, hr, hrs, -, -, hrb⟩ := whole_pocket hc' hmiss
    obtain ⟨m', hm', hq', hd', hs', -, -, hty'⟩ := child_of hcl hc' hr
    have e1 : cht z (n + 2) ((i, m), m') = cht z (n + 1) (i, m) ∘ ((poc (z (n + 1) (i, m)) m').chart ∘ exchange) := by
      show cht z (n + 1) (i, m) ∘ sch (ty (n + 1) (i, m)) (z (n + 1) (i, m)) m' = _
      rw [sch, ite_eq_left hcl]
    have hdom' : ((poc (z (n + 1) (i, m)) m').chart ∘ exchange) '' half = onSphere r.dom := by
      rw [← ((Cht.pocket hq').comp .exch).pt_reg, Cht.reg_pocket hq', hd']; rfl
    refine ⟨(q.chart ∘ exchange) '' onSphere r.dom, ?_, ⟨n + 2, ((i, m), m'), ⟨hok, hm'⟩, ?_, ?_⟩, fun t htt => ?_⟩
    · rw [← hdom]; exact image_mono fun w hw => (N6_6Region.dom_in hr hw).1
    · show cty (ty (n + 1) (i, m)) m' = _
      rw [hty', ht, hrs]
      show (if p.side = p.side.opp then Ty.side _ else Ty.cell p.side) = _
      rw [ite_eq_right (by cases p.side <;> simp [Side.opp])]
    · rw [e1, e0, ← image_comp, ← hdom', ← image_comp]
    · have h1 : (z n i).run t ∈ bank q.chart q.side.opp := by
        rw [hq.2.2.2.2.2.2.2.1, Pocket.arc, N15_1.openTrace_part' hc.1 hq.1 hq.2.1 hq.2.2.1, hf, hla]
        exact ⟨t, htt, rfl⟩
      obtain ⟨y, hy, e⟩ := h1
      rw [hs] at hy
      obtain ⟨x, hx, rfl⟩ := exch_opp hy
      have hxb := hrb x hx
      obtain ⟨U, hU, hxU, hsub⟩ := N6_6Region.half_near (N6_6Region.dom_region hr).1 (N6_6Region.dom_closed hr)
        (disjoint_left.1 hr.2.2.2.2.2.2.1 hxb) (N6_6Region.base_closure hr hxb) fun _ h => (N6_6Region.dom_in hr h).1
      obtain ⟨N, hN, hwN, hNU⟩ := push_nbhd hG hU (N9_8.realPt_mem_closure_half x) hxU
      refine ⟨N, hN, e ▸ hwN, ?_⟩
      rintro v ⟨hvN, hvd⟩
      rw [← hdom] at hvd
      obtain ⟨u, hu, rfl⟩ := hvd
      exact ⟨u, hsub ⟨hNU u (subset_closure hu) hvN, hu⟩, rfl⟩
  · refine ⟨onSphere p.dom, Subset.rfl, ⟨n + 1, (i, m), hok, ?_, ?_⟩, fun t _ => ⟨univ, isOpen_univ, mem_univ _, inter_subset_right⟩⟩
    · have h1 : ty (n + 1) (i, m) = (ty n i).ct p.side := hty
      rw [h1] at hcl ⊢
      rcases hτ : ty n i with _ | s | s
      · rw [hτ] at hcl; exact absurd trivial hcl
      · rw [hτ] at hcl
        show (if p.side = s then Ty.side s.opp else Ty.cell p.side) = _
        refine ite_eq_right fun hps => hcl ?_
        show (if p.side = s then Ty.side s.opp else Ty.cell p.side).live
        rw [ite_eq_left hps]; trivial
      · rw [hτ] at hl; exact absurd hl id
    · rw [e0, image_comp, hdom]

end CriticalFK.P210
