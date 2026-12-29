import CriticalFK.P210Conn
import IGBlueprint.Lib.N5_4

/-! P210 (Lemma 6.5): the excursions of a curve from the boundary; a node curve touches only the part
of the rim of its piece which lies in the real line. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {z : Cvs} {c : Curve} {p : Pocket}

/-- An excursion: the times between two visits of the complement of `Ω`. -/
structure Exc (Ω : Set Sph) (P : ℝ → Sph) (a b : ℝ) : Prop where
  pos : 0 ≤ a
  lt : a < b
  le : b ≤ 1
  left : P a ∉ Ω
  right : P b ∉ Ω
  inside : ∀ t ∈ Ioo a b, P t ∈ Ω

theorem half_open : IsOpen half := OnePoint.isOpenMap_coe _ hWin.isOpen

theorem zero_off : pt 0 ∉ half := by
  rintro ⟨v, hv, e⟩
  have h1 : (0 : ℝ) < v.im := hv
  rw [OnePoint.coe_injective e] at h1; simp at h1

theorem pole_off : pole ∉ half := by
  rintro ⟨v, hv, e⟩
  exact OnePoint.coe_ne_infty v e

variable {Ω : Set Sph} {P : ℝ → Sph}

/-- Every inner point lies in an excursion. -/
theorem exists_exc (hΩ : IsOpen Ω) (hP : Continuous P) (h0 : P 0 ∉ Ω) (h1 : P 1 ∉ Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hin : P t ∈ Ω) :
    ∃ a b, Exc Ω P a b ∧ t ∈ Ioo a b := by
  have hcl : IsClosed {u : ℝ | P u ∉ Ω} := hΩ.isClosed_compl.preimage hP
  obtain ⟨a, ⟨⟨ha, hat⟩, haM⟩⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t)).inter_right hcl).exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  obtain ⟨b, ⟨⟨hb, hbt⟩, hbM⟩⟩ := ((isCompact_Icc (a := t) (b := (1 : ℝ))).inter_right hcl).exists_isLeast ⟨1, ⟨ht.2, le_rfl⟩, h1⟩
  have h1 : a < t := lt_of_le_of_ne ha.2 fun e => hat (by rw [e]; exact hin)
  have h2 : t < b := lt_of_le_of_ne hb.1 fun e => hbt (by rw [← e]; exact hin)
  refine ⟨a, b, ⟨ha.1, h1.trans h2, hb.2, hat, hbt, fun u hu => by_contra fun h => ?_⟩, h1, h2⟩
  rcases le_total u t with h3 | h3
  · exact absurd (haM ⟨⟨ha.1.trans hu.1.le, h3⟩, h⟩) (not_le.2 hu.1)
  · exact absurd (hbM ⟨⟨h3, hu.2.le.trans hb.2⟩, h⟩) (not_le.2 hu.2)

theorem Exc.eq {a b a' b' t : ℝ} (h : Exc Ω P a b) (h' : Exc Ω P a' b') (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a' b') : a = a' ∧ b = b' := by
  refine ⟨le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_), le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_)⟩
  · exact h.left (h'.inside a ⟨h1, ht.1.trans ht'.2⟩)
  · exact h'.left (h.inside a' ⟨h1, ht'.1.trans ht.2⟩)
  · exact h'.right (h.inside b' ⟨ht.1.trans ht'.2, h1⟩)
  · exact h.right (h'.inside b ⟨ht'.1.trans ht.2, h1⟩)

/-- The run on a closed set of times away from a time keeps away from the point. -/
theorem avoid_nbhd (hP : Continuous P) (hi : InjOn P (Icc 0 1)) {J : Set ℝ} (hJ : IsClosed J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htJ : t ∉ J) :
    ∃ N, IsOpen N ∧ P t ∈ N ∧ ∀ u ∈ Icc (0 : ℝ) 1, P u ∈ N → u ∉ J := by
  refine ⟨(P '' (Icc 0 1 ∩ J))ᶜ, ((isCompact_Icc.inter_right hJ).image hP).isClosed.isOpen_compl, ?_,
    fun u hu h hj => h ⟨u, ⟨hu, hj⟩, rfl⟩⟩
  rintro ⟨u, ⟨hu, hj⟩, e⟩
  exact htJ (hi hu ht e ▸ hj)

theorem Exc.icc {a b t : ℝ} (h : Exc Ω P a b) (ht : t ∈ Icc a b) : t ∈ Icc (0 : ℝ) 1 := ⟨h.pos.trans ht.1, ht.2.trans h.le⟩

theorem Exc.ioo {a b t : ℝ} (h : Exc Ω P a b) (ht : t ∈ Ioo a b) : t ∈ Icc (0 : ℝ) 1 := h.icc (Ioo_subset_Icc_self ht)

/-- A time of the closed excursion with an inner point is an inner time. -/
theorem Exc.inner {a b t : ℝ} (h : Exc Ω P a b) (ht : t ∈ Icc a b) (hin : P t ∈ Ω) : t ∈ Ioo a b :=
  ⟨lt_of_le_of_ne ht.1 fun e => h.left (e ▸ hin), lt_of_le_of_ne ht.2 fun e => h.right (e ▸ hin)⟩

theorem ioo_conn (hP : Continuous P) {a b : ℝ} : IsPreconnected (P '' Ioo a b) := isPreconnected_Ioo.image _ hP.continuousOn

theorem ioo_closure (hP : Continuous P) {a b : ℝ} (h : a < b) : closure (P '' Ioo a b) = P '' Icc a b := by
  refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hP).isClosed) ?_
  rw [← closure_Ioo h.ne]
  exact image_closure_subset_closure_image hP

/-- A connected set of inner points of the curve lies in one excursion. -/
theorem Exc.sub (hP : Continuous P) (hi : InjOn P (Icc 0 1)) {a b : ℝ} (h : Exc Ω P a b) {S : Set Sph} (hS : IsPreconnected S) (hSh : S ⊆ Ω)
    (hSt : S ⊆ P '' Icc 0 1) (hn : (S ∩ P '' Ioo a b).Nonempty) : S ⊆ P '' Ioo a b := by
  refine conn_sub hS ?_ (fun w hw hcl => ?_) hn
  · rintro _ ⟨hw, t, ht, rfl⟩
    obtain ⟨N, hN, h1, h2⟩ := avoid_nbhd hP hi (isOpen_Ioo (a := a) (b := b)).isClosed_compl (h.ioo ht) (not_not.2 ht)
    refine ⟨N, hN, h1, fun u hu => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hSt hu.2
    exact ⟨s, not_not.1 (h2 s hs hu.1), rfl⟩
  · rw [ioo_closure hP h.lt] at hcl
    obtain ⟨t, ht, rfl⟩ := hcl
    exact ⟨t, h.inner ht (hSh hw), rfl⟩

/-- The part of the rim of a node which lies on the boundary of the half-plane. -/
def Rim (τ : Ty) (F : SphereMap) : Prop :=
  match τ with
  | .root => ∀ s, ∀ x ∈ sideShore s, F x ∉ half
  | .side s => ∀ x ∈ sideShore s, F x ∉ half
  | .cell _ => F (pt 0) ∉ half

theorem ex_zero : exchange (pt 0) = pole := by
  have h1 := N17_2Ends.exchange_pole
  rw [← h1, N3_2.exchange_exchange]

theorem exch_shore {s : Side} {x : Sph} (h : x ∈ sideShore s.opp) : exchange x ∈ sideShore s := by
  have h1 : exchange '' s.opp.physicalRay = s.physicalRay := by
    rw [N6_5.exchange_physicalRay, show s.opp.opp = s by cases s <;> rfl]
  unfold sideShore
  rw [← h1]
  exact image_closure_subset_closure_image N17_2Rev.continuous_exchange (mem_image_of_mem _ h)

theorem chart_shore (hp : p.ofChord c) {x : Sph} (h : x ∈ sideShore p.side) : p.chart x ∈ sideShore p.side := by
  have h1 : p.chart x ∈ closure (p.chart '' p.side.physicalRay) :=
    (hp.2.2.2.2.1.1.1.2.mono (shore_subset p.side)).image_closure (mem_image_of_mem _ h)
  exact closure_mono hp.2.2.2.2.2.1 h1

theorem rim_all (h : Nice z) : ∀ (n : ℕ) (i : Idx n), ok z n i → Rim (ty n i) (cht z n i)
  | 0, _, _ => fun s x hx => shore_half hx
  | n + 1, (i, m), ⟨hi, hm⟩ => by
    have ih := rim_all h n i hi
    by_cases hl : (ty n i).live
    · have hc := (h.fit hl).1
      have hm' : markFirst m (z n i) := by unfold val at hm; rwa [ite_eq_left hl] at hm
      have hq := poc_of hc hm'.1
      have hs := poc_side hc hm'.1
      set q := poc (z n i) m
      have e0 : cht z (n + 1) (i, m) = cht z n i ∘ (q.chart ∘ exchange) := by
        show cht z n i ∘ sch (ty n i) (z n i) m = _
        rw [sch, ite_eq_left hl]
      have ht : ty (n + 1) (i, m) = (ty n i).ct q.side := by rw [hs]; rfl
      have key : ∀ x ∈ sideShore q.side.opp, (q.chart ∘ exchange) x ∈ sideShore q.side := fun x hx => chart_shore hq (exch_shore hx)
      rw [e0, ht]
      rcases hτ : ty n i with _ | s | s
      · rw [hτ] at ih
        exact fun x hx => ih q.side _ (key x hx)
      · rw [hτ] at ih
        show Rim (if q.side = s then Ty.side s.opp else Ty.cell q.side) _
        by_cases hqs : q.side = s
        · rw [ite_eq_left hqs]
          exact fun x hx => ih _ (hqs ▸ key x (hqs.symm ▸ hx))
        · rw [ite_eq_right hqs]
          have htch := h.touch n i
          rw [hτ] at htch
          have hqs' : q.side = s.opp := by cases h1 : q.side <;> cases s <;> simp_all [Side.opp]
          have h2 := (whole_base hc htch.1 hq hqs').2.1
          show cht z n i ((q.chart ∘ exchange) (pt 0)) ∉ half
          have h3 : (q.chart ∘ exchange) (pt 0) = pole := by
            show q.chart (exchange (pt 0)) = pole
            rw [ex_zero, hq.2.2.2.2.1.1.2.2, h2]; exact hc.2.2.1
          rw [h3]
          exact ih _ (shore_pole s)
      · rw [hτ] at hl; exact absurd hl id
    · obtain ⟨s, hs⟩ : ∃ s, ty n i = .cell s := by
        rcases hτ : ty n i with _ | s | s
        · rw [hτ] at hl; exact absurd trivial hl
        · rw [hτ] at hl; exact absurd trivial hl
        · exact ⟨s, rfl⟩
      have e0 : cht z (n + 1) (i, m) = cht z n i := by
        show cht z n i ∘ sch (ty n i) (z n i) m = _
        rw [sch, ite_eq_right hl]; rfl
      have ht : ty (n + 1) (i, m) = .cell s := by show (ty n i).ct _ = _; rw [hs]; rfl
      rw [e0, ht]; rw [hs] at ih; exact ih

/-- A node curve meets the rim of the piece only where the rim is on the real line. -/
theorem curve_rim (h : Nice z) {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hn : (z n i).run t ∉ half) :
    cht z n i ((z n i).run t) ∉ half := by
  have hc := (h.fit hl).1
  have hr := rim_all h n i hi
  have h1 : ∃ s, (z n i).run t ∈ sideShore s ∧ (ty n i = .root ∨ ty n i = .side s) := by
    have htch := h.touch n i
    rcases hτ : ty n i with _ | s | s
    · rcases sph_real (hc.2.2.2 ⟨t, ht, rfl⟩) with h2 | h2 | ⟨x, h2⟩
      · exact absurd h2 hn
      · exact ⟨.left, h2 ▸ shore_pole _, Or.inl rfl⟩
      · rcases le_total x 0 with hx | hx
        · exact ⟨.left, h2 ▸ shore_real (by show 0 ≤ (-1 : ℝ) * x; linarith), Or.inl rfl⟩
        · exact ⟨.right, h2 ▸ shore_real (by show 0 ≤ (1 : ℝ) * x; linarith), Or.inl rfl⟩
    · refine ⟨s, ?_, Or.inr rfl⟩
      rw [hτ] at htch
      rcases sph_real (hc.2.2.2 ⟨t, ht, rfl⟩) with h2 | h2 | ⟨x, h2⟩
      · exact absurd h2 hn
      · exact h2 ▸ shore_pole _
      · rw [h2]
        refine shore_real (not_lt.1 fun hx => disjoint_left.1 htch.1 (show x ∈ (z n i).realTrace from ⟨t, ht, h2⟩) ?_)
        show 0 < s.opp.sign * x
        rw [N6_6.opp_sign]; linarith
    · rw [hτ] at hl; exact absurd hl id
  obtain ⟨s, h2, h3 | h3⟩ := h1
  · rw [h3] at hr; exact hr s _ h2
  · rw [h3] at hr; exact hr _ h2

end CriticalFK.P210
