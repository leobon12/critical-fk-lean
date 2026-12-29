import CriticalFK.P210Near
import CriticalFK.P210Sep
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N12_2FinViwBal
import IGBlueprint.Lib.N15_1Gaps

/-! P210 (Lemma 6.5): the clauses of the statements for a fan of branches. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {U : Window} {K : Set Sph} {V g g' : Sph → ℝ} {x x' : Sph} {y y' : ℕ → Sph} {p p' : ℕ → Curve}

theorem part_open {c : Curve} (hc : c.Simple) {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) : (c.part s t).openTrace = c.run '' Ioo s t :=
  N15_1.openTrace_part' hc h0 hst h1

theorem part_trace {c : Curve} (hc : c.Simple) {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) : (c.part s t).trace = c.run '' Icc s t :=
  N15_1.trace_part c h0 hst.le h1

/-- The excursions of a branch, as curves. -/
theorem intexc_iff {q : Curve} {y : Sph} (hq : Br (onSphere U) K V g x y q.run) (a : Curve) :
    S10.InteriorExcursion U q a ↔ ∃ s t, Exc (onSphere U) q.run s t ∧ a = q.part s t := by
  constructor
  · rintro ⟨s, t, h0, hst, h1, rfl, h2, h3, h4⟩
    rw [hq.opn.frontier_eq] at h2 h3
    rw [N1_1J.part_start] at h2
    rw [N1_1J.part_finish] at h3
    rw [part_open hq.inj h0 hst h1] at h4
    exact ⟨s, t, ⟨h0, hst, h1, h2.2, h3.2, fun u hu => h4 (mem_image_of_mem _ hu)⟩, rfl⟩
  · rintro ⟨s, t, h, rfl⟩
    refine ⟨s, t, h.pos, h.lt, h.le, rfl, ?_, ?_, ?_⟩
    · rw [hq.opn.frontier_eq, N1_1J.part_start]; exact ⟨hq.mem s, h.left⟩
    · rw [hq.opn.frontier_eq, N1_1J.part_finish]; exact ⟨hq.mem t, h.right⟩
    · rw [part_open hq.inj h.pos h.lt h.le]; rintro _ ⟨u, hu, rfl⟩; exact h.inside u hu

variable (hP : ∀ i, Br (onSphere U) K V g x (y i) (p i).run)
include hP

theorem mem_fan {a : Curve} (ha : a ∈ S10.fanExcursions U p) : ∃ i s t, Exc (onSphere U) (p i).run s t ∧ a = (p i).part s t := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨s, t, h, e⟩ := (intexc_iff (hP i) a).1 hi
  exact ⟨i, s, t, h, e⟩

theorem fan_mem {i : ℕ} {s t : ℝ} (h : Exc (onSphere U) (p i).run s t) : (p i).part s t ∈ S10.fanExcursions U p :=
  ⟨i, (intexc_iff (hP i) _).2 ⟨s, t, h, rfl⟩⟩

theorem fan_cross : (∀ a ∈ S10.fanExcursions U p, Crosscut (onSphere U) a) ∧
    ∀ a ∈ S10.fanExcursions U p, ∀ b ∈ S10.fanExcursions U p, a.trace = b.trace ∨ Disjoint a.openTrace b.openTrace := by
  constructor
  · intro a ha
    obtain ⟨i, s, t, h, rfl⟩ := mem_fan hP ha
    obtain ⟨_, _, _, _, _, _, h2, h3, h4⟩ := (intexc_iff (hP i) _).2 ⟨s, t, h, rfl⟩
    exact ⟨simple_part (hP i).inj h.pos h.lt h.le, h4, h2, h3⟩
  · intro a ha b hb
    obtain ⟨i, s, t, h, rfl⟩ := mem_fan hP ha
    obtain ⟨j, s', t', h', rfl⟩ := mem_fan hP hb
    rw [part_open (hP i).inj h.pos h.lt h.le, part_open (hP j).inj h'.pos h'.lt h'.le, part_trace (hP i).inj h.pos h.lt h.le,
      part_trace (hP j).inj h'.pos h'.lt h'.le]
    by_cases hd : Disjoint ((p i).run '' Ioo s t) ((p j).run '' Ioo s' t')
    · exact Or.inr hd
    · obtain ⟨_, ⟨u, hu, rfl⟩, r, hr, e⟩ := not_disjoint_iff.1 hd
      obtain ⟨v, w, hvw, huv, e1, -⟩ := share (hP i) (hP j) h' hr (h.ioo hu) e.symm
      obtain ⟨rfl, rfl⟩ := h.eq hvw hu huv
      left
      rw [← ioo_closure (hP i).cont h.lt, ← ioo_closure (hP j).cont h'.lt, e1]

theorem fan_sub (hP' : ∀ i, Br (onSphere U) K V g' x' (y' i) (p' i).run) (hy : Dens g' y') :
    Curve.trace '' S10.fanExcursions U p ⊆ Curve.trace '' S10.fanExcursions U p' := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨i, s, t, h, rfl⟩ := mem_fan hP ha
  obtain ⟨j, v, w, h1, h2, -⟩ := on_some hP' hy (hP i).cont (hP i).inj (hP i).mem h (disjoint_left.2 fun _ ⟨r, _, e⟩ hk => (hP i).off r (e ▸ hk))
  refine ⟨_, fan_mem hP' h1, ?_⟩
  rw [part_trace (hP i).inj h.pos h.lt h.le, part_trace (hP' j).inj h1.pos h1.lt h1.le, ← ioo_closure (hP i).cont h.lt, ← ioo_closure (hP' j).cont h1.lt, h2]

/-- Each crosscut faces cells of both signs. -/
theorem fan_faces {b : Curve} (hb : b ∈ S10.fanExcursions U p) (s : Side) : ∃ E ⊆ K, E.Nonempty ∧ IsPreconnected E ∧ E ⊆ onSphere U ∧
    (∀ e ∈ E, V e = s.sign * lam 4) ∧ b.trace ⊆ closure E ∧ ∀ e ∈ b.trace, e ∉ K := by
  obtain ⟨i, u, t, h, rfl⟩ := mem_fan hP hb
  obtain ⟨E, h1, h2, h3, h4, h5, h6⟩ := (hP i).faces h s
  rw [part_trace (hP i).inj h.pos h.lt h.le]
  exact ⟨E, h1, h2, h3, h4, h5, h6, by rintro _ ⟨r, -, rfl⟩; exact (hP i).off r⟩

omit hP in
attribute [local instance 2000] CurveBorel.sphMetric in
/-- One path has finitely many excursions of a given size. -/
theorem fin_exc {Ω : Set Sph} {P : ℝ → Sph} (hP : Continuous P) (hi : InjOn P (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    {T : Set Sph | ∃ a b, Exc Ω P a b ∧ T = P '' Icc a b ∧ ε ≤ sDiam T}.Finite := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (hP.continuousOn (s := Icc (0 : ℝ) 1))) (ε / 4) (by positivity)
  have hlong : ∀ a b, Exc Ω P a b → ε ≤ sDiam (P '' Icc a b) → δ ≤ b - a := by
    intro a b h hd
    by_contra hcon
    push Not at hcon
    have h1 : sDiam (P '' Icc a b) ≤ ε / 2 := by
      refine csSup_le ⟨_, _, ⟨a, ⟨le_rfl, h.lt.le⟩, rfl⟩, _, ⟨a, ⟨le_rfl, h.lt.le⟩, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, ⟨u, huI, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      refine (N19_2.sdist_lt_of_dist ?_).le
      have := hu u (h.icc huI) v (h.icc hv) (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [huI.1, huI.2, hv.1, hv.2])
      linarith
    linarith
  set S : Set (ℝ × ℝ) := {q | Exc Ω P q.1 q.2 ∧ δ ≤ q.2 - q.1} with hS
  have hfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun q => ⌊q.1 / δ⌋₊) ((Set.finite_Iic ⌊1 / δ⌋₊).subset ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hq.1.lt.le.trans hq.1.le) hδ.le)
    · rintro q ⟨h1, h2⟩ q' ⟨h1', h2'⟩ e
      have e' : ⌊q.1 / δ⌋₊ = ⌊q'.1 / δ⌋₊ := e
      have k1 := Nat.floor_le (div_nonneg h1.pos hδ.le)
      have k2 := Nat.lt_floor_add_one (q.1 / δ)
      have k1' := Nat.floor_le (div_nonneg h1'.pos hδ.le)
      have k2' := Nat.lt_floor_add_one (q'.1 / δ)
      rw [e'] at k1 k2
      rw [le_div_iff₀ hδ] at k1 k1'
      rw [div_lt_iff₀ hδ] at k2 k2'
      have hlt1 : q'.1 < q.2 := by nlinarith
      have hlt2 : q.1 < q'.2 := by nlinarith
      obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt (lt_min h1.lt hlt2) (lt_min hlt1 h1'.lt))
      rw [max_lt_iff] at hm1
      rw [lt_min_iff] at hm2
      obtain ⟨e1, e2⟩ := h1.eq h1' (t := m) ⟨hm1.1, hm2.1⟩ ⟨hm1.2, hm2.2⟩
      exact Prod.ext e1 e2
  refine (hfin.image fun q => P '' Icc q.1 q.2).subset ?_
  rintro _ ⟨a, b, h, rfl, hd⟩
  exact ⟨(a, b), ⟨h, hlong a b h hd⟩, rfl⟩

omit hP in
/-- The targets of a fan have short crosscuts around them. -/
theorem fan_dense (hO : S10.OrdinaryTargets U x y) {z : ℕ → Cvs} {f : ℕ → SphereMap} (h : ∀ i, Rt (onSphere U) K V g x (y i) (z i) (f i))
    (e : ∀ i, p i = (rtc (z i)).map (f i)) : S10.DenseBoundaryCrosscuts U p := by
  have hP : ∀ i, Br (onSphere U) K V g x (y i) (p i).run := fun i => by rw [e]; exact (h i).br
  intro w hw ε hε
  have hN : IsOpen (sBall w ε) := isOpen_lt (N12_2Fin.sdist_cont w) continuous_const
  rw [← hO.2.2.2] at hw
  obtain ⟨_, hv, i, rfl⟩ := mem_closure_iff.1 hw _ hN (by show sdist w w < ε; rw [CurveBorel.sdist_self]; exact hε)
  obtain ⟨a, b, h1, h2, -⟩ := (h i).short hN hv one_pos .left
  rw [← e i] at h1 h2
  exact ⟨_, fan_mem hP h1, by rw [part_trace (hP i).inj h1.pos h1.lt h1.le]; exact h2⟩

omit hP in
theorem fan_sep (hO : S10.OrdinaryTargets U x y) {z : ℕ → Cvs} {f : ℕ → SphereMap} (h : ∀ i, Rt (onSphere U) K V g x (y i) (z i) (f i))
    (e : ∀ i, p i = (rtc (z i)).map (f i)) : (∀ i j, S10.MeetsOnlyOnCommonPrefix (p i) (p j)) ∧ ∀ i j, i ≠ j → S10.TargetSeparation U (p i) (p j) := by
  have hP : ∀ i, Br (onSphere U) K V g x (y i) (p i).run := fun i => by rw [e]; exact (h i).br
  have key : ∀ i j, i ≠ j → y i ∉ (p j).trace := fun i j hij => (h i).not_on (hP j) (hO.2.1.ne hij)
  refine ⟨fun i j => ?_, fun i j hij => (separation (hP i) (hP j) (key i j hij) (key j i hij.symm)).1⟩
  by_cases hij : i = j
  · subst hij; exact fun _ _ => rfl
  · exact (separation (hP i) (hP j) (key i j hij) (key j i (Ne.symm hij))).2

end CriticalFK.P210
