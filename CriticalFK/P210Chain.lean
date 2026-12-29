import CriticalFK.P210FinB

/-! P210 (Lemma 6.5): an infinite chain of live nodes, each inside the region of the one before:
the bases are nested intervals, and the arcs are different crosscuts between their ends. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {z : Cvs} {c : Curve} {p : Pocket}

theorem exch_all (s : Side) : exchange '' sideShore s.opp = sideShore s := by
  refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact exch_shore hw) fun w hw => ⟨exchange w, ?_, N3_2.exchange_exchange w⟩
  exact exch_shore (s := s.opp) (by rw [show s.opp.opp = s by cases s <;> rfl]; exact hw)

/-- The closed base of a pocket. -/
theorem chart_shore_all (hp : p.ofChord c) {w : Sph} (hw : w ∈ sideShore p.side) : p.chart w ∈ p.base ∨ p.chart w = c.run p.first ∨ p.chart w = c.run p.last := by
  rcases shore_cases hw with rfl | ⟨x, hx, rfl⟩
  · exact Or.inr (Or.inr hp.2.2.2.2.1.1.2.2)
  · by_cases h0 : x = 0
    · subst h0; exact Or.inr (Or.inl hp.2.2.2.2.1.1.2.1)
    · refine Or.inl ⟨realPt x, N9_8.mem_physicalRay.2 ?_, rfl⟩
      have h1 : 0 ≤ p.side.sign * x := hx
      refine lt_of_le_of_ne h1 fun h2 => h0 ?_
      exact (mul_eq_zero.1 h2.symm).resolve_left (by cases p.side <;> norm_num [Side.sign])

/-- The arc of a pocket of a node on a boundary side is one excursion. -/
theorem side_arc (hc : Good c) {τ : Side} (ht : Touch (.side τ) c) (hp : p.ofChord c) (hs : p.side = τ) : Exc half c.run p.first p.last := by
  obtain ⟨c1, c2⟩ := side_contacts hp rfl
  obtain ⟨e0, e1⟩ := ends_ne hc ht.2 hp hs
  refine ⟨hp.1, hp.2.1, hp.2.2.1, shore_half c1.2, shore_half c2.2, fun t ht' => ?_⟩
  by_contra hn
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨e0.trans ht'.1, ht'.2.le.trans hp.2.2.1⟩
  obtain ⟨r, e⟩ := contact_exh hc htI hn
  by_cases hr : p.side.sign * r ≤ 0
  · exact disjoint_left.1 (gap_side hc hp rfl) ht' ⟨Ioc_subset_Icc_self htI, by show c.run t ∈ sideShore p.side; rw [e]; exact exh_shore.2 hr⟩
  · push Not at hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    rw [exh_ne hr0] at e
    refine disjoint_left.1 ht.1 (show -r⁻¹ ∈ c.realTrace from ⟨t, Ioc_subset_Icc_self htI, e⟩) ?_
    show 0 < τ.opp.sign * -r⁻¹
    rw [N6_6.opp_sign, neg_mul_neg, ← hs]
    have : p.side.sign * r⁻¹ = (p.side.sign * r) * (r⁻¹ * r⁻¹) := by field_simp
    rw [this]
    exact mul_pos hr (mul_self_pos.2 (inv_ne_zero hr0))

/-- A chain of live nodes. -/
structure Chain (z : Cvs) (i : (n : ℕ) → Idx n) (m : ℕ → ℕ) : Prop where
  ok : ∀ n, ok z n (i n)
  live : ∀ n, (ty n (i n)).live
  next : ∀ n, i (n + 1) = (i n, m n)
  val : ∀ n, P210.val (ty n (i n)) (z n (i n)) (m n)
  poc : ∀ n, (poc (z n (i n)) (m n)).ofChord (z n (i n))
  typ : ∀ n, cty (ty n (i n)) (m n) = (ty n (i n)).ct (P210.poc (z n (i n)) (m n)).side

namespace Chain
variable {i : (n : ℕ) → Idx n} {m : ℕ → ℕ} (hN : Nice z) (h : Chain z i m)
include h

/-- The pocket of the chain. -/
def pk (_ : Chain z i m) (n : ℕ) : Pocket := P210.poc (z n (i n)) (m n)

theorem pk_of (n : ℕ) : (h.pk n).ofChord (z n (i n)) := h.poc n

theorem next_ty (n : ℕ) : ty (n + 1) (i (n + 1)) = .side (h.pk n).side.opp := by
  have h1 := h.live (n + 1)
  rw [h.next n] at h1 ⊢
  change (cty (ty n (i n)) (m n)).live at h1
  change cty (ty n (i n)) (m n) = _
  rw [h.typ n] at h1 ⊢
  show (ty n (i n)).ct (h.pk n).side = _
  change ((ty n (i n)).ct (h.pk n).side).live at h1
  cases ht : ty n (i n) with
  | root => rfl
  | side s =>
    rw [ht] at h1
    unfold Ty.ct at h1 ⊢
    by_cases hs : (h.pk n).side = s
    · simp only [hs, ite_true]
    · simp only [hs, ite_false] at h1; exact absurd h1 id
  | cell s => rw [ht] at h1; exact absurd h1 id

theorem next_side (n : ℕ) : (h.pk (n + 1)).side = (h.pk n).side.opp := by
  have h1 := h.live (n + 2)
  rw [h.next (n + 1)] at h1
  change (cty (ty (n + 1) (i (n + 1))) (m (n + 1))).live at h1
  rw [h.typ (n + 1), h.next_ty n] at h1
  change ((Ty.side (h.pk n).side.opp).ct (h.pk (n + 1)).side).live at h1
  by_contra hs
  unfold Ty.ct at h1
  simp only [hs, ite_false] at h1; exact h1

include hN

theorem fit (n : ℕ) : Fit (z n (i n)) := hN.fit (h.live n)

theorem cht_next (n : ℕ) : cht z (n + 1) (i (n + 1)) = cht z n (i n) ∘ ((h.pk n).chart ∘ exchange) := by
  rw [h.next n]
  show cht z n (i n) ∘ sch (ty n (i n)) (z n (i n)) (m n) = _
  unfold sch; rw [ite_eq_left (h.live n)]; rfl

/-- The closed base of the next node. -/
def J (_ : Chain z i m) (n : ℕ) : Set Sph := cht z (n + 1) (i (n + 1)) '' sideShore (P210.poc (z n (i n)) (m n)).side.opp

theorem J_eq (n : ℕ) : h.J n = cht z n (i n) '' ((h.pk n).chart '' sideShore (h.pk n).side) := by
  show cht z (n + 1) (i (n + 1)) '' sideShore (h.pk n).side.opp = _
  rw [h.cht_next hN n, Set.image_comp, Set.image_comp, exch_all]

theorem J_sub (n : ℕ) : h.J (n + 1) ⊆ h.J n := by
  rw [h.J_eq hN (n + 1)]
  refine image_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  have h1 := chart_shore (h.pk_of (n + 1)) hw
  rw [h.next_side n] at h1; exact h1

theorem J_rim {n : ℕ} {w : Sph} (hw : w ∈ h.J n) : w ∈ closure half ∧ w ∉ half := by
  obtain ⟨v, hv, rfl⟩ := hw
  refine ⟨(hN.cht (h.ok (n + 1))).maps_cl (shore_subset _ hv), ?_⟩
  have h1 := rim_all hN (n + 1) (i (n + 1)) (h.ok (n + 1))
  rw [h.next_ty n] at h1; exact h1 v hv

theorem J_zero (n : ℕ) : pt 0 ∉ h.J n ∧ pole ∉ h.J n := by
  induction n with
  | succ n ih => exact ⟨fun h1 => ih.1 (h.J_sub hN n h1), fun h1 => ih.2 (h.J_sub hN n h1)⟩
  | zero =>
    have hc := (h.fit hN 0).1
    have hroot : ty 0 (i 0) = .root := rfl
    have ht : Near (z 0 (i 0)) (h.pk 0).side := hN.touch 0 (i 0) _
    obtain ⟨e0, e1⟩ := ends_ne hc ht (h.pk_of 0) rfl
    have hp := h.pk_of 0
    have key : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ (h.pk 0).first → t ≠ (h.pk 0).last → (z 0 (i 0)).run t ∉ h.J 0 := by
      rintro t ht h1 h2 hJ
      rw [h.J_eq hN 0] at hJ
      obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hJ
      have e' : (h.pk 0).chart w = (z 0 (i 0)).run t := e
      rcases chart_shore_all hp hw with h3 | h3 | h3
      · rw [e'] at h3; exact disjoint_left.1 hp.2.2.2.2.2.2.1 h3 ⟨t, ht, rfl⟩
      · exact h1 (hc.1 ht ⟨e0.le, hp.2.1.le.trans e1.le⟩ (e'.symm.trans h3))
      · exact h2 (hc.1 ht ⟨e0.le.trans hp.2.1.le, e1.le⟩ (e'.symm.trans h3))
    constructor
    · have h1 := key 0 ⟨le_rfl, zero_le_one⟩ e0.ne (e0.trans hp.2.1).ne
      rwa [show (z 0 (i 0)).run 0 = pt 0 from hc.2.1] at h1
    · have h1 := key 1 ⟨zero_le_one, le_rfl⟩ (hp.2.1.trans e1).ne' e1.ne'
      rwa [show (z 0 (i 0)).run 1 = pole from hc.2.2.1] at h1

/-- The region of the next node. -/
theorem reg_next (n : ℕ) : cht z (n + 1) (i (n + 1)) '' half = cht z n (i n) '' onSphere (h.pk n).dom := by
  rw [h.next n]; exact child_half hN (h.ok n) (h.live n) (h.val n)

theorem reg_mono {n k : ℕ} (hnk : n ≤ k) : cht z k (i k) '' half ⊆ cht z n (i n) '' half := by
  induction k, hnk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    refine Subset.trans ?_ ih
    rw [h.reg_next hN k]
    exact image_mono fun w hw => (N6_6Region.dom_in (h.pk_of k) hw).1

/-- The arc. -/
theorem arc_exc (n : ℕ) : Exc half (ncv z (n + 1) (i (n + 1))) (h.pk (n + 1)).first (h.pk (n + 1)).last := by
  have ht := hN.touch (n + 1) (i (n + 1))
  rw [h.next_ty n] at ht
  have e := side_arc (h.fit hN (n + 1)).1 ht (h.pk_of (n + 1)) (h.next_side n)
  have key := fun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) => ncv_half hN (h.ok (n + 1)) (h.live (n + 1)) ht
  exact ⟨e.pos, e.lt, e.le, fun h1 => e.left ((key (e.icc ⟨le_rfl, e.lt.le⟩)).1 h1), fun h1 => e.right ((key (e.icc ⟨e.lt.le, le_rfl⟩)).1 h1),
    fun t ht => (key (e.ioo ht)).2 (e.inside t ht)⟩

/-- **The nested intervals.** -/
theorem intervals : ∃ a b : ℕ → ℝ, Monotone a ∧ Antitone b ∧ (∀ n, a n < b n) ∧ (∀ n, h.J n = exh '' Icc (a n) (b n)) ∧ (0 : ℝ) ∉ Icc (a 0) (b 0) ∧
    ∀ n, ({ncv z (n + 1) (i (n + 1)) (h.pk (n + 1)).first, ncv z (n + 1) (i (n + 1)) (h.pk (n + 1)).last} : Set Sph) = {exh (a (n + 1)), exh (b (n + 1))} := by
  have key := fun n => shore_interval (hN.cht (h.ok (n + 1))) (τ := (h.pk n).side.opp)
    (fun w hw => (h.J_rim hN (n := n) (mem_image_of_mem _ hw)).2) fun w hw e => (h.J_zero hN n).1 (e ▸ mem_image_of_mem _ hw)
  choose a b hab hJ hends using key
  have hJ' : ∀ n, h.J n = exh '' Icc (a n) (b n) := hJ
  have hsub : ∀ n, Icc (a (n + 1)) (b (n + 1)) ⊆ Icc (a n) (b n) := fun n r hr => by
    have h1 : exh r ∈ h.J n := h.J_sub hN n (by rw [hJ']; exact mem_image_of_mem _ hr)
    rw [hJ'] at h1
    obtain ⟨r', hr', e⟩ := h1
    exact exh_inj e ▸ hr'
  refine ⟨a, b, monotone_nat_of_le_succ fun n => (hsub n ⟨le_rfl, (hab _).le⟩).1, antitone_nat_of_succ_le fun n => (hsub n ⟨(hab _).le, le_rfl⟩).2, hab, hJ', fun h0 => ?_, fun n => ?_⟩
  · refine (h.J_zero hN 0).2 ?_
    rw [hJ', ← exh_zero]; exact mem_image_of_mem _ h0
  · rw [← hends (n + 1), h.cht_next hN (n + 1), pair_comm]
    have hp := h.pk_of (n + 1)
    have e1 : (h.pk (n + 1)).chart (exchange (pt 0)) = (z (n + 1) (i (n + 1))).run (h.pk (n + 1)).last := by rw [ex_zero]; exact hp.2.2.2.2.1.1.2.2
    have e2 : (h.pk (n + 1)).chart (exchange pole) = (z (n + 1) (i (n + 1))).run (h.pk (n + 1)).first := by
      rw [N17_2Ends.exchange_pole]; exact hp.2.2.2.2.1.1.2.1
    show _ = ({cht z (n + 1) (i (n + 1)) ((h.pk (n + 1)).chart (exchange (pt 0))), cht z (n + 1) (i (n + 1)) ((h.pk (n + 1)).chart (exchange pole))} : Set Sph)
    rw [e1, e2]; rfl

end Chain
end CriticalFK.P210
