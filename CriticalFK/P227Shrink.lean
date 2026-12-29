import CriticalFK.P227Class
import CriticalFK.P227SlotDisc

/-! P227: a marker is shortened so that, for each of finitely many locally closed sets, it lies inside the set or misses it, and so
that its middle point avoids countably many thin closed sets. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

theorem shrink_real {E : Set ℝ} (hE : IsLocallyClosed E) {u v : ℝ} (h : u < v) :
    ∃ u' v', u ≤ u' ∧ u' < v' ∧ v' ≤ v ∧ (Icc u' v' ⊆ E ∨ Disjoint (Icc u' v') E) := by
  obtain ⟨G, F, hG, hF, rfl⟩ := hE
  have sub : ∀ {O : Set ℝ}, IsOpen O → ∀ {a b : ℝ}, a < b → (O ∩ Ioo a b).Nonempty → ∃ u' v', a ≤ u' ∧ u' < v' ∧ v' ≤ b ∧ Icc u' v' ⊆ O := by
    rintro O hO a b - ⟨x, hx, hxa, hxb⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_Ioo) x ⟨hx, hxa, hxb⟩
    refine ⟨x, x + ε / 2, hxa.le, by linarith, ?_, fun y hy => ?_⟩
    · exact (hb (show x + ε / 2 ∈ Metric.ball x ε by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)).2.2.le
    · exact (hb (show y ∈ Metric.ball x ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])).1
  by_cases h1 : (G ∩ Ioo u v).Nonempty
  · obtain ⟨a, b, h2, h3, h4, h5⟩ := sub hG h h1
    by_cases h6 : (Fᶜ ∩ Ioo a b).Nonempty
    · obtain ⟨a', b', k2, k3, k4, k5⟩ := sub hF.isOpen_compl h3 h6
      exact ⟨a', b', h2.trans k2, k3, k4.trans h4, Or.inr (Set.disjoint_left.2 fun x hx hh => k5 hx hh.2)⟩
    · refine ⟨a, b, h2, h3, h4, Or.inl fun x hx => ⟨h5 hx, ?_⟩⟩
      have : Ioo a b ⊆ F := fun x hx => by_contra fun hh => h6 ⟨x, hh, hx⟩
      rw [← closure_Ioo h3.ne] at hx
      exact closure_minimal this hF hx
  · refine ⟨(2 * u + v) / 3, (u + 2 * v) / 3, by linarith, by linarith, by linarith, Or.inr (Set.disjoint_left.2 fun x hx hh => h1 ⟨x, hh.1, ?_, ?_⟩)⟩ <;>
      linarith [hx.1, hx.2]

theorem shrink_all {ι : Type*} (J : Finset ι) {E : ι → Set ℝ} (hE : ∀ i, IsLocallyClosed (E i)) {u v : ℝ} (h : u < v) :
    ∃ u' v', u ≤ u' ∧ u' < v' ∧ v' ≤ v ∧ ∀ i ∈ J, Icc u' v' ⊆ E i ∨ Disjoint (Icc u' v') (E i) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨u, v, le_rfl, h, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j J _ ih =>
    obtain ⟨a, b, h1, h2, h3, h4⟩ := ih
    obtain ⟨a', b', k1, k2, k3, k4⟩ := shrink_real (hE j) h2
    refine ⟨a', b', h1.trans k1, k2, k3.trans h3, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact k4
    · exact (h4 i hi).imp (fun h => (Icc_subset_Icc k1 k3).trans h) fun h => h.mono_left (Icc_subset_Icc k1 k3)

/-- A closed set which contains no arc. -/
def Thin (N : Set Sph) : Prop := IsClosed N ∧ ∀ c : Curve, c.Simple → ¬ c.trace ⊆ N

theorem part_of_part {a : Curve} (ha : a.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ x' y', u ≤ x' ∧ x' < y' ∧ y' ≤ v ∧ (a.part u v).part x y = a.part x' y' := by
  have hc := simple_part' ha hu huv hv
  obtain ⟨φ, h1, -, h2, h3, -, h4⟩ := common_param hc ha (s₁ := 0) (s₂ := 1) (N1_1.part_zero_one _) le_rfl one_pos le_rfl hu huv hv
  have x1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.le.trans hy⟩
  have y1 : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy.le, hy⟩
  refine ⟨φ x, φ y, ?_, h1 x1 y1 hxy, ?_, h4 x y hx hxy hy⟩
  · rw [← h2]; exact h1.monotoneOn ⟨le_rfl, zero_le_one⟩ x1 hx
  · rw [← h3]; exact h1.monotoneOn y1 ⟨zero_le_one, le_rfl⟩ hy

/-- **Shortening a marker.** -/
theorem shrink {ι : Type*} (J : Finset ι) {E : ι → Set Sph} (hE : ∀ i, IsLocallyClosed (E i)) {N : ℕ → Set Sph} (hN : ∀ j, Thin (N j))
    {a : Curve} (ha : a.Simple) : ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧
      (∀ i ∈ J, (a.part x y).trace ⊆ E i ∨ Disjoint (a.part x y).trace (E i)) ∧ ∀ j, markerPoint (a.part x y) ∉ N j ∧ (a.part x y).finish ∉ N j := by
  have hcr := P222.continuous_run a
  obtain ⟨u, v, h1, h2, h3, h4⟩ := shrink_all J (E := fun i => a.run ⁻¹' E i) (fun i => (hE i).preimage hcr) zero_lt_one
  set c := a.part u v with hcdef
  have hc : c.Simple := simple_part' ha h1 h2 h3
  have hct : c.trace = a.run '' Icc u v := N15_1.trace_part a h1 h2.le h3
  let κ : Bool → ℝ := fun b => if b then 1 / 2 else 1
  have hκ : ∀ b, 0 < κ b ∧ κ b ≤ 1 := by intro b; cases b <;> simp only [κ] <;> norm_num
  let Z : Bool × ℕ → Set ℝ := fun j => Icc 0 1 ∩ (fun r => c.run (κ j.1 * r)) ⁻¹' N j.2
  have hZ : ∀ j, IsClosed (Z j) := fun j => isClosed_Icc.inter ((hN j.2).1.preimage ((P222.continuous_run c).comp (continuous_const.mul continuous_id)))
  have hZ0 : ∀ j, interior (Z j) = ∅ := fun j => by
    by_contra hh
    obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.2 hh
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
    have hsub : Icc t (t + ε / 2) ⊆ Z j := fun y hy => interior_subset (hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
    have t0 := (hsub ⟨le_rfl, by linarith⟩).1.1
    have t1 := (hsub ⟨by linarith, le_rfl⟩).1.2
    obtain ⟨p1, p2⟩ := hκ j.1
    have u0 : 0 ≤ κ j.1 * t := mul_nonneg p1.le t0
    have u1 : κ j.1 * t < κ j.1 * (t + ε / 2) := mul_lt_mul_of_pos_left (by linarith) p1
    have u2 : κ j.1 * (t + ε / 2) ≤ 1 := by nlinarith
    refine (hN j.2).2 (c.part (κ j.1 * t) (κ j.1 * (t + ε / 2))) (simple_part' hc u0 u1 u2) ?_
    rw [N15_1.trace_part c u0 u1.le u2]
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y / κ j.1 ∈ Icc t (t + ε / 2) := ⟨(le_div_iff₀ p1).2 (by rw [mul_comm]; exact hy.1), (div_le_iff₀ p1).2 (by rw [mul_comm (t + ε / 2)]; exact hy.2)⟩
    have := (hsub hy').2
    rwa [mem_preimage, mul_div_cancel₀ _ p1.ne'] at this
  have hd : Dense (⋂ j, (Z j)ᶜ) := dense_iInter_of_isOpen (fun j => (hZ j).isOpen_compl) fun j => interior_eq_empty_iff_dense_compl.1 (hZ0 j)
  obtain ⟨r, hr, h0, h0'⟩ := hd.exists_mem_open isOpen_Ioo (show (Ioo (0 : ℝ) 1).Nonempty from ⟨1 / 4, by norm_num, by norm_num⟩)
  obtain ⟨x, y, k1, k2, k3, k4⟩ := part_of_part ha h1 h2 h3 le_rfl h0 h0'.le
  refine ⟨x, y, h1.trans k1, k2, k3.trans h3, fun i hi => ?_, fun j => ?_⟩
  · have hs : (a.part x y).trace ⊆ a.run '' Icc u v := by
      rw [N15_1.trace_part a (h1.trans k1) k2.le (k3.trans h3)]; exact image_mono (Icc_subset_Icc k1 k3)
    refine (h4 i hi).imp (fun h => hs.trans (image_subset_iff.2 h)) fun h => Disjoint.mono_left hs (Set.disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ hh
    exact Set.disjoint_left.1 h hz hh
  · rw [← k4]
    have e : markerPoint (c.part 0 r) = c.run (κ true * r) := by
      unfold markerPoint
      rw [N1_1.part_run c ⟨h0.le, h0'.le⟩ ⟨by norm_num, by norm_num⟩]
      congr 1; simp only [κ, ite_true]; ring
    have e' : (c.part 0 r).finish = c.run (κ false * r) := by
      rw [N31_6.finish_part]; congr 1; simp [κ]
    rw [← hcdef, e, e']
    exact ⟨fun hj => mem_iInter.1 hr (true, j) ⟨⟨h0.le, h0'.le⟩, hj⟩, fun hj => mem_iInter.1 hr (false, j) ⟨⟨h0.le, h0'.le⟩, hj⟩⟩

theorem traverses_part {P a : Curve} (hP : P.Simple) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (h : Traverses P a s t) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    Traverses P (a.part x y) s t := by
  obtain ⟨u, v, h1, h2, h3, rfl⟩ := h
  obtain ⟨x', y', k1, k2, k3, k4⟩ := part_of_part hP (hs.trans h1.le) h2 (h3.le.trans ht) hx hxy hy
  exact ⟨x', y', h1.trans_le k1, k2, k3.trans_lt h3, k4.symm⟩

/-- The contacts of a path with the rim of its region are thin. -/
theorem thin_contacts {S : SFan} (h : S.Ok) {y : Sph} (hy : y ∈ S.Y) : Thin ((S.P y).trace ∩ frontier S.R) := by
  have hP := h.simple y hy
  refine ⟨(isCompact_Icc.image (P222.continuous_run _)).isClosed.inter isClosed_frontier, fun c hc hh => ?_⟩
  obtain ⟨x, hx, z, hz, hne, rfl, -, -⟩ := sub_arc hc hP (hh.trans inter_subset_left)
  rw [trace_part_or hP hx hz hne] at hh
  have hm : min x z < max x z := by rcases lt_or_gt_of_ne hne with h | h <;> simp [h]
  obtain ⟨u, hu, huR⟩ := h.enters y hy _ _ (le_min hx.1 hz.1) hm (max_le hx.2 hz.2)
  exact (h.isOpen.frontier_eq ▸ (hh (mem_image_of_mem _ (Ioo_subset_Icc_self hu))).2).2 huR

/-- **A shortened marker is clean.** -/
theorem clean_of {S : SFan} (h : S.Ok) {Q : Set Sph} (hQ : Q ⊆ S.Y) (hf : ∀ y ∈ S.Y, ∀ r ∈ Ico (0 : ℝ) 1, ∃ q ∈ Q, (S.P y).run r ∈ (S.P q).trace) {a : Curve} (ha : a.Simple)
    (hL : a.trace ⊆ S.lay ∨ Disjoint a.trace S.lay) (hN : ∀ q ∈ Q, markerPoint a ∉ (S.P q).trace ∩ frontier S.R) (hY : markerPoint a ∉ S.Y) :
    ∀ y ∈ S.Y, markerPoint a ∈ (S.P y).trace → markerPoint a ∈ S.R ∧
      ∃ b, (b = a ∨ b = a.rev) ∧ ∀ y' ∈ S.Y, markerPoint a ∈ (S.P y').trace → UsesAnchor (S.P y') b := by
  intro y hy hm
  have hR : markerPoint a ∈ S.R := by
    obtain ⟨r, hr, e⟩ := hm
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h1 => hY (by
      rw [← e, h1]; show (S.P y).finish ∈ _; rw [h.finish y hy]; exact hy)
    obtain ⟨q, hq, hqm⟩ := hf y hy r ⟨hr.1, hr1⟩
    rw [e] at hqm
    exact (h.inside q (hQ hq) _ hqm).resolve_right fun hh => hN q hq ⟨hqm, hh⟩
  have mo : markerPoint a ∈ a.trace := image_mono Ioo_subset_Icc_self (marker_open a)
  refine ⟨hR, ?_⟩
  obtain ⟨g, hg, hgm⟩ := h.onE y hy _ hm hR
  have haL : a.trace ⊆ S.lay := hL.resolve_right fun hd => Set.disjoint_left.1 hd mo ⟨g, hg, hgm⟩
  have hag : a.trace ⊆ g.openTrace :=
    h.conn a.trace ((isPreconnected_Icc.image _ (P222.continuous_run a).continuousOn)) (fun z hz => haL hz) g hg ⟨_, mo, hgm⟩
  have hgs := (h.cross g hg).1
  obtain ⟨x, hx, z, hz, hne, e, -, -⟩ := sub_arc ha hgs (hag.trans (image_mono Ioo_subset_Icc_self))
  have key : ∀ b x z, 0 ≤ x → x < z → z ≤ 1 → b = g.part x z → ∀ y' ∈ S.Y, markerPoint a ∈ (S.P y').trace → UsesAnchor (S.P y') b := by
    rintro b x z hx hxz hz rfl y' hy' hm'
    obtain ⟨s, t, h0, h1, h2, h3⟩ := h.runs y' hy' g hg ⟨_, hm', hgm⟩
    obtain ⟨x', z', k1, k2, k3, k4⟩ := part_of_part (h.simple y' hy') h0 h1 h2 hx hxz hz
    exact ⟨x', z', h0.trans k1, k2, k3.trans h2, by rw [← k4, h3]⟩
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact ⟨a, Or.inl rfl, key a x z hx.1 hh hz.2 e⟩
  · exact ⟨a.rev, Or.inr rfl, key a.rev z x hz.1 hh hx.2 (by rw [e, N12_2Fin.rev_part])⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.shrink
#print axioms CriticalFK.P227.traverses_part
#print axioms CriticalFK.P227.thin_contacts
#print axioms CriticalFK.P227.clean_of
