import CriticalFK.P730Site
import MoT.S15B2B

/-! P730, part 5: next to the first mark there are points of loops which are met later. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P730
open P25 S44 P468

variable {ω : Om} {ψ : HField} {g : S05.Geometry} {s : Side} {σ : List ℕ} {k : ℕ} (S : Site ω ψ g s σ k)
  {r u : ℝ≥0} (P : Place ω ψ s σ r) (L : Last g r u)
include S P

/-- A loop in a next bead is met strictly later. -/
theorem Site.next_later {k' j n : ℕ} (hk' : ω ∈ cuttingTree.ex (beadAddress s (k' :: σ)))
    (hj : ω ∈ cuttingTree.ex ((s, j) :: beadAddress s (k' :: σ)))
    (hd : filling ψ n = V (cuttingTree.ch ((s, j) :: beadAddress s (k' :: σ)) ω)) : r < contact ψ n := by
  have hgd := cuttingTree_ok.gd (beadAddress s σ) ω
  have h1 := old_loop_contact S.loops S.geom S.pock (List.cons_ne_nil _ _) hj hd
  rw [(old_disk_marks (List.cons_ne_nil _ _) S.geom hj).1] at h1
  have hk : ω ∈ cuttingTree.ex ((s.opp, k') :: beadAddress s σ) := by
    simpa only [beadAddress, ite_eq_right S.ne] using hk'
  have hoks := bead_child_occupied hk
  have hw : s.opp.select (beadLeft s σ) (beadRight s σ) < avoid 4 := by
    cases s <;> simp [P289.avoid4, beadLeft, beadRight, S.ne, Side.select, Side.opp]
  obtain ⟨hf, -⟩ := ((S.geom s σ).many s.opp hw).2.1 _ hoks.1.1 hoks.1.2.1
  have hq := hoks.1.1
  set q := pk (beadLeft s σ) (beadRight s σ) s.opp k' (ω (beadAddress s σ)) with hqd
  have h2 : cuttingTree.ch (beadAddress s (k' :: σ)) ω (IGBlueprint.pt 0) =
      bt ω s σ ((ω (beadAddress s σ)).run q.first) := by
    rw [beadAddress, ite_eq_right S.ne, bead_child_chart, kd_eq hoks]
    exact congrArg _ hq.2.2.2.2.1.1.2.1
  rw [h2] at h1
  have hcl : (ω (beadAddress s σ)).run q.first ∈ closure half :=
    (S.geom s σ).chord.2.2 (N9_8.run_mem_trace _ _)
  have h3 : IGBlueprint.pt (trunkAt ψ (contact ψ n)) ∈ closure (bt ω s σ '' half) := by
    rw [h1, hgd.closure_image subset_closure]; exact mem_image_of_mem _ hcl
  refine lt_of_le_of_ne (P.bank _ h3).1 fun he => ?_
  rw [← he, P.tip] at h1
  have h4 := hgd.inj (frontier_subset_closure S26B.ends_frontier.1) hcl h1
  have h5 : (ω (beadAddress s σ)).run 0 = IGBlueprint.pt 0 := (S.geom s σ).chord.1
  have h6 := (S.geom s σ).simple ⟨le_rfl, zero_le_one⟩ ⟨hq.1, hq.2.1.le.trans hq.2.2.1⟩ (h5.trans h4)
  exact hf.ne h6

/-- Points of the line of the bead close to the first mark, off the line, in the chart of the disk. -/
theorem Site.near {ε : ℝ} (hε : 0 < ε) : ∃ x : ℝ, |x| < ε ∧ ∃ t,
    (ω (beadAddress s σ)).run t ∈ half ∧ ct ω s σ k (realPt x) = bt ω s σ ((ω (beadAddress s σ)).run t) := by
  obtain ⟨q, hq, hs, h0, h1, -, he⟩ := S.pocket
  have hb := hq.2.2.2.2.2.2.2.1
  have hbank : bank q.chart s.opp = (ω (beadAddress s σ)).run '' Ioo 0 1 := by
    have h := N15_1.openTrace_part' (S.geom s σ).simple hq.1 hq.2.1 hq.2.2.1
    rw [hs] at hb
    rw [hb, Pocket.arc, h, h0, h1]
  have hm : (ω (beadAddress s σ)).run 0 = q.chart (IGBlueprint.pt 0) := by
    rw [hq.2.2.2.2.1.1.2.1, h0]
  obtain ⟨v, hv⟩ := S28C1.runs_along (gd_strip (gd_chart hq).1) (S.geom s σ).simple le_rfl
    zero_lt_one le_rfl hm hbank
  have hv1 : v (ε / 2) ∈ Ioo (0 : ℝ) 1 := hv.2.2.2.2.2.1 ▸ mem_image_of_mem v (half_pos hε)
  obtain ⟨t, ht, hth⟩ := S15B2.exists_inside ⟨(S.geom s σ).simple, (S.geom s σ).chord⟩ (S.geom s σ).null le_rfl hv1.1 hv1.2.le
  obtain ⟨y, hy, rfl⟩ : t ∈ v '' Ioi 0 := by
    rw [hv.2.2.2.2.2.1]; exact ⟨ht.1, ht.2.trans hv1.2⟩
  have hy0 : 0 < y := hy
  have hlt : y < ε / 2 := (hv.2.2.2.2.1.lt_iff_lt hy (half_pos hε)).1 ht.2
  refine ⟨s.opp.sign * y, ?_, v y, hth, ?_⟩
  · have : |s.opp.sign * y| = y := by
      cases s <;> simp [Side.sign, Side.opp, abs_of_pos hy0]
    rw [this]; linarith
  · rw [he]
    exact congrArg _ (hv.2.2.2.2.2.2 y hy0)

include L
theorem Site.fresh {ε : ℝ} (hε : 0 < ε) : ∃ x : ℝ, |x| < ε ∧ localCoord (ct ω s σ k) x ∈ H ∧
    localCoord (ct ω s σ k) x ∉ g.full '' Icc 0 u := by
  obtain ⟨x, hx, t, ht, he⟩ := S.near P hε
  obtain ⟨k', hk', hm⟩ := bead_curve_inner S.ne S.geom S.pock S.occ.1 (N9_8.run_mem_trace _ t) ht
  obtain ⟨j, hj⟩ := exists_old_disk S.geom S.pock hk'
  have heven : Even (k' :: σ).length := by
    simpa only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd] using S.odd
  obtain ⟨n, hn, hd, -⟩ := even_old_met S.loops S.geom S.pock (List.cons_ne_nil _ _) heven hj
  have hc := S.next_later P hk' hj hd
  have hbar : (x : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
  have hr : localCoord (ct ω s σ k) x ∈ ring ψ n := by
    rw [ring, hd]
    apply (pt_frontier_cs _ _).1
    rw [old_disk_frontier (List.cons_ne_nil _ _) S.geom hj, ← S.fin hbar]
    change ct ω s σ k (realPt x) ∈ _
    rw [he]
    exact image_mono (subset_closure.trans subset_union_right) hm
  refine ⟨x, hx, S.ring_sub hn hr, ?_⟩
  rintro ⟨t', ht', he'⟩
  rcases L.past S.tour ht'.2 with ⟨c, hc', h⟩ | ⟨m, hm, hc', h⟩
  · exact (contact_le (n := n) (h ▸ he'.symm ▸ hr)).not_gt (hc'.trans_lt hc)
  · by_cases hne : m = n
    · subst m; exact hc.not_ge hc'
    · exact disjoint_left.1 (S.dis m n hm hn hne) h (he'.symm ▸ hr)

end CriticalFK.P730

#print axioms CriticalFK.P730.Site.fresh
