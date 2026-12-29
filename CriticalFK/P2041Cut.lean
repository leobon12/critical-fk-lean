import CriticalFK.P2041One

/-! P2041, part 3: **the arc of the rim at a cut** (`arc_out`). A target i passes to the piece which the branch (n,j) cuts off at the time u. If i lies outside an open set G around the point
x = track u, there is a connected part K of the rim in the closure of G, from x to the frontier of G, whose targets all pass to the piece. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open S07 (branchPath sidePath sideJump IsJump)
open P1862 (marks filling br Stay between)
open P1905 (hgt lab low)
open P1552 P1553
open P1991 (Good1 Down Passes rimSet Rim)

theorem total {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s) : (ν univ).toReal = s := by
  obtain ⟨-, h1, -⟩ := H
  rw [h1]; exact ENNReal.toReal_ofReal hs.le

theorem arc_out {r : P1832.Tour} {n : ℕ} (G : Good1 r n) {j i : ℕ} {σ : S07.Side} {u : ℝ≥0} (hd : Down r.2 n j σ u) (hp : Passes r.2 n j σ u i) {A : Set Sph} (hA : IsOpen A)
    (hx : track r.2 n j u ∈ A) (hi : aim r.2 n i ∉ A) :
    ∃ K ⊆ rimSet r.2 n, K ⊆ closure A ∧ IsPreconnected K ∧ track r.2 n j u ∈ K ∧ (K \ A).Nonempty ∧ ∀ l, aim r.2 n l ∈ K → Passes r.2 n j σ u l := by
  have R := G.rim
  set m := marks r n with hm
  set c := P1862.height r n
  set J := filling r n
  set e := (K13.quantum r.2.1 n).embed with he
  obtain ⟨M, hM, H⟩ := R.len
  have hj : IsJump (branchPath (br m c J j)) (u,σ) := ⟨hd.1, hd.2.1, hd.2.2.ne⟩
  have hS : Stay m c J j (u,σ) i := by cases σ <;> exact hp
  have ht : S07.completedTrunk (br m c J j) u = lab (m.1.2.2 : Measure ℂ) M (m.2.2 j) σ (sidePath (branchPath (br m c J j)) σ u) := by
    rw [← total hM H]; exact at_cut R hj hd.2.2 hS
  have htr : track r.2 n j u = e (lab (m.1.2.2 : Measure ℂ) M (m.2.2 j) σ (sidePath (branchPath (br m c J j)) σ u)) := by
    rw [← ht]
    exact congrArg e (S07.completedTrunk_before (br m c J j) u hd.2.1).symm
  set ν : Measure ℂ := (m.1.2.2 : Measure ℂ)
  set y := m.2.2 j with hy
  set a := sidePath (branchPath (br m c J j)) σ u with ha
  have be : ∀ l, between m j σ l = hgt ν y σ (m.2.2 l) := fun l => by cases σ <;> rfl
  have hy1 : ‖y‖ = 1 := R.circle j
  obtain ⟨τ, S⟩ := R.split
  have hij : j ≠ i := (S.of_stay j i _ hj hS).1
  have a0 : 0 < a := (P2005.side_floor (S.corner j) σ hd.2.1).trans_le
    (csInf_le ⟨0, by rintro _ ⟨q, -, rfl⟩; exact P1904.side_nonneg (S.corner j) σ q⟩ ⟨u, self_mem_Iic, rfl⟩)
  obtain ⟨g1, g2⟩ := P1905.lab_hgt hM H hy1 σ (R.circle i) (fun h => hij (R.inj h).symm)
  set b := hgt ν y σ (m.2.2 i) with hb
  have hab : a < b := by rw [hb, ← be]; exact hS.1
  let φ : ℝ → Sph := fun h => e (lab ν M y σ h)
  have hφ : Continuous φ := G.cont.comp (P1905.lab_cont hM H hy1 σ)
  have hφb : φ b ∉ A := by show e (lab ν M y σ b) ∉ A; rw [g2]; exact hi
  have hφa : φ a ∈ A := by show e _ ∈ A; rw [← htr]; exact hx
  -- the first exit
  let T : Set ℝ := Icc a b ∩ φ ⁻¹' Aᶜ
  have hT : IsClosed T := isClosed_Icc.inter (hA.isClosed_compl.preimage hφ)
  have hTn : T.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, hφb⟩
  have hTb : BddBelow T := ⟨a, fun q hq => hq.1.1⟩
  obtain ⟨⟨t1, t2⟩, t3⟩ := hT.csInf_mem hTn hTb
  set t := sInf T
  have hat : a < t := lt_of_le_of_ne t1 fun h => t3 (by rw [← h]; exact hφa)
  have hin : ∀ q ∈ Ico a t, φ q ∈ A := fun q hq => by
    by_contra h
    exact absurd (csInf_le hTb ⟨⟨hq.1, hq.2.le.trans t2⟩, h⟩) (not_le.2 hq.2)
  refine ⟨φ '' Icc a t, ?_, ?_, isPreconnected_Icc.image _ hφ.continuousOn, ⟨a, ⟨le_rfl, t1⟩, htr.symm⟩, ⟨φ t, ⟨t, ⟨t1, le_rfl⟩, rfl⟩, t3⟩, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨_, P1905.lab_unit hy1 σ q, rfl⟩
  · have h1 : Icc a t = closure (Ico a t) := (closure_Ico hat.ne).symm
    rw [h1]
    refine (image_closure_subset_closure_image hφ).trans (closure_mono ?_)
    rintro _ ⟨q, hq, rfl⟩; exact hin q hq
  · rintro l ⟨q, hq, h⟩
    have hq0 : q ∈ Ioo 0 M := ⟨a0.trans_le hq.1, (hq.2.trans t2).trans_lt g1.2⟩
    have hl : lab ν M y σ q = m.2.2 l := G.inj (mem_closedBall_zero_iff.2 (P1905.lab_unit hy1 σ q).le) (mem_closedBall_zero_iff.2 (R.circle l).le) h
    have h2 : between m j σ l = q := by rw [be, ← hl]; exact P1905.hgt_lab hM H hy1 σ hq0
    have hjl : l ≠ j := by
      rintro rfl
      rw [P1904.between_self hM H (R.circle l)] at h2
      exact hq0.1.ne h2
    have hne : q ≠ a := by
      rintro rfl
      refine R.off l j hjl.symm u hd.2.1 ?_
      rw [ht]; exact hl
    have hS' : Stay m c J j (u,σ) l := by
      refine ⟨?_, ?_⟩
      · show a < between m j σ l; rw [h2]; exact lt_of_le_of_ne hq.1 hne.symm
      · refine lt_of_le_of_lt ?_ hS.2
        show between m j σ l ≤ between m j σ i
        rw [h2, be]; exact hq.2.trans t2
    cases σ <;> exact hS'

end CriticalFK.P2041
#print axioms CriticalFK.P2041.arc_out
