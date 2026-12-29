import CriticalFK.P212Contact
import CriticalFK.P212Image
import CriticalFK.P201Loops
import CriticalFK.P211Good

/-! P2206, part 1: **only finitely many loops of the full layer of a round disk are larger than ε** (`small_ae`), and the loops which reach from a compact set out of an open one are large (`few_reach`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal Classical
namespace CriticalFK.P2206
open S10

/-- A bounded open set lies in every disk which contains its rim. -/
theorem in_disk {V : Set ℂ} (hV : IsOpen V) (hb : Bornology.IsBounded V) {p : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : frontier V ⊆ closedBall p r) : V ⊆ closedBall p r := by
  intro z hz
  by_contra k
  obtain ⟨R, hR⟩ := hb.subset_closedBall p
  have hc : IsPreconnected (closedBall p r)ᶜ := (Lib.N15_5.isConnected_compl_closedBall_complex p hr).isPreconnected
  have h2 : p + ((max R r + 1 : ℝ) : ℂ) ∈ (closedBall p r)ᶜ ∩ Vᶜ := by
    have e : dist (p + ((max R r + 1 : ℝ) : ℂ)) p = max R r + 1 := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
      linarith [le_max_right R r]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := mem_closedBall.1 k; rw [e] at this; linarith [le_max_right R r]
    · have := mem_closedBall.1 (hR k); rw [e] at this; linarith [le_max_left R r]
  obtain ⟨w, hw, hwf⟩ := P211.meets_frontier hc hV ⟨z, k, hz⟩ ⟨_, h2⟩
  exact hw (h hwf)

/-- Points of the closed disk which are close on the sphere are close. -/
theorem close_of {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, dist (pt a) (pt b) ≤ δ → dist a b < ε := by
  have hc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  obtain ⟨K, hKd⟩ : ∃ K : Set (ℂ × ℂ), K = (closedBall 0 1 ×ˢ closedBall 0 1) ∩ {p | ε ≤ dist p.1 p.2} := ⟨_, rfl⟩
  have mk : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, ε ≤ dist a b → (a, b) ∈ K := fun a ha b hb h => by
    rw [hKd]; exact ⟨mem_prod.2 ⟨ha, hb⟩, h⟩
  have hK : IsCompact K := hKd ▸ ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const continuous_dist)
  have hf : ContinuousOn (fun p : ℂ × ℂ => dist (pt p.1) (pt p.2)) K := ((hc.comp continuous_fst).dist (hc.comp continuous_snd)).continuousOn
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun a ha b hb _ => ?_⟩
    by_contra k
    have h1 := mk a ha b hb (not_lt.1 k)
    rw [h] at h1; exact h1
  · obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn h hf
    have h0 : 0 < dist (pt p.1) (pt p.2) := dist_pos.2 fun e => by
      have h1 : ε ≤ dist p.1 p.2 := (hKd ▸ hp).2
      rw [P202.pt_inj e, dist_self] at h1; linarith
    refine ⟨_, half_pos h0, fun a ha b hb hd => ?_⟩
    by_contra k
    have : dist (pt p.1) (pt p.2) ≤ dist (pt a) (pt b) := isMinOn_iff.1 hm (a, b) (mk a ha b hb (not_lt.1 k))
    linarith

/-- Only finitely many cells are large. -/
def Small (c : ℝ) (h : Fld dWin) : Prop :=
  ∀ ε : ℝ, 0 < ε → {n | CellIndex dWin (fullLayer dWin c h) n ∧ ∃ z ∈ points (cell dWin (fullLayer dWin c h) n), ∃ w ∈ points (cell dWin (fullLayer dWin c h) n), ε < dist z w}.Finite

theorem small_ae (h1 : U6_1a) (c : ℝ) : ∀ᵐ h ∂gffLaw dWin (fun _ => c * heightGap), Small c h := by
  have hU := round_isJordanWindow
  have hUd := P212.isDirichlet_of_jordan hU
  have h2 := ae_of_ae_map (P212.full_map h1 hUd c).1.aemeasurable (h1.2.2.1 dWin hUd hU.2 (c * heightGap))
  filter_upwards [h2] with h hh ε hε
  obtain ⟨Γ, -, e, he⟩ := hh
  obtain ⟨δ, hδ, hcl⟩ := close_of (half_pos hε)
  have hf := (ST3.finite_large_occurrences Γ δ hδ).preimage (f := e) e.injective.injOn
  refine (hf.image Subtype.val).subset ?_
  rintro n ⟨hn, z, hz, w, hw, hzw⟩
  refine ⟨⟨n, hn⟩, ?_, rfl⟩
  show δ < diam (ST3.occurrenceLoop (e ⟨n, hn⟩)).trace
  rw [(he ⟨n, hn⟩).2]
  by_contra k
  set V := points (cell dWin (fullLayer dWin c h) n) with hVd
  have hVo : IsOpen V := (cell dWin (fullLayer dWin c h) n).isOpen
  have hVD : V ⊆ ball 0 1 := fun z hz => P212.pD.subset (P214.cell_subset _ _ _ hz).1
  have hVb : Bornology.IsBounded V := isBounded_ball.subset hVD
  have hVc : closure V ⊆ closedBall 0 1 := closure_minimal (hVD.trans ball_subset_closedBall) isClosed_closedBall
  obtain ⟨p, -, hp⟩ := P211.meets_frontier (isPreconnected_univ) hVo ⟨z, trivial, hz⟩ ⟨2, trivial, fun k => by
    have := mem_ball_zero_iff.1 (hVD k); norm_num at this⟩
  have hs : frontier V ⊆ closedBall p (ε / 2) := fun q hq => by
    refine mem_closedBall.2 (hcl q (hVc (frontier_subset_closure hq)) p (hVc (frontier_subset_closure hp)) ?_).le
    exact (dist_le_diam_of_mem (Bornology.IsBounded.all _) (P212.frontier_pt hq) (P212.frontier_pt hp)).trans (not_lt.1 k)
  have hin := in_disk hVo hVb (half_pos hε).le hs
  have := dist_triangle_right z w p
  have a := mem_closedBall.1 (hin hz)
  have b := mem_closedBall.1 (hin hw)
  linarith

/-- **Few cells reach, in a chart, from a compact set out of an open one.** -/
theorem few_reach {c : ℝ} {h : Fld dWin} (hS : Small c h) {f : ℂ → Sph} (hf : Continuous f) {P Q : Set Sph} (hPQ : closure P ⊆ Q) (hQ : IsOpen Q) :
    {n | CellIndex dWin (fullLayer dWin c h) n ∧ (closure (f '' points (cell dWin (fullLayer dWin c h) n)) ∩ P).Nonempty ∧ ¬ closure (f '' points (cell dWin (fullLayer dWin c h) n)) ⊆ Q}.Finite := by
  have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ f ⁻¹' closure P) := (isCompact_closedBall _ _).inter_right (isClosed_closure.preimage hf)
  obtain ⟨ε, hε, hs⟩ := hK.exists_thickening_subset_open (hQ.preimage hf) fun x hx => hPQ hx.2
  refine (hS (ε / 2) (half_pos hε)).subset ?_
  rintro n ⟨hn, ⟨y, hy, hyP⟩, hnQ⟩
  refine ⟨hn, ?_⟩
  obtain ⟨y', hy', hyQ⟩ := not_subset.1 hnQ
  set V := points (cell dWin (fullLayer dWin c h) n) with hVd
  have hVD : V ⊆ ball 0 1 := fun z hz => P212.pD.subset (P214.cell_subset _ _ _ hz).1
  have hVc : closure V ⊆ closedBall 0 1 := closure_minimal (hVD.trans ball_subset_closedBall) isClosed_closedBall
  have hcc : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hVc
  have hcl : closure (f '' V) ⊆ f '' closure V := closure_minimal (image_mono subset_closure) (hcc.image hf).isClosed
  obtain ⟨x, hx, rfl⟩ := hcl hy
  obtain ⟨x', hx', rfl⟩ := hcl hy'
  have hd : ε ≤ dist x' x := by
    by_contra k
    exact hyQ (hs (mem_thickening_iff.2 ⟨x, ⟨hVc hx, subset_closure hyP⟩, not_le.1 k⟩))
  by_contra! k
  have h0 : (x', x) ∈ closure (V ×ˢ V) := by rw [closure_prod_eq]; exact ⟨hx', hx⟩
  have := closure_minimal (t := {p : ℂ × ℂ | dist p.1 p.2 ≤ ε / 2}) (fun p hp => k p.1 hp.1 p.2 hp.2) (isClosed_le continuous_dist continuous_const) h0
  change dist x' x ≤ ε / 2 at this
  linarith

end CriticalFK.P2206
#print axioms CriticalFK.P2206.small_ae
#print axioms CriticalFK.P2206.few_reach
