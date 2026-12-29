import CriticalFK.P357Shrink

/-! Every compact set of the plane lies in a bounded side of a wall, for both parities (the argument of
P220 for the ordinary walls, written for any valid system with thin carpets). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P357
open S10 P209 P202 P220
variable {p : Bool} {S : WallSystem}

/-- Going towards infinity the loops become small. -/
theorem exists_deep (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    (hne : ∃ W, Occurs S W) (ht : ∀ W, Occurs S W → ∀ s, ThinCarpet S W s) : ∃ W₀ s₀, Occurs S W₀ ∧ pole ∈ W₀.side s₀ ∧
    ∀ δ > 0, ∃ W s, Occurs S W ∧ pole ∈ W.side s ∧ W.side s ⊆ W₀.side s₀ ∧
      W.loop.diameter < δ := by
  obtain ⟨W₀, hW₀⟩ := hne
  obtain ⟨s₀, hs₀⟩ : ∃ s, pole ∈ W₀.side s := by
    have : pole ∈ W₀.side .left ∪ W₀.side (opp .left) := by
      rw [(opp_sides (valid_of hS hW₀) .left).union]; exact hp W₀ hW₀
    exact this.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  let D := {q : Wall × Side // Occurs S q.1 ∧ pole ∈ q.1.side q.2}
  have hstep : ∀ q : D, ∃ q' : D, Child S q.1.1 q.1.2 q'.1.1 q'.1.2 := fun q => by
    obtain ⟨Y, u, hY, hu⟩ := step_pole hS hp q.2.1 (ht _ q.2.1 _) q.2.2
    exact ⟨⟨(Y, u), hY.1.1, hu⟩, hY⟩
  choose f hf using hstep
  let q : ℕ → D := fun n => f^[n] ⟨(W₀, s₀), hW₀, hs₀⟩
  have hq : ∀ n, Child S (q n).1.1 (q n).1.2 (q (n + 1)).1.1 (q (n + 1)).1.2 := fun n => by
    have : q (n + 1) = f (q n) := Function.iterate_succ_apply' f n _
    rw [this]; exact hf _
  have hanti : Antitone fun n => (q n).1.1.side (q n).1.2 := antitone_nat_of_succ_le fun n => (hq n).2
  have hlt : ∀ a b, a < b → (q b).1.1.loop.trace ⊆ (q a).1.1.side (q a).1.2 := fun a b hab => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    exact (hq (a + c)).1.2.1.trans (hanti (Nat.le_add_right a c))
  refine ⟨W₀, s₀, hW₀, hs₀, fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose k hk using fun n => (q n).2.1
  have hinj : Function.Injective k := by
    have key : ∀ a b, a < b → k a ≠ k b := fun a b hab he => by
      have h1 : (q a).1.1 = (q b).1.1 := by
        have := hk a; rw [he, hk b] at this; exact (Option.some.inj this).symm
      obtain ⟨x, hx⟩ := (trace_connected (valid_of hS (q b).2.1)).nonempty
      exact (side_disj (valid_of hS (q a).2.1) _).le_bot ⟨hlt a b hab hx, h1 ▸ hx⟩
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · exact (key a b h he).elim
    · exact h
    · exact (key b a h he.symm).elim
  refine Set.infinite_range_of_injective hinj ((hS.2.2.1 δ hδ).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨_, hk n, hcon _ _ (q n).2.1 (q n).2.2 (hanti (Nat.zero_le n))⟩

/-- Every compact set of the plane lies in one disk of an ordinary wall. -/
theorem exists_large (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    (hne : ∃ W, Occurs S W) (ht : ∀ W, Occurs S W → ∀ s, ThinCarpet S W s) {K : Set ℂ} (hK : IsCompact K) :
    ∃ W s, IsDisk S W s ∧ pt '' K ⊆ W.side s := by
  obtain ⟨W₀, s₀, hW₀, hs₀, hdeep⟩ := exists_deep hS hp hne ht
  have hv₀ := valid_of hS hW₀
  -- two points on the other side
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℂ, pt a ∈ W₀.side (opp s₀) ∧ pt b ∈ W₀.side (opp s₀) ∧ a ≠ b := by
    have ho : IsOpen (pt ⁻¹' W₀.side (opp s₀)) := (side_open hv₀ _).preimage pt_cont
    have hne' : (pt ⁻¹' W₀.side (opp s₀)).Nonempty := by
      obtain ⟨x, hx⟩ := (opp_sides hv₀ s₀).connB.nonempty
      cases x using OnePoint.rec with
      | infty => exact ((opp_sides hv₀ s₀).disj.le_bot ⟨hs₀, hx⟩).elim
      | coe z => exact ⟨z, hx⟩
    obtain ⟨a, ha⟩ := hne'
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 ho a ha
    refine ⟨a, a + (r / 2 : ℝ), ha, hrb ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · intro h
      have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h
      have := Complex.ofReal_eq_zero.1 this
      linarith
  obtain ⟨R, hR⟩ := ((hK.isBounded.union (Bornology.isBounded_singleton (x := a)))).subset_closedBall 0
  have hR0 : 0 ≤ R := (norm_nonneg a).trans (mem_closedBall_zero_iff.1 (hR (Or.inr rfl)))
  -- a small neighbourhood of every point has a connected complement with infinity and one of
  -- the two points, or it is the outside of a ball
  have hcap : ∀ x : Sph, ∃ U : Set Sph, IsOpen U ∧ x ∈ U ∧ IsPreconnected Uᶜ ∧
      ((pole ∉ U ∧ (pt a ∉ U ∨ pt b ∉ U)) ∨ U = (pt '' closedBall 0 R)ᶜ) := fun x => by
    by_cases hx : x = pole
    · refine ⟨(pt '' closedBall 0 R)ᶜ, ((isCompact_closedBall _ _).image pt_cont).isClosed.isOpen_compl,
        ?_, ?_, Or.inr rfl⟩
      · rw [hx]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
      · rw [compl_compl]
        exact (convex_closedBall _ _).isPreconnected.image _ pt_cont.continuousOn
    · by_cases hxa : pt a = x
      · have hxb : pt b ≠ x := fun h => hab (P220.pt_inj (hxa.trans h.symm))
        obtain ⟨U, h1, h2, h3, h4, h5⟩ := exists_cap (Ne.symm hx) hxb
        exact ⟨U, h1, h2, h3, Or.inl ⟨h4, Or.inr h5⟩⟩
      · obtain ⟨U, h1, h2, h3, h4, h5⟩ := exists_cap (Ne.symm hx) hxa
        exact ⟨U, h1, h2, h3, Or.inl ⟨h4, Or.inl h5⟩⟩
  choose U hUo hxU hUc hU using hcap
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set ST3.Sphere)) (c := U)
    isCompact_univ hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨W, s, hW, hs, hsub, hd⟩ := hdeep δ hδ
  have hv := valid_of hS hW
  have hopp : W₀.side (opp s₀) ⊆ W.side (opp s) := by
    intro x hx
    have h1 : x ∉ W.side s ∪ W.loop.trace := by
      rw [← closure_side hv]
      intro h
      have h2 := closure_mono hsub h
      rw [closure_side hv₀] at h2
      exact h2.elim (fun h3 => (opp_sides hv₀ s₀).disj.le_bot ⟨h3, hx⟩)
        fun h3 => (side_disj hv₀ _).le_bot ⟨hx, h3⟩
    have h2 : x ∈ W.side s ∪ W.side (opp s) := by
      rw [(opp_sides hv s).union]; exact fun h => h1 (Or.inr h)
    exact h2.resolve_left fun h => h1 (Or.inl h)
  have hpo : pole ∉ W.side (opp s) := fun h => (opp_sides hv s).disj.le_bot ⟨hs, h⟩
  refine ⟨W, opp s, ⟨hW, hpo⟩, ?_⟩
  obtain ⟨x, hx⟩ := (trace_connected hv).nonempty
  obtain ⟨i, hi⟩ := hball x (mem_univ _)
  have hWU : W.loop.trace ⊆ U i := fun y hy => hi <| by
    rw [mem_ball]
    exact (dist_le_diam_of_mem (P39.traceCompact W.loop).isCompact.isBounded hy hx).trans_lt hd
  have hdU : Disjoint (U i)ᶜ W.loop.trace := (disjoint_compl_left (a := U i)).mono_right hWU
  rcases hU i with ⟨h1, h2⟩ | h2
  · exfalso
    have h3 := sub_side hv (hUc i) hdU ⟨pole, h1, hs⟩
    rcases h2 with h2 | h2
    · exact (opp_sides hv s).disj.le_bot ⟨h3 h2, hopp ha⟩
    · exact (opp_sides hv s).disj.le_bot ⟨h3 h2, hopp hb⟩
  · have h3 := sub_side (s := opp s) hv (hUc i) hdU
      ⟨pt a, by rw [h2, compl_compl]; exact ⟨a, hR (Or.inr rfl), rfl⟩, hopp ha⟩
    refine Subset.trans ?_ h3
    rw [h2, compl_compl]
    exact image_mono fun z hz => hR (Or.inl hz)

/-- The carpets of the walls of a good field are thin. -/
theorem thin {J : AuxiliaryField} (hJ : P209.Nice J) {p : Bool} (hM : More p J) {W : Wall}
    (hW : Occurs (walls p J) W) (s : Side) : ThinCarpet (walls p J) W s := by
  have e : pt ⁻¹' sideCarpet (walls p J) W s = (lyr J W s).trace := by
    ext z
    rw [mem_trace hJ hW, sideCarpet_eq (hJ.valid p) hW]; rfl
  refine ⟨by rw [e]; exact hM.bdd W hW s, fun O hO ⟨z, hz, hzs⟩ => ?_⟩
  by_contra hcon
  push Not at hcon
  have hO' : IsOpen (O ∩ pt ⁻¹' W.side s) := hO.inter ((side_open (valid_of (hJ.valid p) hW) s).preimage pt_cont)
  have h0 := hO'.measure_pos volume ⟨z, hz, hzs⟩
  refine h0.ne' (measure_mono_null (fun w hw => ?_) (hJ.null p W hW s))
  refine ⟨?_, ?_⟩
  · rw [← e]; exact hcon w hw.1 hw.2
  · rw [points_sideWindow (valid_of (hJ.valid p) hW)]; exact hw.2

/-- **A large bounded side.** -/
theorem large_side {J : AuxiliaryField} (hJ : P209.Nice J) {p : Bool} (hM : More p J) {K : Set ℂ} (hK : IsCompact K) :
    ∃ W s, Occurs (walls p J) W ∧ pole ∉ W.side s ∧ pt '' K ⊆ W.side s := by
  obtain ⟨W, s, h, h'⟩ := exists_large (hJ.valid p) (hJ.noPole p) (hJ.nonempty p) (fun W hW s => thin hJ hM hW s) hK
  exact ⟨W, s, h.1, h.2, h'⟩

end CriticalFK.P357
