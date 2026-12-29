import CriticalFK.P220Tree

/-! One disk around every compact set, small disks in every open set, and the smallest large
disk around a point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S10 P209 P202
variable {J : AuxiliaryField}

/-- Going towards infinity the loops become small. -/
theorem exists_deep (N : Nice J) : ∃ W₀ s₀, Occurs (walls false J) W₀ ∧ pole ∈ W₀.side s₀ ∧
    ∀ δ > 0, ∃ W s, Occurs (walls false J) W ∧ pole ∈ W.side s ∧ W.side s ⊆ W₀.side s₀ ∧
      W.loop.diameter < δ := by
  have hS := N.valid false
  have hp := N.noPole false
  obtain ⟨W₀, hW₀⟩ := N.nonempty
  obtain ⟨s₀, hs₀⟩ : ∃ s, pole ∈ W₀.side s := by
    have : pole ∈ W₀.side .left ∪ W₀.side (opp .left) := by
      rw [(opp_sides (valid_of hS hW₀) .left).union]; exact hp W₀ hW₀
    exact this.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  let D := {q : Wall × Side // Occurs (walls false J) q.1 ∧ pole ∈ q.1.side q.2}
  have hstep : ∀ q : D, ∃ q' : D, Child (walls false J) q.1.1 q.1.2 q'.1.1 q'.1.2 := fun q => by
    obtain ⟨Y, u, hY, hu⟩ := step_pole hS hp q.2.1 (N.thin _ q.2.1 _) q.2.2
    exact ⟨⟨(Y, u), hY.1.1, hu⟩, hY⟩
  choose f hf using hstep
  let q : ℕ → D := fun n => f^[n] ⟨(W₀, s₀), hW₀, hs₀⟩
  have hq : ∀ n, Child (walls false J) (q n).1.1 (q n).1.2 (q (n + 1)).1.1 (q (n + 1)).1.2 := fun n => by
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
theorem exists_large (N : Nice J) {K : Set ℂ} (hK : IsCompact K) :
    ∃ W s, IsDisk (walls false J) W s ∧ pt '' K ⊆ W.side s := by
  have hS := N.valid false
  obtain ⟨W₀, s₀, hW₀, hs₀, hdeep⟩ := exists_deep N
  have hv₀ := valid_of hS hW₀
  -- two points on the other side
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℂ, pt a ∈ W₀.side (opp s₀) ∧ pt b ∈ W₀.side (opp s₀) ∧ a ≠ b := by
    have ho : IsOpen (pt ⁻¹' W₀.side (opp s₀)) := (side_open hv₀ _).preimage pt_cont
    have hne : (pt ⁻¹' W₀.side (opp s₀)).Nonempty := by
      obtain ⟨x, hx⟩ := (opp_sides hv₀ s₀).connB.nonempty
      cases x using OnePoint.rec with
      | infty => exact ((opp_sides hv₀ s₀).disj.le_bot ⟨hs₀, hx⟩).elim
      | coe z => exact ⟨z, hx⟩
    obtain ⟨a, ha⟩ := hne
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
      · have hxb : pt b ≠ x := fun h => hab (pt_inj (hxa.trans h.symm))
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

theorem disk_mono {W Y : Wall} {s u : Side} (hW : W.Valid) (hY : Y.Valid)
    (h : Y.side u ⊆ W.side s) : disk Y u ⊆ disk W s := by
  have := closure_mono h
  rw [closure_side hW, closure_side hY] at this
  exact preimage_mono this

/-- Among the disks in a compact set, which come near `z` and are not near `z`, one is least. -/
theorem least_near (N : Nice J) {K : Set ℂ} (hK : IsCompact K) (z : ℂ) {r : ℝ} (hr : 0 < r)
    {P : Wall → Side → Prop} (hP : ∃ W s, P W s) (h1 : ∀ W s, P W s → IsDisk (walls false J) W s ∧
      disk W s ⊆ K ∧ (∃ w ∈ ball z (r / 2), w ∈ disk W s) ∧ ¬ disk W s ⊆ ball z r) :
    ∃ W s, P W s ∧ ∀ Y u, P Y u → Y.side u ⊆ W.side s → Y.side u = W.side s := by
  refine exists_least hP (fun W s h => (h1 W s h).1.1) ?_
  refine (large_finite (N.valid false) (N.noPole false) hK (half_pos hr)).subset ?_
  rintro n ⟨W, s, hn, h⟩
  obtain ⟨⟨hW, hs⟩, hWK, ⟨w, hw, hwd⟩, hnot⟩ := h1 W s h
  refine ⟨W, s, hn, hs, hWK, ?_⟩
  obtain ⟨y, hy, hyb⟩ := not_subset.1 hnot
  have h2 := dist_le_diam_of_mem (hK.isBounded.subset hWK) hy hwd
  rw [mem_ball] at hw
  rw [mem_ball, not_lt] at hyb
  linarith [dist_triangle y w z]

theorem child_disk {S : WallSystem} {W Y : Wall} {s u : Side} (hs : pole ∉ W.side s)
    (h : Child S W s Y u) : IsDisk S Y u := ⟨h.1.1, fun hp => hs (h.2 hp)⟩

theorem child_ne {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W Y : Wall} {s u : Side}
    (h : Child S W s Y u) : Y.side u ≠ W.side s := fun he => by
  obtain ⟨x, hx⟩ := (trace_connected (valid_of hS h.1.1)).nonempty
  exact (side_disj (valid_of hS h.1.1) u).le_bot ⟨he ▸ h.1.2.1 hx, hx⟩

/-- Every open set of the plane contains a closed disk of an ordinary wall. -/
theorem exists_small (N : Nice J) {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ W s, IsDisk (walls false J) W s ∧ disk W s ⊆ O := by
  have hS := N.valid false
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO z hz
  by_contra hcon
  push Not at hcon
  have hnot : ∀ W s, IsDisk (walls false J) W s → ¬ disk W s ⊆ ball z r := fun W s h h' =>
    hcon W s h (h'.trans hrO)
  obtain ⟨W₀, s₀, hD, hsub⟩ := exists_large N (isCompact_singleton (x := z))
  have hv₀ := valid_of hS hD.1
  have hK := disk_compact hv₀ (N.noPole false _ hD.1) hD.2
  obtain ⟨W, s, ⟨hW, hWK, w, hw, hws⟩, hmin⟩ := least_near N hK z hr
    (P := fun W s => IsDisk (walls false J) W s ∧ disk W s ⊆ disk W₀ s₀ ∧
      ∃ w ∈ ball z (r / 2), pt w ∈ W.side s)
    ⟨W₀, s₀, hD, Subset.rfl, z, mem_ball_self (half_pos hr), hsub ⟨z, rfl, rfl⟩⟩
    fun W s ⟨h1, h2, w, hw, h3⟩ => ⟨h1, h2, ⟨w, hw, Or.inl h3⟩, hnot W s h1⟩
  obtain ⟨v, hv, hvs, hvc⟩ := (N.thin W hW.1 s).2 _ isOpen_ball ⟨w, hw, hws⟩
  have h1 : ∃ Y u, Child (walls false J) W s Y u ∧ pt v ∈ Y.side u := by
    by_contra hno
    push Not at hno
    exact hvc (mem_gasket.2 ⟨subset_closure hvs, hno⟩)
  obtain ⟨Y, u, hY, hvY⟩ := h1
  exact child_ne hS hY (hmin Y u ⟨child_disk hW.2 hY,
    (disk_mono (valid_of hS hW.1) (valid_of hS hY.1.1) hY.2).trans hWK, v, hv, hvY⟩ hY.2)

/-- If no disk around `z` is inside `U`, there is a smallest disk around `z`, and `z` is on its
gasket. -/
theorem exists_home (N : Nice J) {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hno : ∀ W s, IsDisk (walls false J) W s → pt z ∈ W.side s → ¬ disk W s ⊆ U) :
    ∃ W s, IsDisk (walls false J) W s ∧ pt z ∈ W.side s ∧ pt z ∈ sideCarpet (walls false J) W s := by
  have hS := N.valid false
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨W₀, s₀, hD, hsub⟩ := exists_large N (isCompact_singleton (x := z))
  have hK := disk_compact (valid_of hS hD.1) (N.noPole false _ hD.1) hD.2
  obtain ⟨W, s, ⟨hW, hWK, hws⟩, hmin⟩ := least_near N hK z hr
    (P := fun W s => IsDisk (walls false J) W s ∧ disk W s ⊆ disk W₀ s₀ ∧ pt z ∈ W.side s)
    ⟨W₀, s₀, hD, Subset.rfl, hsub ⟨z, rfl, rfl⟩⟩
    fun W s ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨z, mem_ball_self (half_pos hr), Or.inl h3⟩,
      fun h => hno W s h1 h3 (h.trans hrU)⟩
  refine ⟨W, s, hW, hws, mem_gasket.2 ⟨subset_closure hws, fun Y u hY hzY => ?_⟩⟩
  exact child_ne hS hY (hmin Y u ⟨child_disk hW.2 hY,
    (disk_mono (valid_of hS hW.1) (valid_of hS hY.1.1) hY.2).trans hWK, hzY⟩ hY.2)

end CriticalFK.P220
