import CriticalFK.P1902Stop
import CriticalFK.P1862Plan
import CriticalFK.P231CallersOf
import CriticalFK.P1853Seen
import CriticalFK.P223Transit

/-! P1902: **few regions, integer heights** (`P1862.Gap3`). Only finitely many walls lie between the central wall and a given open set: a small loop
has the open set and the central loop on one side. In one side the addresses over the open set are the prefixes of one address, of bounded length
(`P1902Stop`). The region of a caller is its window, up to the pole. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1902
open S10 P214 P202

/-- An open set of the sphere which is not empty contains two points of the plane. -/
theorem open_two {I : Set Sph} (hI : IsOpen I) (hne : I.Nonempty) : ∃ a b : ℂ, pt a ∈ I ∧ pt b ∈ I ∧ a ≠ b := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, ha, ⟨a, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) x) _ hI hx
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (hI.preimage OnePoint.continuous_coe) a ha
  refine ⟨a, a + (r / 2 : ℝ), ha, hrb ?_, fun h => ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  · have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h
    have := Complex.ofReal_eq_zero.1 h0
    linarith

/-- **Finitely many walls separate an open set from a loop.** -/
theorem walls_finite {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {I T : Set Sph} (hI : I.Nontrivial) (hT : T.Nontrivial) :
    {n | ∃ W s, S n = some W ∧ I ⊆ W.side s ∧ Disjoint T (W.side s)}.Finite := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := hI
  obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := hT
  have hcap : ∀ x : Sph, ∃ U : Set Sph, IsOpen U ∧ x ∈ U ∧ IsPreconnected Uᶜ ∧ (I ∩ Uᶜ).Nonempty ∧ (T ∩ Uᶜ).Nonempty := fun x => by
    obtain ⟨a, haI, hax⟩ : ∃ a ∈ I, a ≠ x := by
      by_cases h : a₁ = x
      · exact ⟨a₂, ha₂, fun h' => ha (h.trans h'.symm)⟩
      · exact ⟨a₁, ha₁, h⟩
    obtain ⟨b, hbT, hbx⟩ : ∃ b ∈ T, b ≠ x := by
      by_cases h : b₁ = x
      · exact ⟨b₂, hb₂, fun h' => hb (h.trans h'.symm)⟩
      · exact ⟨b₁, hb₁, h⟩
    obtain ⟨U, h1, h2, h3, h4, h5⟩ := P202.exists_cap hax hbx
    exact ⟨U, h1, h2, h3, ⟨a, haI, h4⟩, ⟨b, hbT, h5⟩⟩
  choose U hUo hxU hUc hUI hUT using hcap
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set ST3.Sphere)) (c := U)
    isCompact_univ hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  refine (hS.2.2.1 δ hδ).subset ?_
  rintro n ⟨W, s, hW, hIW, hTW⟩
  refine ⟨W, hW, ?_⟩
  by_contra hd
  push Not at hd
  have hv := valid_of hS ⟨n, hW⟩
  obtain ⟨x, hx⟩ := (trace_connected hv).nonempty
  obtain ⟨i, hi⟩ := hball x (mem_univ _)
  have hWU : W.loop.trace ⊆ U i := fun y hy => hi <| by
    rw [mem_ball]
    exact (dist_le_diam_of_mem (P39.traceCompact W.loop).isCompact.isBounded hy hx).trans_lt hd
  obtain ⟨a, haI, haU⟩ := hUI i
  obtain ⟨b, hbT, hbU⟩ := hUT i
  have h3 := sub_side hv (hUc i) ((disjoint_compl_left (a := U i)).mono_right hWU) ⟨a, haU, hIW haI⟩
  exact disjoint_left.1 hTW hbT (h3 hbU)

/-- A set of the sphere is known from its part in the plane, up to the pole. -/
theorem lifts_finite (X : Set ℂ) : {R : Set Sph | pt ⁻¹' R = X}.Finite := by
  refine (Set.toFinite {pt '' X, insert pole (pt '' X)}).subset fun R hR => ?_
  obtain rfl : pt ⁻¹' R = X := hR
  by_cases hp : pole ∈ R
  · right
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun _ => Or.inl rfl, fun _ => hp⟩
    | coe z => exact ⟨fun h => Or.inr ⟨z, h, rfl⟩, fun h => h.elim (fun h => absurd h (OnePoint.coe_ne_infty z)) fun ⟨w, hw, e⟩ => e ▸ hw⟩
  · left
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun h => absurd h hp, fun ⟨w, _, e⟩ => absurd e (OnePoint.coe_ne_infty w)⟩
    | coe z => exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, e⟩ => e ▸ hw⟩

/-- In one side there are finitely many windows over an open set. -/
theorem side_finite {J : AuxiliaryField} {W : Wall} {s : Side} (h : WallStop J W s) {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) :
    {R : Set Sph | ∃ a, (P231.swp J W s a).present = true ∧ O ⊆ points (P231.swp J W s a).domain ∧
      pt ⁻¹' R = points (P231.swp J W s a).domain}.Finite := by
  obtain ⟨N, hN⟩ := bounded_length h hO hne
  obtain ⟨x, hx⟩ := hne
  have key : ∀ k, {R : Set Sph | ∃ a, a.length = k ∧ (P231.swp J W s a).present = true ∧ O ⊆ points (P231.swp J W s a).domain ∧
      pt ⁻¹' R = points (P231.swp J W s a).domain}.Finite := fun k => by
    rcases Set.eq_empty_or_nonempty {R : Set Sph | ∃ a, a.length = k ∧ (P231.swp J W s a).present = true ∧
      O ⊆ points (P231.swp J W s a).domain ∧ pt ⁻¹' R = points (P231.swp J W s a).domain} with h0 | ⟨R, a, ha, hp, hs, -⟩
    · rw [h0]; exact Set.finite_empty
    · refine (lifts_finite (points (P231.swp J W s a).domain)).subset ?_
      rintro R' ⟨b, hb, hp', hs', e⟩
      have hab : a = b := by
        rcases P223.fold_prefix a b _ hp hp' x (hs hx) (hs' hx) with h1 | h1
        · exact h1.eq_of_length (ha.trans hb.symm)
        · exact (h1.eq_of_length (hb.trans ha.symm)).symm
      subst hab
      exact e
  refine ((Set.finite_Iic N).biUnion fun k _ => key k).subset ?_
  rintro R ⟨a, hp, hs, e⟩
  exact mem_biUnion (show a.length ∈ Iic N from hN a hp hs) ⟨a, rfl, hp, hs, e⟩

open K13 P1832 P1862

/-- **Finitely many regions around an open set.** -/
theorem few_of {r : Tour} (hF : P231.Fair r.2.1.1.1) (hW : ∀ W, Occurs (walls false r.2.1.1.1) W → ∀ s, WallStop r.2.1.1.1 W s)
    (hr : Realizes r.1 r.2) {I : Set Sph} (hI : IsOpen I) (hne : I.Nonempty) :
    {R | ∃ n, Met r.2.1 n ∧ I ⊆ region r n ∧ R = region r n}.Finite := by
  have hS := hF.good.valid false
  obtain ⟨R₀, c1, c2, -⟩ := hr.central
  have m₀ := (P223.comparison_parity hF.good.valid c1 c2).1
  have hT := P209.simple_trace_nontrivial (valid_of hS ⟨_, m₀⟩).1
  obtain ⟨a, b, ha, hb, hab⟩ := open_two hI hne
  have hIn : (pt '' (pt ⁻¹' I)).Nontrivial := ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, fun h => hab (OnePoint.coe_injective h)⟩
  have hO : IsOpen (pt ⁻¹' I) := hI.preimage OnePoint.continuous_coe
  have hfin := (walls_finite hS hIn hT).insert (r.2.1.1.2.2.1 / 2)
  have key : ∀ m, {R : Set Sph | ∃ W s a, walls false r.2.1.1.1 m = some W ∧ (P231.swp r.2.1.1.1 W s a).present = true ∧
      pt ⁻¹' I ⊆ points (P231.swp r.2.1.1.1 W s a).domain ∧ pt ⁻¹' R = points (P231.swp r.2.1.1.1 W s a).domain}.Finite := fun m => by
    cases hm : walls false r.2.1.1.1 m with
    | none => exact Set.finite_empty.subset fun R ⟨W, _, _, h, _⟩ => by simp at h
    | some V =>
      refine ((side_finite (hW V ⟨m, hm⟩ .left) hO ⟨a, ha⟩).union (side_finite (hW V ⟨m, hm⟩ .right) hO ⟨a, ha⟩)).subset ?_
      rintro R ⟨W, s, t, h, h1⟩
      obtain rfl := Option.some.inj h
      cases s with
      | left => exact Or.inl ⟨t, h1⟩
      | right => exact Or.inr ⟨t, h1⟩
  refine (hfin.biUnion fun m _ => key m).subset ?_
  rintro R ⟨n, hn, hIR, rfl⟩
  obtain ⟨⟨R, hR, hu⟩, -, -⟩ := hr.charts n hn
  have eR : region r n = R := P223.embed_image hu
  obtain ⟨m, s, t, W, hC, e⟩ := P231.slot_at hn.1
  have w1 := (P223.comparison_parity hF.good.valid hC.wall hC.parity).1
  have hp := hC.present
  have hD : pt ⁻¹' region r n = points (P231.swp r.2.1.1.1 W s t).domain := by
    rw [eR, hR, e, P231.caller_node hC.wall]; rfl
  rw [P231.caller_node hC.wall] at hp
  have hv := valid_of hS ⟨_, w1⟩
  refine mem_biUnion (x := m / 2) ?_ ⟨W, s, t, w1, hp, hD ▸ preimage_mono hIR, hD⟩
  rcases hC.root with h | h
  · exact Or.inl (congrArg (· / 2) h)
  · refine Or.inr ⟨W, s, w1, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : z ∈ points (P231.swp r.2.1.1.1 W s t).domain := hD ▸ (show z ∈ pt ⁻¹' region r n from hIR hz)
      have h2 := P231.swp_le _ W s t h1
      rwa [P209.points_sideWindow hv] at h2
    · have h2 : S11.wallTrace (S11.comparisonWalls r.2.1.1.1) r.2.1.1.2.2.1 = R₀.loop.trace := by simp [S11.wallTrace, c1]
      exact h2 ▸ h

/-- **Depth and heights.** -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) : CriticalFK.P1862.Gap3 := by
  intro Λ q _ hΛ hq
  have h1 : U6_1a := P201.U6_1a_new
  filter_upwards [hq.shown, P1853.field_ae hC h6 (P231.ae_fair h1 h6.1 h6.2.1) hΛ hq,
    P1853.field_ae hC h6 (ae_wallStop h1 h6.1 h6.2.1 false) hΛ hq] with r hr hF hW
  refine ⟨fun I hI => ?_, fun n hn => ?_⟩
  · obtain ⟨a, B, -, h, -⟩ := hI
    exact few_of hF hW hr h.openA h.connA.nonempty
  · obtain ⟨m, s, t, W, hc, e⟩ := P231.slot_at hn.1
    have hp := hc.present
    rw [P231.caller_node hc.wall] at hp
    obtain ⟨k, hk⟩ := P231.present_int hF (P231.occurs_of hF hc.wall hc.parity) s t hp
    refine ⟨k, ?_⟩
    have e1 := congrArg (fun C : S11.UnroutedCaller => C.node.mean) e
    rw [P231.caller_node hc.wall] at e1
    exact e1.trans hk

end CriticalFK.P1902
#print axioms CriticalFK.P1902.Gap3_of
