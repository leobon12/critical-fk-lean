import CriticalFK.P1886Link
import CriticalFK.P1886Fair
import CriticalFK.P1886Zero
import CriticalFK.P1801Plan

/-! P1886: `P1801.Gap4`: equal values at a good sample are not accidental. The perimeters of the callers on the way to a consumer satisfy no relation with small coefficients
at almost every sample (`line_free`, `cut_free`), and the value of a slot is a sum of these perimeters with small weights. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1886
open I01 S08 P799 P965 P1374 P1645 P1647 P1338 P1649 P873
open P865 (Occurs Chains firstAt firstAt_eq adm_of)
open P866 (Steady reqs)
open P1801 (Comm Ports adr mem_comm Plain Shadow AtStable)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {a0 : S12.Address} {l : List S12.Address} {c : FiniteChartCode} {s t : BoundaryPort} {Z A : Prop}

/-- **The perimeters are free from some size on.** -/
theorem free_ev (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (hC : Chains c) (hS : Steady c) (X : Ctx c s t a0 l Z A)
    (hf : ∃ᶠ j in atTop, ∃ y, y ∈ Comm c s t (p.finite j ω) (p.scale j) m) :
    ∀ᶠ j in atTop, Free c t (adr c t :: l) A (p.finite j ω) (p.scale j) m := by
  obtain ⟨j0, ⟨y0, hy0⟩, hx0⟩ := (hf.and_eventually hR).exists
  obtain ⟨r, hr, -, ha, hocc, -⟩ := comm_data X.ports hx0 hy0
  have hH : ∀ a ∈ adr c t :: l, Here p ω a := by
    intro a ha
    rcases here_or G.line.ready a with h | h
    · exact h
    · obtain ⟨j, ⟨⟨y, hy⟩, hx⟩, hn⟩ := ((hf.and_eventually hR).and_eventually h).exists
      obtain ⟨d, hd, -⟩ := P1804.caller_of_rim (X.rims hx hy ha).2
      rw [hn] at hd; cases hd
  have hL : Line (Link p ω c.key.requests m) (adr c t :: l) := line_of G hR hC hS hx0 X.way fun a ha =>
    ⟨(X.rims hx0 hy0 ha).2, hH a ha, fun h => hocc.up (P1804.under_of_prefix (X.rims hx0 hy0 ha).1 h)⟩
  obtain ⟨τ, h1, h2⟩ := cut_of_consumer hr (consumer_moves X.ports hx0 hy0 hr)
  rw [ha] at h1 h2
  filter_upwards [hR, line_free G hL hH, cut_free G hL hH h1] with j hx k1 k2
  refine ⟨fun g hg h => k1 g hg (.inl h), fun _ g hg h => ?_⟩
  have k2 := k2 g hg
  unfold lowAt at k2
  rw [low_self, low_self, h2 _ _ hx] at k2
  have := k2 h
  exact_mod_cast this

theorem fair_empty {x : PalmSample} {P : ℝ} (h : ∀ y, y ∉ Comm c s t x P m) (rev : Bool) : Fair c s t x P m rev :=
  ⟨fun y hy => (h y hy).elim, fun y hy => (h y hy).elim⟩

/-- **One source and one consumer.** -/
theorem fair_ev (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (hC : Chains c) (hS : Steady c) (hSh : Shadow c) (hP : Plain c)
    (hp : Ports s t) : ∀ᶠ j in atTop, ∀ rev, (rev = P1684.nat s.2.2 t.2.2 ∨ ∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, y.2.2 = 0) → Fair c s t (p.finite j ω) (p.scale j) m rev := by
  by_cases hf : ∃ᶠ j in atTop, ∃ y, y ∈ Comm c s t (p.finite j ω) (p.scale j) m
  swap
  · filter_upwards [not_frequently.1 hf] with j hj rev _
    exact fair_empty (fun y hy => hj ⟨y, hy⟩) rev
  obtain ⟨j0, ⟨y0, hy0⟩, hx0⟩ := (hf.and_eventually hR).exists
  obtain ⟨r, hr, -, ha, hocc, -⟩ := comm_data hp hx0 hy0
  suffices ∀ᶠ j in atTop, (∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, y.2.2 = 0) ∨ Fair c s t (p.finite j ω) (p.scale j) m (P1684.nat s.2.2 t.2.2) by
    filter_upwards [this, hR] with j hj hx rev hrev
    rcases hrev with rfl | h
    · rcases hj with h | h
      · exact fair_zero hSh hP hp hx _ h
      · exact h
    · exact fair_zero hSh hP hp hx _ h
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    filter_upwards [hR] with j hx
    refine .inl fun y hy => ?_
    obtain ⟨_, _, _, _, _, _, _, h2, _⟩ := comm_data hp hx hy
    obtain ⟨-, -, -, -, h | ⟨-, h, -⟩⟩ := P1793.consumer_dep hx.1 hr hp.consumer_kind h2 (by simp)
    · exact (h.1 _ _ rfl).elim
    · exact h
  have hb : ∀ a ε, r ≠ .bridge a ε := fun a ε h => hb ⟨a, ε, h⟩
  rcases first_or hS hp with ⟨a0, Z, F⟩ | hO
  · obtain ⟨l, hW⟩ := way_of (F.under hp hx0 hy0)
    let A : Prop := firstAt (p.finite j0 ω) (p.scale j0) m (reqs c) t.1 = 0
    have hm := consumer_moves hp hx0 hy0 hr
    have X : Ctx c s t a0 l Z A := by
      refine ⟨hp, F, hW, fun h => first_start h, ⟨r, List.mem_of_getElem? hr, ha ▸ List.prefix_rfl⟩, fun x P m hx => ?_⟩
      exact eat hP hp hx hr hb (same_zero hS hx0 hx hr hm) fun y hy => (way_rims F hp hx hW hy List.prefix_rfl).2 List.mem_cons_self
    filter_upwards [hR, free_ev G hR hC hS X hf] with j hx hF
    exact .inr (X.fair hS hSh hP hx hF)
  · filter_upwards [hR] with j hx
    exact .inr (fair_off hO hP hp hx fun a ε h => hb a ε (Option.some.inj (hr.symm.trans h)))

/-- **The piece `Gap4` of the plan P1801.** -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1801.Gap4 := by
  intro Ω _ p hp hm
  filter_upwards [P1801.nice_ae hT hF hp hm] with ω a1
  filter_upwards [a1] with m b1 c hR hN hS
  obtain ⟨G, -⟩ := b1 c hR
  by_cases hSh : Shadow c
  swap
  · exact .of_forall fun j h => (hSh h).elim
  by_cases hP : Plain c
  swap
  · exact .of_forall fun j _ h => (hP h).elim
  have key : ∀ᶠ j in atTop, ∀ i < (P865.reqs c).length, ∀ k < 2, ∀ i' < (P865.reqs c).length, ∀ k' < 2, ∀ rev,
      (rev = P1684.nat k k' ∨ ∀ y ∈ Comm c (i, true, k) (i', false, k') (p.finite j ω) (p.scale j) m, y.2.2 = 0) →
        Fair c (i, true, k) (i', false, k') (p.finite j ω) (p.scale j) m rev :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k hk => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' hk' => by
        have hk : k < 2 := hk
        have hk' : k' < 2 := hk'
        exact fair_ev (s := (i, true, k)) (t := (i', false, k')) G hR hN.chains hS hSh hP
          ⟨rfl, rfl, (show k = 0 ∨ k = 1 by omega), (show k' = 0 ∨ k' = 1 by omega)⟩
  filter_upwards [key] with j hj _ _
  rintro ⟨i, o, k⟩ ⟨i', o', k'⟩ rev hp hrev
  obtain ⟨h1, h2, h3, h4⟩ := id hp
  dsimp only at h1 h2 h3 h4 hrev
  subst h1 h2
  by_cases hne : ∃ y, y ∈ Comm c (i, true, k) (i', false, k') (p.finite j ω) (p.scale j) m
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨g1, g2, -⟩ := mem_comm.1 hy
    exact hj i (P1801.port_lt g1) k (by omega) i' (P1801.port_lt g2) k' (by omega) rev hrev
  · exact fair_empty (fun y hy => hne ⟨y, hy⟩) rev

end CriticalFK.P1886
#print axioms CriticalFK.P1886.Gap4_of
