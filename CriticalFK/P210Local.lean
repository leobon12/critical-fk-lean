import CriticalFK.P210Contact
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N6_6PocketSpec

/-! P210 (Lemma 6.5): facts on one simple chord and its pockets. A connected set off the chord lies in
one pocket with its base; only finitely many pockets are not close to a contact. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {c : Curve} {p q : Pocket} {s : Side}

/-- No interval of the curve lies in the boundary. -/
def Slim (c : Curve) : Prop := ∀ s, SideThin s c

theorem ae_slim {τ : Ty} (h : τ.live) : ∀ᵐ c ∂clw τ, Slim c := by
  rw [clw_live h]
  filter_upwards [ae_ordinary_holder Ty.ordinary_four τ.word_legal .left, ae_ordinary_holder Ty.ordinary_four τ.word_legal .right] with c h1 h2 s
  cases s
  · exact h1.2
  · exact h2.2

/-- A connected set which meets `Q` lies in it, if `Q` is open and closed there. -/
theorem conn_sub {X : Type*} [TopologicalSpace X] {K Q : Set X} (hK : IsPreconnected K) (ho : ∀ z ∈ K ∩ Q, ∃ U, IsOpen U ∧ z ∈ U ∧ U ∩ K ⊆ Q)
    (hc : ∀ z ∈ K, z ∈ closure Q → z ∈ Q) (hn : (K ∩ Q).Nonempty) : K ⊆ Q := by
  choose U h1 h2 h3 using ho
  have hO : IsOpen (⋃ z, ⋃ h : z ∈ K ∩ Q, U z h) := isOpen_iUnion fun z => isOpen_iUnion fun h => h1 z h
  have hsub : ∀ z ∈ K, z ∈ (⋃ z, ⋃ h : z ∈ K ∩ Q, U z h) → z ∈ Q := fun z hz h => by
    obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 h
    exact h3 y hy ⟨hyz, hz⟩
  have h4 : K ⊆ (⋃ z, ⋃ h : z ∈ K ∩ Q, U z h) ∪ (closure Q)ᶜ := fun z hz => by
    by_cases hq : z ∈ Q
    · exact Or.inl (mem_iUnion₂.2 ⟨z, ⟨hz, hq⟩, h2 z _⟩)
    · exact Or.inr fun h => hq (hc z hz h)
  have h5 : K ∩ ((⋃ z, ⋃ h : z ∈ K ∩ Q, U z h) ∩ (closure Q)ᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2.2 (subset_closure (hsub z hz.1 hz.2.1))
  rcases isPreconnected_iff_subset_of_disjoint.1 hK _ (closure Q)ᶜ hO isClosed_closure.isOpen_compl h4 h5 with h | h
  · exact fun z hz => hsub z hz (h hz)
  · obtain ⟨z, hz, hq⟩ := hn
    exact (h hz (subset_closure hq)).elim

theorem sph_real {z : Sph} (hz : z ∈ closure half) : z ∈ half ∨ z = pole ∨ ∃ x : ℝ, z = realPt x := by
  induction z using OnePoint.rec with
  | infty => exact Or.inr (Or.inl rfl)
  | coe w =>
    have h1 : (0 : ℝ) ≤ w.im := by
      by_contra h
      push Not at h
      have h2 : pt '' {w : ℂ | w.im < 0} ∈ 𝓝 (pt w) := (OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨w, h, rfl⟩
      obtain ⟨_, ⟨a, ha, e⟩, b, hb, rfl⟩ := mem_closure_iff_nhds.1 hz _ h2
      rw [OnePoint.coe_injective e] at ha
      exact absurd (show 0 < b.im from hb) (not_lt.2 (le_of_lt ha))
    rcases h1.lt_or_eq with h | h
    · exact Or.inl ⟨w, h, rfl⟩
    · refine Or.inr (Or.inr ⟨w.re, ?_⟩)
      show pt w = pt _
      congr 1
      exact Complex.ext rfl h.symm

/-- The pocket of a point of the closed half-plane off the curve. -/
theorem pocket_at (hc : Fit c) {z : Sph} (hz : z ∈ closure half) (hn : z ∉ c.trace) : ∃ p : Pocket, p.ofChord c ∧ z ∈ onSphere p.dom ∪ p.base := by
  rcases sph_real hz with ⟨w, hw, rfl⟩ | rfl | ⟨x, rfl⟩
  · obtain ⟨p, hp, e⟩ := hc.2.1 _ ⟨w, ⟨hw, hn⟩, rfl⟩
    exact ⟨p, hp, Or.inl ⟨w, e ▸ mem_connectedComponentIn ⟨hw, hn⟩, rfl⟩⟩
  · exact (hn ⟨1, ⟨zero_le_one, le_rfl⟩, hc.1.2.2.1⟩).elim
  · obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hc.1.1 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2 hn
    exact ⟨p, hp.1, Or.inr hp.2.1⟩

theorem half_sub : half ⊆ closure half := subset_closure

/-- **A connected set off the curve lies in one pocket.** -/
theorem in_pocket (hc : Fit c) {K : Set Sph} (hK : IsPreconnected K) (hn : K.Nonempty) (hs : K ⊆ closure half) (hd : Disjoint K c.trace) :
    ∃ p : Pocket, p.ofChord c ∧ K ⊆ onSphere p.dom ∪ p.base := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨p, hp, hzp⟩ := pocket_at hc (hs hz) (disjoint_left.1 hd hz)
  refine ⟨p, hp, conn_sub hK (fun w hw => ?_) (fun w hw hcl => ?_) ⟨z, hz, hzp⟩⟩
  · rcases hw.2 with h | h
    · exact ⟨_, (N6_6Region.dom_region hp).1, h, fun _ h => Or.inl h.1⟩
    · obtain ⟨x, -, rfl⟩ := hp.2.2.2.2.2.1 h
      obtain ⟨U, hU, hxU, hsub⟩ := N6_6Region.half_near (N6_6Region.dom_region hp).1 (N6_6Region.dom_closed hp) (disjoint_left.1 hd hw.1)
        (N6_6Region.base_closure hp h) fun _ h => (N6_6Region.dom_in hp h).1
      refine ⟨U, hU, hxU, fun u hu => ?_⟩
      have h1 : u ∈ closure (onSphere p.dom) := closure_mono hsub (hU.inter_closure ⟨hu.1, hs hu.2⟩)
      rcases N6_6Region.closed_cases hp h1 with h | h | ⟨t, -, e⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (disjoint_left.1 hd hu.2 (e ▸ N9_8.run_mem_trace c t)).elim
  · have h1 : w ∈ closure (onSphere p.dom) := closure_minimal (union_subset subset_closure (N6_6Region.base_closure hp)) isClosed_closure hcl
    rcases N6_6Region.closed_cases hp h1 with h | h | ⟨t, -, e⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (disjoint_left.1 hd hw (e ▸ N9_8.run_mem_trace c t)).elim

/-- **Finitely many pockets on a side are not close to a contact.** -/
theorem big_finite (hc : Good c) (s : Side) {U : ℝ → Set Sph} (hU : ∀ t ∈ sideContacts s c, U t ∈ 𝓝 (c.run t)) :
    {D : Window | ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.dom = D ∧ ∀ t ∈ sideContacts s c, ¬ closure (onSphere p.dom) ⊆ U t}.Finite := by
  choose! δ h0 h1 using fun t ht => small_disk (side := s) hc ht (hU t ht)
  obtain ⟨F, hcov⟩ := (sideContacts_compact s c).elim_nhds_subcover' (fun t _ => Ioo (t - δ t / 2) (t + δ t / 2))
    fun t ht => Ioo_mem_nhds (by linarith [h0 t ht]) (by linarith [h0 t ht])
  obtain ⟨η, hη, hηF⟩ : ∃ η > 0, ∀ t ∈ F, η ≤ δ t / 2 := by
    clear hcov
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a F ha ih =>
      obtain ⟨η, hη, h⟩ := ih
      refine ⟨min η (δ a / 2), lt_min hη (by have := h0 a a.2; positivity), fun t ht => ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h t ht)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : (0 : ℝ) < N := (by positivity : (0:ℝ) < 1 / η).trans hN
  refine ((Finset.range (N + 1)).finite_toSet.image fun j : ℕ =>
    (if h : ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ (j / N : ℝ) ∈ Ioo p.first p.last then h.choose.dom else (incident c 0).dom)).subset ?_
  rintro _ ⟨p, hp, hs, rfl, hb⟩
  have hlen : p.first + η ≤ p.last := by
    by_contra hcon
    push Not at hcon
    have hf := (side_contacts hp hs).1
    obtain ⟨t, htF, ht⟩ := mem_iUnion₂.1 (hcov hf)
    have h2 := hηF t htF
    exact hb t t.2 (h1 t t.2 p hp hs (by have := h0 t t.2; linarith [ht.1]) (by linarith [ht.2]))
  have hj : ∃ j : ℕ, j ≤ N ∧ (j / N : ℝ) ∈ Ioo p.first p.last := by
    refine ⟨⌊p.first * N⌋₊ + 1, ?_, ?_, ?_⟩
    · have h2 : p.first * N < N := by have := hp.2.1.trans_le hp.2.2.1; nlinarith
      exact (Nat.floor_lt (mul_nonneg hp.1 hN0.le)).2 h2
    · rw [lt_div_iff₀ hN0]; push_cast; exact Nat.lt_floor_add_one _
    · rw [div_lt_iff₀ hN0]
      have h2 := Nat.floor_le (mul_nonneg hp.1 hN0.le)
      have h3 : 1 < η * N := by rw [div_lt_iff₀ hη] at hN; linarith
      push_cast; nlinarith
  obtain ⟨j, hjN, hj⟩ := hj
  refine ⟨j, by simpa [Nat.lt_succ_iff] using hjN, ?_⟩
  have h : ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ (j / N : ℝ) ∈ Ioo p.first p.last := ⟨p, hp, hs, hj⟩
  refine (dite_eq_left h).trans ?_
  exact dom_of_overlap hc h.choose_spec.1 h.choose_spec.2.1 hp hs h.choose_spec.2.2 hj

theorem shore_pole (s : Side) : pole ∈ sideShore s := N14_1.pole_mem_closure_ray s

theorem shore_real {x : ℝ} (hx : 0 ≤ s.sign * x) : realPt x ∈ sideShore s := by
  rcases hx.lt_or_eq with h | h
  · exact subset_closure ⟨x, h, rfl⟩
  · have h0 : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (by cases s <;> norm_num [Side.sign])
    have h1 : (s.sign : ℝ) ∈ s.ray := by show 0 < s.sign * s.sign; rw [N6_6.sign_mul_self]; exact one_pos
    have h2 : Tendsto (fun n : ℕ => realPt (s.sign * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (realPt x)) := by
      have h3 : Tendsto (fun n : ℕ => s.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 x) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.sign
        rwa [mul_zero, ← h0] at this
      exact ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto x).comp h3
    refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
    show 0 < s.sign * (s.sign * (1 / ((n : ℝ) + 1)))
    rw [← mul_assoc, N6_6.sign_mul_self, one_mul]; positivity

/-- Between two times the curve is inside. -/
theorem inside_time (hc : Good c) (hs : Slim c) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, c.run t ∈ half := by
  obtain ⟨t, ht, h1⟩ := exists_noncontact hc (hs .left) hab hb
  obtain ⟨u, hu, v, hv, htuv, hd⟩ := gap_ends hc ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩ h1
  have hlt : max a u < min b v := max_lt (lt_min hab (ht.1.trans htuv.2)) (lt_min (htuv.1.trans ht.2) (htuv.1.trans htuv.2))
  obtain ⟨r, hr, h2⟩ := exists_noncontact hc (hs .right) hlt ((min_le_left _ _).trans hb)
  have hrab : r ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hI : r ∈ unitInterval := ⟨ha.trans hrab.1.le, hrab.2.le.trans hb⟩
  have h3 : r ∉ sideContacts .left c := disjoint_left.1 hd ⟨(le_max_right _ _).trans_lt hr.1, hr.2.trans_le (min_le_right _ _)⟩
  refine ⟨r, hrab, ?_⟩
  rcases sph_real (hc.2.2.2 ⟨r, hI, rfl⟩) with h | h | ⟨x, h⟩
  · exact h
  · exact (h3 ⟨hI, by show c.run r ∈ sideShore .left; rw [h]; exact shore_pole _⟩).elim
  · rcases le_total x 0 with hx | hx
    · exact (h3 ⟨hI, by show c.run r ∈ sideShore .left; rw [h]; exact shore_real (by show 0 ≤ (-1 : ℝ) * x; linarith)⟩).elim
    · exact (h2 ⟨hI, by show c.run r ∈ sideShore .right; rw [h]; exact shore_real (by show 0 ≤ (1 : ℝ) * x; linarith)⟩).elim

end CriticalFK.P210
