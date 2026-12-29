import CriticalFK.P1587Glue
import CriticalFK.P539Sides
import CriticalFK.P192SmallLoops
import CriticalFK.P1436Geometry
import CriticalFK.P611Loop

/-! P1587: topology for `OutsideStaysOut`. Connected cells `W j` and outsides `O j` are separated by loops `T j`. Near an interior
point of the limit of the cells no loop can stay: a loop which shrinks does not separate, and a loop with a Jordan limit has
cells on both sides. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P1587
open I01 ST3

/-- A mark off the limit loop stays on its side, along any filter (`P705.mark_side`). -/
theorem mark_side {F : Filter ℕ} {L : Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) {T : ℕ → Loop}
    (hT : ∀ᶠ j in F, (T j).IsSimple) (hl : Tendsto T F (𝓝 L)) {q : ST3.Sphere} {b : Bool} (hb : q ∈ S08.sideDomain L b) :
    ∃ ε > 0, ∀ᶠ j in F, ∀ p, dist p q < ε → p ∈ S08.sideDomain (T j) b := by
  let g : ℕ → P192.JordanLoop := fun j => if h3 : (T j).IsSimple ∧ (OnePoint.infty : ST3.Sphere) ∉ (T j).trace then
    ⟨T j, h3⟩ else ⟨L, hs, hi⟩
  have hg : ∀ᶠ j in F, T j = (g j).1 := by
    filter_upwards [hT, hl.eventually (P191.trace_open_plane.mem_nhds hi)] with j h2 h3
    simp only [g, dite_eq_left (show (T j).IsSimple ∧ (OnePoint.infty : ST3.Sphere) ∉ (T j).trace from ⟨h2, h3⟩)]
  have h4 : Tendsto g F (𝓝 ⟨L, hs, hi⟩) := tendsto_subtype_rng.2 (hl.congr' hg)
  have h5 := (P192.isOpen_jordan_side b).mem_nhds (show ((⟨L, hs, hi⟩ : P192.JordanLoop), q) ∈
    {x : P192.JordanLoop × ST3.Sphere | x.2 ∈ S08.sideDomain x.1.val b} from hb)
  rw [nhds_prod_eq] at h5
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h5
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h4 hA, hg] with j h6 h7 p hp
  rw [h7]; exact hAB (mk_mem_prod h6 (hεB hp))

/-- Small connected neighbourhoods. -/
theorem small_connected (z : ST3.Sphere) {r : ℝ} (hr : 0 < r) : ∃ S ⊆ ball z r, IsPreconnected S ∧ S ∈ 𝓝 z := by
  obtain ⟨q, hq⟩ := exists_ne z
  obtain ⟨ψ, hψ, hψr⟩ := F06.sphere_chart P180.TargetSphereTopology_of q
  obtain ⟨w, rfl⟩ : z ∈ range ψ := by simpa [hψr] using hq.symm
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 (hψ.continuous.continuousAt (ball_mem_nhds (ψ w) hr))
  exact ⟨ψ '' ball w ρ, image_subset_iff.2 h, (convex_ball w ρ).isPreconnected.image _ hψ.continuous.continuousOn,
    hψ.isOpenMap.image_mem_nhds (ball_mem_nhds w hρ)⟩

/-- What separates the cells from the outsides, along the sizes. -/
structure Barrier (K : Set ST3.Sphere) (W O : ℕ → Set ST3.Sphere) (T : ℕ → Loop) : Prop where
  fill : ∀ y ∈ K, ∀ ε > 0, ∀ᶠ j in atTop, ∃ w ∈ W j, dist w y < ε
  conn : ∀ᶠ j in atTop, IsPreconnected (W j)
  simple : ∀ᶠ j in atTop, (T j).IsSimple
  off : ∀ᶠ j in atTop, Disjoint (T j).trace (W j)
  near : ∀ ε > 0, ∀ᶠ j in atTop, ∀ S, IsPreconnected S → (S ∩ W j).Nonempty → (S ∩ O j).Nonempty →
    ∃ y ∈ S, ∃ q ∈ (T j).trace, dist y q < ε
  limits : ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop → (∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), (T j).diameter ≤ ε) ∨
    ∃ L : Loop, L.IsSimple ∧ (OnePoint.infty : ST3.Sphere) ∉ L.trace ∧ Tendsto T V (𝓝 L)
  two : ∃ p q, p ≠ q ∧ ∀ ε > 0, ∀ᶠ j in atTop, (∃ o ∈ O j, dist o p < ε) ∧ ∃ o ∈ O j, dist o q < ε

variable {K : Set ST3.Sphere} {W O : ℕ → Set ST3.Sphere} {T : ℕ → Loop}

theorem meets {A : ℕ → Set ST3.Sphere} {F : Filter ℕ} {S : Set ST3.Sphere} {y : ST3.Sphere}
    (h : ∀ ε > 0, ∀ᶠ j in F, ∃ w ∈ A j, dist w y < ε) (hS : S ∈ 𝓝 y) : ∀ᶠ j in F, (S ∩ A j).Nonempty := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hS
  filter_upwards [h ε hε] with j ⟨w, h1, h2⟩
  exact ⟨w, hs h2, h1⟩

/-- **No outside point in the interior.** -/
theorem Barrier.disjoint (H : Barrier K W O T) : Disjoint (interior K) (spatialUpperLimit O) := by
  refine disjoint_left.2 fun z hz hO => ?_
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ y ∈ O j, dist z y < 1 / ((N : ℝ) + 1) := fun N => by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hO N) _ (Nat.one_div_pos_of_nat (n := N))
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨j, hj, y, hy, hd⟩
  choose J hJ y hy hd using h1
  let V : Ultrafilter ℕ := (Ultrafilter.of atTop).map J
  have hV : (V : Filter ℕ) ≤ atTop :=
    (tendsto_atTop_mono hJ tendsto_id).mono_left (Ultrafilter.of_le _)
  have hev : ∀ {P : ℕ → Prop}, (∀ᶠ j in atTop, P j) → ∀ᶠ j in (V : Filter ℕ), P j := fun h => h.filter_mono hV
  have hz' : ∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), ∃ o ∈ O j, dist o z < ε := fun ε hε => by
    change ∀ᶠ N in ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ), ∃ o ∈ O (J N), dist o z < ε
    filter_upwards [(Ultrafilter.of_le (atTop : Filter ℕ)) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε)]
      with N hN
    exact ⟨y N, hy N, by rw [dist_comm]; exact (hd N).trans hN⟩
  have hzK := interior_subset hz
  -- the loops come near z
  have hA : ∀ ρ > 0, ∀ᶠ j in (V : Filter ℕ), ∃ q ∈ (T j).trace, dist q z < ρ := fun ρ hρ => by
    obtain ⟨S, hS1, hS2, hS3⟩ := small_connected z (half_pos hρ)
    filter_upwards [hev (H.near (ρ/2) (half_pos hρ)), hev (meets (H.fill z hzK) hS3), meets hz' hS3] with j h1 h2 h3
    obtain ⟨y, hy, q, hq, hyq⟩ := h1 S hS2 h2 h3
    have := hS1 hy
    rw [mem_ball] at this
    exact ⟨q, hq, by linarith [dist_triangle q y z, dist_comm y q]⟩
  rcases H.limits V hV with hsmall | ⟨L, hs, hi, hL⟩
  · -- a shrinking loop
    obtain ⟨p, hpz, hp⟩ : ∃ p, p ≠ z ∧ ∀ ε > 0, ∀ᶠ j in atTop, ∃ o ∈ O j, dist o p < ε := by
      obtain ⟨p, q, hpq, h⟩ := H.two
      by_cases hp : p = z
      · exact ⟨q, fun hq => hpq (hp.trans hq.symm), fun ε hε => (h ε hε).mono fun _ h => h.2⟩
      · exact ⟨p, hp, fun ε hε => (h ε hε).mono fun _ h => h.1⟩
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ K, w ≠ z := by
      have hn : (𝓝[≠] z).NeBot := by
        obtain ⟨q, hq⟩ := exists_ne z
        obtain ⟨ψ, hψ, hψr⟩ := F06.sphere_chart P180.TargetSphereTopology_of q
        obtain ⟨w, rfl⟩ : z ∈ range ψ := by simpa [hψr] using hq.symm
        have h1 : Tendsto ψ (𝓝[≠] w) (𝓝[≠] (ψ w)) := hψ.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
          fun a ha h => ha (hψ.injective h)
        exact h1.neBot
      obtain ⟨w, h1, h2⟩ := (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz) : K ∈ 𝓝[≠] z) |>
        fun h => hn.nonempty_of_mem (inter_mem h self_mem_nhdsWithin)
      exact ⟨w, h1, h2⟩
    have hU : ({p, w} : Set ST3.Sphere)ᶜ ∈ 𝓝 z :=
      (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp [hpz.symm, hwz.symm])
    obtain ⟨N, hN1, hN2, hN3, hN4⟩ := P1436.exists_coconnected z hU
    obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN3
    have hc : ∀ q ∈ ({p, w} : Set ST3.Sphere), Nᶜ ∈ 𝓝 q := fun q hq => hN2.isOpen_compl.mem_nhds fun h => hN1 h hq
    obtain ⟨j, ⟨h1, h2, h3⟩, h4, h5⟩ := ((hev ((H.near (δ/3) (by positivity)).and ((meets (H.fill w hw) (hc w (by simp))).and
      (meets hp (hc p (by simp)))))).and ((hsmall (δ/3) (by positivity)).and (hA (δ/3) (by positivity)))).exists
    obtain ⟨y, hy, q, hq, hyq⟩ := h1 _ hN4 h2 h3
    obtain ⟨q', hq', hqz⟩ := h5
    have h6 : dist q q' ≤ (T j).diameter :=
      Metric.dist_le_diam_of_mem (isCompact_range (Quot.out (T j) : ParametrizedLoop).continuous).isBounded hq hq'
    refine hy (hδN ?_)
    rw [mem_ball]
    linarith [dist_triangle4 y q q' z]
  · -- a loop with a limit
    have hzL : z ∈ L.trace := by
      by_contra h
      obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((P611.trace_closed L).isOpen_compl.mem_nhds h)
      have h2 := hL.eventually ((P170.isOpen_miss (isCompact_closedBall z ρ)).mem_nhds
        (show Disjoint L.trace (closedBall z ρ) from (disjoint_left.2 fun a ha hb' => hb hb' ha)))
      obtain ⟨j, h3, q, hq, hqz⟩ := (h2.and (hA ρ hρ)).exists
      exact disjoint_left.1 h3 hq (mem_closedBall.2 hqz.le)
    have key : ∀ b, ∀ᶠ j in (V : Filter ℕ), (S08.sideDomain (T j) b ∩ W j).Nonempty := fun b => by
      have h2 : z ∈ closure (S08.sideDomain L b) := by rw [P495.sideDomain_closure hs hi]; exact .inr hzL
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff_nhds.1 h2 _ (isOpen_interior.mem_nhds hz)
      obtain ⟨ε, hε, h3⟩ := mark_side hs hi (hev H.simple) hL hq2
      filter_upwards [h3, hev (H.fill q (interior_subset hq1) ε hε)] with j h4 ⟨w, h5, h6⟩
      exact ⟨w, h4 w h6, h5⟩
    obtain ⟨j, ⟨h1, h2⟩, h3, h4, h5, h6⟩ := (((key false).and (key true)).and ((hev H.conn).and
      ((hev H.off).and ((hev H.simple).and (hL.eventually (P191.trace_open_plane.mem_nhds hi)))))).exists
    have hT := P495.sideDomains_twoSides h5 h6
    have h7 := h3.subset_left_of_subset_union (P495.sideDomain_open h5 h6 false) (P495.sideDomain_open h5 h6 true) hT.disj
      (fun a ha => by rw [hT.union]; exact fun h => disjoint_left.1 h4 h ha) (by rwa [inter_comm] at h1)
    obtain ⟨a, ha, ha'⟩ := h2
    exact hT.disj.le_bot ⟨h7 ha', ha⟩

end CriticalFK.P1587
#print axioms CriticalFK.P1587.Barrier.disjoint
