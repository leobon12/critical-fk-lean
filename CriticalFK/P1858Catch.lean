import CriticalFK.P1858Down
import CriticalFK.P1828Main
import CriticalFK.P1473Side

/-! P1858: at one good sample every loop of the limit is caught at one address: it is the frontier of the cell of a positive node, and from some
size on the loop next to it is the ring of the finite cell. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1858
open I01 S48 S03 S08 ST3 P1587 P1761 P1732 P1828

/-- The frontier of a closed side is the curve. -/
theorem side_frontier {T A B : Set ST3.Sphere} (h : P209.TwoSides T A B) : frontier (closure A) = T := by
  have hc : closure A ⊆ A ∪ T := by
    have h1 : closure A ⊆ Bᶜ := closure_minimal (fun p hp hq => disjoint_left.1 h.disj hp hq) h.openB.isClosed_compl
    intro p hp
    by_contra hn
    have : p ∈ A ∪ B := by rw [h.union]; exact fun hT => hn (.inr hT)
    exact this.elim (fun h' => hn (.inl h')) (h1 hp)
  ext p
  rw [frontier, closure_closure, Set.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact (hc h1).resolve_left fun h3 => h2 (interior_maximal subset_closure h.openA h3)
  · refine fun hp => ⟨h.clA hp, fun h2 => ?_⟩
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (h.clB hp) _ isOpen_interior h2
    have h3 : q ∈ Bᶜ := closure_minimal (fun p hp hq => disjoint_left.1 h.disj hp hq) h.openB.isClosed_compl (interior_subset hq)
    exact h3 hq'

theorem sides (L : Loop) (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (b : Bool) :
    frontier (closure (sideDomain L b)) = L.trace := by
  have h := P495.sideDomains_twoSides hs hi
  cases b
  · exact side_frontier h
  · exact side_frontier h.symm

variable {Ω : Type} [MeasurableSpace Ω]

abbrev Occ (x : RawSurfaceData Ω) (ω : Ω) := Occurrence (x.sphere ω).1.1.2

/-- What is used of one sample. -/
structure Good (x : RawSurfaceData Ω) (ω : Ω) (η : ∀ j, Loops (x.primary.finite j ω) → ParametrizedLoop)
    (c : ∀ j, Occ x ω → Loops (x.primary.finite j ω)) : Prop where
  sound : Sound x ω
  small : ∀ ε > 0, ∃ K, ∀ e : S12.Address, K ≤ Encodable.encode e → ∀ᶠ j in atTop,
    ∀ y ∈ finitePrimaryCell x.primary ω j e, ∀ y' ∈ finitePrimaryCell x.primary ω j e, dist y y' < ε
  chosen : Chosen (fun j => x.primary.finite j ω) (x.sphere ω) (x.primary.placement ω) η c

variable {x : RawSurfaceData Ω} {ω : Ω} {η : ∀ j, Loops (x.primary.finite j ω) → ParametrizedLoop}
  {c : ∀ j, Occ x ω → Loops (x.primary.finite j ω)}

namespace Good
variable (G : Good x ω η c)
include G

/-- Loops which converge to a loop of the limit are its approximations. -/
theorem caught {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) {e : ∀ j, Loops (x.primary.finite j ω)} {k : Occ x ω}
    (h : Tendsto (fun j => loopOf (η j (e j))) V (𝓝 (occurrenceLoop k))) : ∀ᶠ j in (V : Filter ℕ), e j = c j k := by
  set ε := (occurrenceLoop k).diameter / 2 with hε
  have h0 : 0 < (occurrenceLoop k).diameter := occurrence_pos k
  have hF := finite_large_occurrences (x.sphere ω).1.1.2 (ε / 2) (by positivity)
  have hcont : Continuous fun L : Loop => L.diameter := by
    refine continuous_iff_continuousAt.2 fun L => ?_
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun M => ?_) (by simpa using (tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 L))).const_mul 2)
    exact diameter_lipschitz M L
  have h1 : ∀ᶠ j in (V : Filter ℕ), ∃ k' ∈ hF.toFinset, e j = c j k' := by
    filter_upwards [((hcont.tendsto _).comp h).eventually (lt_mem_nhds (show ε < (occurrenceLoop k).diameter by linarith)),
      (G.chosen.large ε (by positivity)).filter_mono hV] with j h2 h3
    obtain ⟨k', h4, h5⟩ := h3 _ h2
    exact ⟨k', hF.mem_toFinset.2 h4, h5⟩
  obtain ⟨k', -, h2⟩ := (Ultrafilter.eventually_exists_mem_iff hF.toFinset.finite_toSet).1 (h1.mono fun j ⟨k', a, b⟩ => ⟨k', a, b⟩)
  have h3 : occurrenceLoop k = occurrenceLoop k' :=
    tendsto_nhds_unique h (((G.chosen.conv k').mono_left hV).congr' (h2.mono fun j hj => by dsimp only; rw [hj]))
  have h4 : k = k' := by
    by_contra hn; exact G.chosen.inj hn h3
  rw [h4]; exact h2

/-- **The ring of a positive node** is one loop of the limit, and the cell is a closed side of it. -/
theorem node_loop {a : S12.Address} {v : S12.PrimaryNode} (hv : (x.primary.limit ω).tree a = .inr v) (hpos : v.2.1 = true) :
    ∃ k b, (∀ᶠ j in atTop, ∃ d, finiteCaller (x.primary.finite j ω) a = some d ∧ d.positive = true ∧ Ringed d.disk (c j k)) ∧
      rawCore (surfaceInput x ω) a = closure (sideDomain (occurrenceLoop k) b) := by
  have H := G.sound
  have hη1 := G.chosen.tour
  obtain ⟨-, hmesh, -, ⟨η₀, hη₀1, hη₀2'⟩, -, ⟨ζ, hζ1, hζ2⟩, -⟩ := H.spatial
  have hlim : ∀ (i : ∀ j, Loops (x.primary.finite j ω)) (V : Ultrafilter ℕ), (V : Filter ℕ) ≤ atTop →
      (∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), (loopOf (η j (i j))).diameter ≤ ε) ∨
        ∃ o : Occ x ω, Tendsto (fun j => loopOf (η j (i j))) V (𝓝 (occurrenceLoop o)) := by
    intro i V hV
    by_cases hs : ∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), (loopOf (η j (i j))).diameter ≤ ε
    · exact .inl hs
    right
    push Not at hs
    obtain ⟨κ, hκ, hs⟩ := hs
    have hF := finite_large_occurrences (x.sphere ω).1.1.2 (κ / 2) (by positivity)
    have h1 : ∀ᶠ j in (V : Filter ℕ), ∃ k' ∈ hF.toFinset, i j = c j k' := by
      filter_upwards [hs, (G.chosen.large κ hκ).filter_mono hV] with j h2 h3
      obtain ⟨k', h4, h5⟩ := h3 _ h2
      exact ⟨k', hF.mem_toFinset.2 h4, h5⟩
    obtain ⟨k', -, h2⟩ := (Ultrafilter.eventually_exists_mem_iff hF.toFinset.finite_toSet).1 (h1.mono fun j ⟨k', a, b⟩ => ⟨k', a, b⟩)
    exact ⟨k', ((G.chosen.conv k').mono_left hV).congr' (h2.mono fun j hj => by dsimp only; rw [hj])⟩
  have hQ : ∀ᶠ j in atTop, ∃ L d, finiteCaller (x.primary.finite j ω) a = some d ∧ d.positive = true ∧ Ringed d.disk L := by
    filter_upwards [H.fine.full a, signs_ev hv (H.labels a)] with j ⟨d, hd, hp⟩ hs
    obtain ⟨L, hL⟩ := any_ringed (H.bit j) a hd ((hs d hd).1.trans hpos) hp
    exact ⟨L, d, hd, (hs d hd).1.trans hpos, hL⟩
  let i : ∀ j, Loops (x.primary.finite j ω) := fun j =>
    if h : ∃ L d, finiteCaller (x.primary.finite j ω) a = some d ∧ d.positive = true ∧ Ringed d.disk L then h.choose
    else (markedLoop (x.primary.finite j ω)).loop
  have hi : ∀ᶠ j in atTop, ∃ d, finiteCaller (x.primary.finite j ω) a = some d ∧ d.positive = true ∧ Ringed d.disk (i j) := hQ.mono fun j h => by
    have e : i j = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  have hcell : ∀ {j d}, finiteCaller (x.primary.finite j ω) a = some d →
      finitePrimaryCell x.primary ω j a = x.primary.placement ω j '' d.disk.cell := fun hc => by
    unfold finitePrimaryCell; rw [hc]
  have hT : ∀ j, (loopOf (η j (i j))).trace = x.primary.placement ω j '' ST1.interfaceTrace
      (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val (ST1.representative (x.primary.finite j ω).2.1.1.1).2 (i j) :=
    fun j => (trace_loopOf _).trans (hη1 j (i j)).2
  have hcen : ∀ p ∈ (x.sphere ω).2.1.trace, ∀ ε > 0, ∀ᶠ j in atTop,
      ∃ o ∈ x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a, dist o p < ε := by
    intro p hp ε hε
    filter_upwards [hi, near_limit hζ2 hp hε] with j ⟨d, hc, _, hL⟩ ⟨o1, h3, h4⟩
    refine ⟨o1, ?_, h4⟩
    rw [trace_loopOf, (hζ1 j).2] at h3
    exact image_mono (central_outside hc hL) h3
  have hg := H.sphere
  have B : Barrier (rawCore (surfaceInput x ω) a) (fun j => finitePrimaryCell x.primary ω j a)
        (fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a) (fun j => loopOf (η j (i j))) := by
    constructor
    · intro y hy ε hε
      exact (H.fill a y hy ε hε).mono fun j ⟨w, hw, hd⟩ => ⟨w, hw, by rwa [dist_comm]⟩
    · filter_upwards [hi] with j ⟨d, hc, _, hL⟩
      rw [hcell hc]
      exact hL.connected.image _ (x.primary.placement ω j).continuous.continuousOn
    · exact .of_forall fun j => ⟨η j (i j), rfl, (hη1 j (i j)).1⟩
    · filter_upwards [hi] with j ⟨d, hc, _, hL⟩
      rw [hcell hc, hT]
      exact (disjoint_image_iff (x.primary.placement ω j).injective).2 hL.disjoint
    · intro ε hε
      filter_upwards [hi, hmesh ε hε] with j ⟨d, hc, _, hL⟩ hms S hS hSW hSO
      rw [hcell hc] at hSW
      have hS' : IsPreconnected (x.primary.placement ω j ⁻¹' S) := (x.primary.placement ω j).isPreconnected_preimage.2 hS
      obtain ⟨y, hy, u, hu, p, rfl⟩ := finite_barrier hc hL hS' (by
        obtain ⟨_, h3, q, hq, rfl⟩ := hSW; exact ⟨q, h3, hq⟩) (by
        obtain ⟨_, h3, q, hq, rfl⟩ := hSO; exact ⟨q, h3, hq⟩)
      refine ⟨_, hy, x.primary.placement ω j (ST1.flagInclusion _ u (ST1.segmentPoint (ST1.representative (x.primary.finite j ω).2.1.1.1).2 u 0)), ?_, hms u p _⟩
      rw [hT]
      exact mem_image_of_mem _ ⟨u, hu, 0, rfl⟩
    · intro V hV
      rcases hlim i V hV with h | ⟨o, ho⟩
      · exact .inl h
      · exact .inr ⟨_, (hg.loops o).1.1, (hg.loops o).1.2, ho⟩
    · obtain ⟨o, ho⟩ := H.central
      obtain ⟨p, hp, q, hq, hpq⟩ := P209.simple_trace_nontrivial (ho ▸ (hg.loops o).1.1)
      exact ⟨p, q, hpq, fun ε hε => (hcen p hp ε hε).and (hcen q hq ε hε)⟩
  have hKc : IsClosed (rawCore (surfaceInput x ω) a) := isClosed_iInter fun _ => isClosed_closure
  have hmass := core_mass H.fine H.spatial H.upper (fun a => isClosed_iInter fun _ => isClosed_closure) a
  have key : ∀ (V : Ultrafilter ℕ), (V : Filter ℕ) ≤ atTop → ∃ k b, (∀ᶠ j in (V : Filter ℕ), i j = c j k) ∧
      rawCore (surfaceInput x ω) a = closure (sideDomain (occurrenceLoop k) b) := by
    intro V hV
    rcases hlim i V hV with h | ⟨o, ho⟩
    · refine absurd h (barrier_big B hV fun hsub => hmass.ne' ?_)
      rcases hsub.eq_empty_or_singleton with e | ⟨z, e⟩
      · rw [e]; exact measure_empty
      · rw [e]; exact H.sphere.no_atoms z
    · obtain ⟨⟨hs, hi⟩, h0⟩ := H.sphere.loops o
      obtain ⟨b, hb⟩ := barrier_side B hV hs hi ho hKc (fun hsub => hmass.ne' (measure_mono_null hsub h0))
        (fun y hy => far_of_upper (H.upper a) hy) (fun y ε hε => by
          filter_upwards [H.fine.full a] with j ⟨d, hc, _⟩
          obtain ⟨q, rfl⟩ := (x.primary.placement ω j).surjective y
          obtain ⟨t, ht⟩ := flags_cover _ q
          refine ⟨_, ?_, by rwa [dist_self]⟩
          by_cases h : range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ d.disk.cell
          · left
            show _ ∈ finitePrimaryCell x.primary ω j a
            unfold finitePrimaryCell; rw [hc]
            exact mem_image_of_mem _ (h ht)
          · right
            exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨d, hc, h⟩, ht⟩))
      exact ⟨o, b, G.caught hV ho, hb⟩
  obtain ⟨k, b, -, hb⟩ := key (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  refine ⟨k, b, ?_, hb⟩
  have h1 : ∀ᶠ j in atTop, i j = c j k := by
    refine mem_iff_ultrafilter.2 fun V hV => ?_
    obtain ⟨k', b', h2, h3⟩ := key V hV
    have h4 : k' = k := by
      by_contra hn
      have h5 := G.chosen.apart k' k hn
      rw [← sides _ (H.sphere.loops k').1.1 (H.sphere.loops k').1.2 b', ← h3, hb,
        sides _ (H.sphere.loops k).1.1 (H.sphere.loops k).1.2 b, disjoint_self] at h5
      exact (P170.trace_nonempty _).ne_empty h5
    rw [h4] at h2; exact h2
  filter_upwards [h1, hi] with j h2 h3
  rw [← h2]; exact h3

/-- **Every loop of the limit is the ring of a positive node.** -/
theorem every_loop (k : Occ x ω) : ∃ (a : S12.Address) (v : S12.PrimaryNode), (x.primary.limit ω).tree a = .inr v ∧ v.2.1 = true ∧
    ∀ᶠ j in atTop, ∃ d, finiteCaller (x.primary.finite j ω) a = some d ∧ d.positive = true ∧ Ringed d.disk (c j k) := by
  have H := G.sound
  by_contra hno
  replace hno : ∀ (a : S12.Address) (v : S12.PrimaryNode), (x.primary.limit ω).tree a = .inr v → v.2.1 = true →
      ¬ ∀ᶠ j in atTop, ∃ d, finiteCaller (x.primary.finite j ω) a = some d ∧ d.positive = true ∧ Ringed d.disk (c j k) :=
    fun a v h1 h2 h3 => hno ⟨a, v, h1, h2, h3⟩
  -- no positive disk is ringed by the loop
  have hF : ∀ a, ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d → d.positive = true → ¬ Ringed d.disk (c j k) := by
    intro a
    obtain ⟨v, hv⟩ : ∃ v, (x.primary.limit ω).tree a = .inr v := P1160.present_all H.fine.good a
    by_cases hp : v.2.1 = true
    · obtain ⟨k', b, h1, -⟩ := G.node_loop hv hp
      have hk : k' ≠ k := by
        rintro rfl
        exact hno a v hv hp h1
      filter_upwards [h1, G.chosen.ne hk] with j ⟨d', h2, _, h3⟩ h4 d h5 _ h6
      cases h2.symm.trans h5
      exact h4 (ring_unique h3 h6)
    · filter_upwards [signs_ev hv (H.labels a)] with j h1 d h2 h3
      exact absurd ((h1 d h2).1.symm.trans h3) hp
  set ε := (occurrenceLoop k).diameter / 2 with hεd
  have h0 : 0 < (occurrenceLoop k).diameter := occurrence_pos k
  have hε : 0 < ε := by positivity
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hbig : ∀ᶠ j in atTop, Big x ω ε j (c j k) := by
    by_contra hb
    have h1 : ∃ᶠ j in atTop, ¬ Big x ω ε j (c j k) := not_eventually.1 hb
    have h2 : ∃ᶠ j in atTop, (loopOf (η j (c j k))).diameter ≤ ε := h1.mono fun j hj => by
      refine diam_le_of_forall_dist_le hε.le fun u hu v hv => ?_
      rw [(G.chosen.tour j (c j k)).trace] at hu hv
      by_contra hd
      exact hj ⟨u, hu, v, hv, not_le.1 hd⟩
    have h3 : ∀ᶠ j in atTop, ε < (loopOf (η j (c j k))).diameter := by
      filter_upwards [Metric.tendsto_nhds.1 (G.chosen.conv k) (ε / 2) (by positivity)] with j hj
      have := (abs_lt.1 (diam_near _ _ hj)).1
      linarith
    obtain ⟨j, h4, h5⟩ := (h2.and_eventually h3).exists
    exact absurd h5 (not_lt.2 h4)
  have key : ∀ n : ℕ, ∃ a : S12.Address, n ≤ a.length ∧ ∀ᶠ j in (V : Filter ℕ), Inside x ω a j (c j k) := by
    intro n
    induction n with
    | zero =>
      have h1 : ∀ᶠ j in (V : Filter ℕ), Inside x ω [] j (c j k) ∨ Inside x ω [0] j (c j k) := by
        filter_upwards [(H.fine.full []).filter_mono hV, (hF []).filter_mono hV] with j ⟨d, h2, h2'⟩ h3
        have h4 := h2
        unfold finiteCaller at h4
        obtain ⟨pair, hp, h5⟩ := Option.bind_eq_some_iff.1 h4
        have hc : c j k ≠ (markedLoop (x.primary.finite j ω)).loop := by
          intro hc
          refine h3 d h2 (by cases Option.some.inj h5; rfl) ?_
          rw [hc]
          exact root_ringed (H.bit j) false h2 h2'
        refine (in_root hp hc).imp (fun h => ⟨freshCaller _ pair.1 true, ?_, h⟩) (fun h => ⟨freshCaller _ pair.2 true, ?_, h⟩)
        · unfold finiteCaller; rw [hp]; rfl
        · unfold finiteCaller; rw [hp]; rfl
      rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
      · exact ⟨_, Nat.zero_le _, h1⟩
      · exact ⟨_, Nat.zero_le _, h1⟩
    | succ n ih =>
      obtain ⟨a, h1, h2⟩ := ih
      obtain ⟨i, h3⟩ := go_down H.fine H.bit hε hV (hbig.filter_mono hV) (fun a => (hF a).filter_mono hV) h2
      refine ⟨_, ?_, h3⟩
      unfold P873.child
      split_ifs with h4
      · subst h4; simpa using h1
      · simpa using h1
  obtain ⟨K, hK⟩ := G.small ε hε
  obtain ⟨a, h1, h2⟩ : ∃ a : S12.Address, K ≤ Encodable.encode a ∧ ∀ᶠ j in (V : Filter ℕ), Inside x ω a j (c j k) := by
    have hfin : {a : S12.Address | Encodable.encode a < K}.Finite := (finite_lt_nat K).preimage Encodable.encode_injective.injOn
    obtain ⟨m, hm⟩ := (hfin.image List.length).bddAbove
    obtain ⟨a, h1, h2⟩ := key (m + 1)
    refine ⟨a, not_lt.1 fun h3 => ?_, h2⟩
    have := hm (mem_image_of_mem _ (show a ∈ {a : S12.Address | _} from h3))
    omega
  obtain ⟨j, ⟨⟨d, h3, h4⟩, h5⟩, h6⟩ := ((h2.and ((hK a h1).filter_mono hV)).and (hbig.filter_mono hV)).exists
  refine h6.not_small (trace_cell (P872.exact_caller _ _ h3) h4) fun u hu v hv => ?_
  have e : finitePrimaryCell x.primary ω j a = x.primary.placement ω j '' d.disk.cell := by unfold finitePrimaryCell; rw [h3]
  rw [← e] at hu hv
  exact h5 u hu v hv

end Good
end CriticalFK.P1858
#print axioms CriticalFK.P1858.Good.every_loop
