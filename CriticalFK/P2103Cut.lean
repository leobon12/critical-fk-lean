import CriticalFK.P2103Finite
import CriticalFK.P2078Steps
import CriticalFK.P2080

/-! P2103, part 2 (one good sample, `P2111.Ok`): sets A j of steps of one caller a, given by a condition P j k on the step number k and nothing else (`Cut`). No limit of the ends of the sets is assumed. Dichotomy for a child i of a
with its step K: if P holds at K for infinitely many sizes, the limit contains the cell of i (`cut_in`); if not, the limit does not meet the inner part of any positive node below i (`cut_out`).
So, if the limit is the closure of the children of a caller a' with births in Q, then a = a', and Q holds at a birth if and only if P holds at its step for infinitely many sizes (`spot_read`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2103
open S48 hiding cells
open I01 S08 P1587 P1761 P2111 P1153 P2078 P2080
open P598 (core rest kid BornAt nodeAt lifeOf)
open P2036 (nd)
open P1822 (Node)
open P1847 (Kid)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The sets A consist of the steps of a which satisfy P. -/
structure Cut (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (A : P1823.Parts x.primary ω) (P : ℕ → ℕ → Prop) : Prop where
  sub : ∀ᶠ j in atTop, ∀ c, finiteCaller (x.primary.finite j ω) a = some c → A j ⊆ c.disk.cell
  inn : ∀ᶠ j in atTop, ∀ k e, P j k → (requestTrace (x.primary.finite j ω) a)[k]? = some e → e.child.cell ⊆ A j
  out : ∀ᶠ j in atTop, ∀ k e, ¬ P j k → (requestTrace (x.primary.finite j ω) a)[k]? = some e → ∀ m L, Ringed m L → range m.dart ⊆ range e.child.dart → Clear m (A j)

/-- The limit before the chart. -/
abbrev lim (x : RawSurfaceData Ω) (ω : Ω) (A : P1823.Parts x.primary ω) : Set ST1.Sphere := spatialUpperLimit fun j => x.primary.placement ω j '' A j

/-- Every child has its birth and its step. -/
theorem kid_birth (O : Ok x ω) (a : S12.Address) (i : ℕ) : ∃ k τ K, BornAt (surfaceInput x ω) a i k τ ∧ Kid x.primary ω a (nd (surfaceInput x ω) a) τ K i := by
  have H := O.fit.sam.fine
  obtain ⟨K, τ, h0, h1, h2⟩ := P1483.kid_step H.base H.full (tree_at O a) i
  obtain ⟨k, hk⟩ := born_of O.fit h0 ⟨h1, h2⟩
  exact ⟨k, τ, K, hk, h1, h2⟩

theorem cut_in (O : Ok x ω) {a : S12.Address} {A : P1823.Parts x.primary ω} {P : ℕ → ℕ → Prop} (C : Cut x ω a A P) {i : ℕ} {τ : ℝ≥0} {K : ℕ → ℕ}
    (hK : Kid x.primary ω a (nd (surfaceInput x ω) a) τ K i) (h : ∃ᶠ j in atTop, P j (K j)) : rawCore (surfaceInput x ω) (P873.child a i) ⊆ lim x ω A := by
  refine fun z hz => mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, h1, h2, ⟨w, hw, hd⟩, ⟨e, c, q1, q2, q3⟩, h4⟩ :=
    (h.and_eventually (C.inn.and ((core_near O.fit _ hz hε).and (hK.2.and (eventually_ge_atTop k))))).exists
  rw [P1374.kid_cell q3] at hw
  exact ⟨w, mem_iUnion₂.2 ⟨j, h4, image_mono (h2 _ e h1 q1) hw⟩, hd⟩

theorem cut_out (O : Ok x ω) {s : Bool} {l : List ℕ} {A : P1823.Parts x.primary ω} {P : ℕ → ℕ → Prop} (C : Cut x ω (sideAddress s l) A P) {i : ℕ} {τ : ℝ≥0} {K : ℕ → ℕ}
    (hK : Kid x.primary ω (sideAddress s l) (nd (surfaceInput x ω) (sideAddress s l)) τ K i) (h : ¬ ∃ᶠ j in atTop, P j (K j)) {t : List ℕ}
    (hm : Node (x.primary.limit ω).tree (sideAddress s (l ++ [i] ++ t))) : Disjoint (interior (rawCore (surfaceInput x ω) (sideAddress s (l ++ [i] ++ t)))) (lim x ω A) := by
  refine off_limit O.sound hm ?_
  filter_upwards [C.out, not_frequently.1 h, hK.2, ringed_ev O.sound hm] with j h1 h2 ⟨e, c, q1, q2, q3⟩ ⟨cm, L, h3, h4⟩ cm' h5
  cases h3.symm.trans h5
  refine h1 _ e h2 q1 _ L h4 ?_
  rw [P1479.child_address] at q3
  obtain ⟨pair, r1, r2⟩ := P1702.side_caller h3
  obtain ⟨pair', r1', r3⟩ := P1702.side_caller q3
  cases r1.symm.trans r1'
  rw [P910.descend_append, r3] at r2
  have := P913.descend_subset _ r2
  rwa [P505.detachedCaller_disk] at this

theorem cut_sub (O : Ok x ω) {a : S12.Address} {A : P1823.Parts x.primary ω} {P : ℕ → ℕ → Prop} (C : Cut x ω a A P) : lim x ω A ⊆ rawCore (surfaceInput x ω) a := by
  rw [← cell_limit O.fit a]
  refine P2078.upper_mono ?_
  filter_upwards [C.sub, O.fit.sam.fine.full a] with j h ⟨c, hc, _⟩
  unfold finitePrimaryCell
  rw [hc]
  exact image_mono (h c hc)

/-- The closed union of the children, as in P2080. -/
theorem cells_eq (s : Bool) (l : List ℕ) (Q : ℝ≥0 → Prop) : closure (kidsRaw x ω (sideAddress s l) Q) = cells x ω s l (born x ω (sideAddress s l) Q) := by
  unfold kidsRaw cells born
  simp only [P2066.kid_child, P1479.child_address]

theorem core_cells (O : Ok x ω) (s : Bool) (l : List ℕ) : rawCore (surfaceInput x ω) (sideAddress s l) = cells x ω s l (born x ω (sideAddress s l) fun τ => 0 < τ) := by
  rw [← cells_eq]
  have h := rest_zero O.fit (sideAddress s l)
  change kids (surfaceInput x ω) (sideAddress s l) (fun τ => 0 < τ) = _ at h
  rw [kids_chart, core_chart] at h
  exact ((Φ x ω).injective.image_injective h).symm

/-- A child whose cell lies in the union of children of the same caller is one of them. -/
theorem kid_mem (O : Ok x ω) {s : Bool} {l : List ℕ} {T : Set ℕ} {i : ℕ} (h : rawCore (surfaceInput x ω) (sideAddress s (l ++ [i])) ⊆ cells x ω s l T) : i ∈ T := by
  obtain ⟨-, e, j, hj, h3⟩ := cover O h
  rw [List.append_assoc, List.prefix_append_right_inj] at h3
  obtain rfl : j = i := by simpa using h3
  exact hj

theorem kid_sub {s : Bool} {l : List ℕ} {T : Set ℕ} {i : ℕ} (hi : i ∈ T) : rawCore (surfaceInput x ω) (sideAddress s (l ++ [i])) ⊆ cells x ω s l T :=
  (subset_biUnion_of_mem (u := fun i => rawCore (surfaceInput x ω) (sideAddress s (l ++ [i]))) hi).trans subset_closure

/-- **The limit shows the caller and the steps.** The last hypothesis excludes that the limit is the whole cell of one child. -/
theorem spot_read (O : Ok x ω) {a a' : S12.Address} {A : P1823.Parts x.primary ω} {P : ℕ → ℕ → Prop} (C : Cut x ω a A P) {Q : ℝ≥0 → Prop}
    (hT : (born x ω a' Q).Nontrivial) (hL : lim x ω A = closure (kidsRaw x ω a' Q))
    (hw : (∃ i k τ, BornAt (surfaceInput x ω) a' i k τ ∧ ¬ Q τ) ∨ ∀ j k k', k ≤ k' → P j k → P j k') :
    a = a' ∧ ∀ i k τ K, BornAt (surfaceInput x ω) a i k τ → Kid x.primary ω a (nd (surfaceInput x ω) a) τ K i → (Q τ ↔ ∃ᶠ j in atTop, P j (K j)) := by
  obtain ⟨s, l, rfl⟩ : ∃ s l, a = sideAddress s l := ⟨_, _, (P661.sideAddress_sideOf a).symm⟩
  obtain ⟨s', l', rfl⟩ : ∃ s l, a' = sideAddress s l := ⟨_, _, (P661.sideAddress_sideOf a').symm⟩
  rw [cells_eq] at hL
  -- a child which holds a child of the limit is in the cut
  have inside : ∀ {i τ K t i'}, Kid x.primary ω (sideAddress s l) (nd (surfaceInput x ω) (sideAddress s l)) τ K i → s' = s → l' ++ [i'] = l ++ [i] ++ t →
      i' ∈ born x ω (sideAddress s' l') Q → ∃ᶠ j in atTop, P j (K j) := by
    intro i τ K t i' hK hs ht hi'
    by_contra hn
    subst hs
    obtain ⟨e, -, hm⟩ := deep_node O s' (l' ++ [i']) 0
    obtain ⟨z, hz⟩ := inner_ne O.sound hm
    have h1 := hL.symm.subset (kid_sub hi' (core_sub O.sound s' (l' ++ [i']) e (interior_subset hz)))
    rw [ht, List.append_assoc] at hm hz
    exact disjoint_left.1 (cut_out O C hK hn hm) hz h1
  have hsub := cut_sub O C
  rw [hL, core_cells O] at hsub
  obtain ⟨rfl, t, rfl⟩ := cells_prefix O hT hsub
  rcases t with _ | ⟨i, t⟩
  · rw [List.append_nil] at *
    refine ⟨rfl, fun i k τ K hb hK => ⟨fun hq => inside hK rfl (t := []) (by simp) ⟨k, τ, hb, hq⟩, fun h => ?_⟩⟩
    have h1 := cut_in O C hK h
    rw [hL, P1479.child_address] at h1
    obtain ⟨k', τ', h2, h3⟩ := kid_mem O h1
    rwa [once O hb h2]
  · exfalso
    obtain ⟨k, σ, K, hb, hK⟩ := kid_birth O (sideAddress s l) i
    obtain ⟨i₁, hi₁⟩ := hT.nonempty
    have hin := inside hK rfl (t := t ++ [i₁]) (by simp) hi₁
    rcases hw with ⟨i₀, k₀, τ₀, h1, h2⟩ | hP
    · have h3 := cut_in O C hK hin
      rw [hL, P1479.child_address] at h3
      have h4 : rawCore (surfaceInput x ω) (sideAddress s (l ++ i :: t ++ [i₀])) ⊆ rawCore (surfaceInput x ω) (sideAddress s (l ++ [i])) := by
        have := core_sub O.sound s (l ++ [i]) (t ++ [i₀])
        simpa using this
      obtain ⟨k', τ', h5, h6⟩ := kid_mem O (h4.trans h3)
      exact h2 (once O h1 h5 ▸ h6)
    · have F := P2066.facts_of O.fit
      obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (F.tree.last _ σ (F.jump_of hb).1)
      obtain ⟨i₂, k₂, σ₂, h3, h4, -⟩ := birth O (sideAddress s l) (ENNReal.coe_lt_coe.1 h1) h2
      obtain ⟨K₂, hK₂⟩ := kid_of O.fit h3
      have g := O.fit.sam.fine.base
      have hv := tree_at O (sideAddress s l)
      have h5 := cut_in O C hK₂ ((hin.and_eventually (P1374.lt_ev g tendsto_id (P1374.at_tendsto g hv hK.1) (P1374.at_tendsto g hv hK₂.1) (NNReal.coe_lt_coe.2 h4))).mono
        fun j hj => hP j _ _ hj.2.le hj.1)
      rw [hL, P1479.child_address] at h5
      obtain ⟨-, e, i₃, -, h6⟩ := cover O h5
      have h7 : l ++ [i] <+: l ++ [i₂] ++ e := (List.IsPrefix.trans ⟨t ++ [i₃], by simp⟩ h6)
      rw [List.append_assoc, List.prefix_append_right_inj] at h7
      obtain rfl : i = i₂ := by simpa using h7
      exact h4.ne (once O hb h3)

end CriticalFK.P2103
