import CriticalFK.P873Tree
import CriticalFK.P872Plan

/-! P873: from one fine schedule to `Patching`. The given charts are not used: a schedule which
is fine on the whole sphere and has a reserve in a given open set does it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (InteriorSeeds)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem upperLimit_subset {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} (hK : IsClosed K)
    (h : ∀ᶠ j in atTop, A j ⊆ K) : spatialUpperLimit A ⊆ K := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  exact (iInter_subset _ k).trans (closure_minimal (iUnion₂_subset hk) hK)

/-- A kept disk whose closed limit cell lies in `U` is a reserve in `U`. -/
theorem reserve_of_keeps {h : ℕ} {m : MosaicMarks} {i : ℕ} {a : S12.Address} {v : S12.PrimaryNode}
    {U : Set ST1.Sphere} (hk : Keeps p ω h m i a) (hU : IsOpen U)
    (hsub : closure ((p.limit ω).cell a) ⊆ U) (hP : Tendsto p.scale atTop atTop)
    (hv : (p.limit ω).tree a = .inr v) (hper : 0 < (p.limit ω).perimeter a)
    (har : 0 < (p.limit ω).area a) (hfin : (p.limit ω).area a < ⊤)
    (hcell : ∀ ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell p ω j a,
      ∃ w ∈ (p.limit ω).cell a, dist z w < ε)
    (hf : P872.FlagsSmall p ω)
    (hnode : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) :
    P537.Reserve p ω h m U := by
  obtain ⟨δ, hδ, hδU⟩ := (isClosed_closure (s := (p.limit ω).cell a)).isCompact.exists_cthickening_subset_open
    hU hsub
  set K := Metric.cthickening δ (closure ((p.limit ω).cell a))
  have hK : IsClosed K := Metric.isClosed_cthickening
  have hreg : ∀ᶠ j in atTop, retainedCell p j ω h m i ⊆ K ∧ retainedStar p j ω h m i ⊆ K := by
    filter_upwards [hk.2, hcell (δ/2) (half_pos hδ), P872.star_near hf (half_pos hδ)]
      with j ⟨c, q, z, hc, hq, hqc, _, _⟩ h1 h2
    have hfc : retainedCell p j ω h m i = finitePrimaryCell p ω j a := by
      rw [P537.retainedCell_of_getElem p j ω h m i _ hq, hqc]
      simp only [finitePrimaryCell, hc]
    have near : ∀ y, (∃ w ∈ retainedCell p j ω h m i, dist y w < δ/2) → y ∈ K := by
      rintro y ⟨w, hw, hyw⟩
      rw [hfc] at hw
      obtain ⟨w', hw', hww⟩ := h1 w hw
      refine Metric.mem_cthickening_of_dist_le y w' _ _ (subset_closure hw') ?_
      linarith [dist_triangle y w w']
    exact ⟨fun y hy => near y (h2 h m i y (Or.inl hy)), fun y hy => near y (h2 h m i y (Or.inr hy))⟩
  obtain ⟨hperT, harT⟩ := kept_limits hk hP hv hnode
  have key : ∀ {r : S12.Retention 0 ST1.Sphere}, r.terminal i = true → r.pieces i ⊆ K →
      r.star i ⊆ K → 0 < r.perimeter i → 0 < r.area i → r.area i < ⊤ → P537.StrongReserve r U :=
    fun h1 h2 h3 h4 h5 h6 => ⟨i, h1, (union_subset h2 h3).trans hδU, h4, h5, h6⟩
  constructor
  · refine key hk.1 (upperLimit_subset hK (hreg.mono fun _ h => h.1))
      (upperLimit_subset hK (hreg.mono fun _ h => h.2)) ?_ ?_ ?_
    · change 0 < liminf _ _; rw [hperT.liminf_eq]; exact hper
    · change 0 < liminf _ _; rw [harT.liminf_eq]; exact har
    · change liminf _ _ < ⊤; rw [harT.liminf_eq]; exact hfin
  · filter_upwards [hreg, hperT.eventually_const_lt hper, harT.eventually_const_lt har,
      harT.eventually_lt_const hfin] with j h1 h2 h3 h4
    exact key hk.1 h1.1 h1.2 h2 h3 h4

/-- A set which contains a piece of positive area contains an open set. -/
theorem open_of_reserve {W : Set ST1.Sphere} {h : ℕ} {m : MosaicMarks} {j : ℕ}
    (hr : P537.StrongReserve (finiteRetention p P537.noBuffers j ω h m) W) :
    ∃ U ⊆ W, IsOpen U ∧ U.Nonempty := by
  obtain ⟨i, -, hsub, -, har, -⟩ := hr
  change 0 < retainedArea p j ω h m i at har
  unfold retainedArea at har
  cases ha : mosaicPieceAt (p.finite j ω) (p.scale j) h m i with
  | none => simp [ha] at har
  | some a =>
    rw [ha, Option.map_some, Option.getD_some] at har
    have hc : retainedCell p j ω h m i ⊆ W := subset_union_left.trans hsub
    rw [P537.retainedCell_of_getElem p j ω h m i a ha] at hc
    obtain ⟨t, ht⟩ : ∃ t : ST1.Flag (ST4.size (p.finite j ω).1), range (ST1.flagInclusion
        (ST1.representative (p.finite j ω).2.1.1.1).1.val t) ⊆ a.cell := by
      by_contra! hn
      unfold MosaicPiece.area at har
      dsimp only at har
      rw [Finset.filter_eq_empty_iff.mpr fun t _ => hn t] at har
      simp at har
    set M := ST1.representative (p.finite j ω).2.1.1.1 with hM
    let F : Set ST1.Sphere := ⋃ s ∈ (Finset.univ.erase t : Finset (ST1.Flag (ST4.size (p.finite j ω).1))),
      p.placement ω j '' range (ST1.flagInclusion M.1.val s)
    have hF : IsClosed F := by
      refine (Finset.isCompact_biUnion _ fun s _ => ?_).isClosed
      exact (isCompact_range (P489.spot_continuous _ s)).image (p.placement ω j).continuous
    refine ⟨Fᶜ, fun z hz => ?_, hF.isOpen_compl, p.placement ω j
      (ST1.flagInclusion M.1.val t P874.centre), ?_⟩
    · obtain ⟨y, rfl⟩ := (p.placement ω j).surjective z
      obtain ⟨⟨s, r⟩, rfl⟩ := Quotient.exists_rep y
      by_cases hst : s = t
      · subst hst
        exact hc ⟨_, ht ⟨r, rfl⟩, rfl⟩
      · exact (hz (show _ ∈ F from mem_iUnion₂.mpr ⟨s, Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩,
          _, ⟨r, rfl⟩, rfl⟩)).elim
    · intro hz
      obtain ⟨s, hs, y, ⟨r, rfl⟩, hy⟩ := mem_iUnion₂.mp hz
      have := (P874.centre_flag ((p.placement ω j).injective hy).symm).2
      exact (Finset.mem_erase.mp hs).1 this

/-- What is used of the contract at one sample. -/
structure Sample (p : PrimaryData Ω) (ω : Ω) : Prop where
  scale : Tendsto p.scale atTop atTop
  scale0 : ∀ j, 0 < p.scale j
  cut : ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧
    0 < palmBlue (p.finite j ω)
  life : ∀ a v, (p.limit ω).tree a = .inr v → 0 < v.2.2.2.2.1
  present : Present p ω []
  closed : S12.PrefixClosed (p.limit ω).tree
  flags : P872.FlagsSmall p ω
  cells : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell p ω j a,
    ∃ w ∈ (p.limit ω).cell a, dist z w < ε
  mesh : ∀ ε : ℝ, 0 < ε → ∃ A : Finset S12.Address, ∀ a ∉ A, Present p ω a →
    ∀ x ∈ (p.limit ω).cell a, ∀ y ∈ (p.limit ω).cell a, dist x y < ε
  node : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
    (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))
  fill : ∀ U : Set ST1.Sphere, IsOpen U → U.Nonempty → ∃ a, Present p ω a ∧
    closure ((p.limit ω).cell a) ⊆ U ∧ 0 < (p.limit ω).perimeter a ∧ 0 < (p.limit ω).area a ∧
      (p.limit ω).area a < ⊤
  limits : ∀ h, ∀ᵐ m ∂mosaicMarkLaw, P872.LimitsAt p ω h m

theorem Sample.small (H : Sample p ω) {a : S12.Address} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ (p.limit ω).cell a, ∀ y ∈ (p.limit ω).cell a, dist x y < ε / 2) :
    ∀ᶠ j in atTop, Small ε (finitePrimaryCell p ω j a) := by
  filter_upwards [H.cells a (ε / 4) (by positivity)] with j hj x hx y hy
  obtain ⟨x', hx', d1⟩ := hj x hx
  obtain ⟨y', hy', d2⟩ := hj y hy
  have d3 := h x' hx' y' hy'
  have := dist_triangle4 x x' y' y
  rw [dist_comm] at d2
  linarith

theorem Sample.red (H : Sample p ω) : Present p ω [0] := by
  rcases ht : (p.limit ω).tree [0] with ⟨⟩ | v
  · obtain ⟨j, hj⟩ := ((P872.present_ae (H.node [0])).1 ht).exists
    obtain ⟨pair, hp⟩ := (H.cut j).1
    simp [finiteCaller, hp, descendCaller] at hj
  · exact ⟨v, ht⟩

/-- A present caller has a step, so its disk has a boundary. -/
theorem Sample.alive (H : Sample p ω) {a : S12.Address} (ha : Present p ω a) :
    ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ 0 < c.disk.filling.1 := by
  obtain ⟨v, hv⟩ := ha
  filter_upwards [(P872.present_ae (H.node a)).2 v hv (H.life a v hv)] with j ⟨c, hc, hl⟩
  refine ⟨c, hc, ?_⟩
  have hz : requestState (p.finite j ω) a 0 = some (birth _ c) := by
    simp [requestState, hc, birth]
  have he : (requestTrace (p.finite j ω) a)[0]? = some ((callerTrace (p.finite j ω).2.1 c)[0]) := by
    simp [requestTrace, hc, hl]
  exact P874.valid_pos (P872.request_step hz he).1.1

theorem Sample.root (H : Sample p ω) : ∀ᶠ j in atTop, RootExact (p.finite j ω) := by
  filter_upwards [H.alive H.present, H.alive H.red] with j ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
  obtain ⟨e1, e2, e3⟩ := P872.roots_split (H.cut j).1 (H.cut j).2
  exact ⟨⟨c, h1, h2⟩, ⟨d, h3, h4⟩, e1, e2, e3⟩

theorem Sample.way (H : Sample p ω) {q : S12.Address} (hq : Present p ω q) :
    ∀ a, a <+: q → Present p ω a := by
  rintro a ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simpa using hq
  | append_singleton t i ih =>
    refine ih (H.closed (a ++ t) i ?_)
    change Present p ω (a ++ t ++ [i])
    rwa [List.append_assoc]

/-- **One schedule: fine on the whole sphere, with a reserve in `U`.** -/
theorem fine_reserve (H : Sample p ω) (hring : ∀ δ : ℝ, 0 < δ → FineRing p ω δ)
    (hchart : ∀ δ : ℝ, 0 < δ → ∀ a, Present p ω a → ∀ (I : Finset ℕ) n, Follows p ω n a →
      FineChart p ω δ n a I)
    {δ : ℝ} (hδ : 0 < δ) {U : Set ST1.Sphere} (hU : IsOpen U) (hne : U.Nonempty) :
    P537.Supported p ω (fun h m => P537.SmallNear p ω h m univ δ ∧ P537.Reserve p ω h m U) := by
  obtain ⟨x, hx⟩ := hne
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨q, hqP, hqU, hper, har, hfin⟩ := H.fill (U ∩ Metric.ball x (δ / 16))
    (hU.inter Metric.isOpen_ball) ⟨x, hx, Metric.mem_ball_self (by positivity)⟩
  have hqs : ∀ᶠ j in atTop, Small (δ / 4) (finitePrimaryCell p ω j q) := by
    refine H.small hε fun y hy z hz => ?_
    have h1 := Metric.mem_ball.mp (hqU (subset_closure hy)).2
    have h2 := Metric.mem_ball.mp (hqU (subset_closure hz)).2
    linarith [dist_triangle_right y z x]
  obtain ⟨A, hA⟩ := H.mesh (δ / 4 / 2) (by positivity)
  let T : Finset S12.Address := (A ∪ q.inits.toFinset).erase q
  have s1 : ∀ a, Present p ω a → a ∉ T →
      ∀ᶠ j in atTop, Small (δ / 4) (finitePrimaryCell p ω j a) := by
    intro a ha haT
    by_cases haq : a = q
    · exact haq ▸ hqs
    · refine H.small hε (hA a (fun haA => haT ?_) ha)
      exact Finset.mem_erase.mpr ⟨haq, Finset.mem_union_left _ haA⟩
  have s2 : ∀ a, a <+: q → a ≠ q → a ∈ T := fun a ha hne =>
    Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ (by simpa using ha)⟩
  obtain ⟨h, r, i, hmain⟩ := fine_schedule (T := T) (q := q) H.scale H.scale0 H.root
    (hring _ hε) ⟨H.present, H.red⟩ s1 (fun a _ ha n hn => hchart _ hε a ha _ n hn) s2
    (by simp [T]) (H.way hqP)
  obtain ⟨v, hv⟩ := hqP
  have hae : ∀ᵐ u ∂seedsLaw, eventuallyAdmissible p ω h (u, r) ∧
      P537.SmallNear p ω h (u, r) univ δ ∧ P537.Reserve p ω h (u, r) U := by
    filter_upwards [P872.interior_ae, P872.slice_ae (H.limits h) r] with u hu hlu
    obtain ⟨h1, h2⟩ := hmain u hu
    have ha : eventuallyAdmissible p ω h (u, r) := h1.mono fun _ hj => hj.1
    exact ⟨ha, P872.smallNear_of_cells H.flags hlu hδ ha (h1.mono fun _ hj => hj.2),
      reserve_of_keeps h2 hU (hqU.trans inter_subset_left) H.scale hv hper har hfin (H.cells q)
        H.flags (H.node q)⟩
  obtain ⟨S, hS, hpos, hh⟩ := P872.support_of_ae (Q := fun m => eventuallyAdmissible p ω h m ∧
    P537.SmallNear p ω h m univ δ ∧ P537.Reserve p ω h m U) r hae
  exact ⟨h, S, hS, hpos, hh⟩

/-- **Patching.** -/
theorem patching_of (H : Sample p ω) (hring : ∀ δ : ℝ, 0 < δ → FineRing p ω δ)
    (hchart : ∀ δ : ℝ, 0 < δ → ∀ a, Present p ω a → ∀ (I : Finset ℕ) n, Follows p ω n a →
      FineChart p ω δ n a I) : P537.Patching p ω := by
  intro δ hδ ι _ V W _ _ hW _
  cases W with
  | none =>
    refine (fine_reserve H hring hchart hδ isOpen_univ univ_nonempty).mono fun h m hm => ?_
    exact ⟨hm.1.mono (subset_univ _), trivial⟩
  | some W =>
    obtain ⟨h, A, -, hpos, hh⟩ := hW
    obtain ⟨m, hm⟩ : A.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      simp [S12.positiveChartSupport, hn] at hpos
    obtain ⟨j, hj⟩ := (hh m hm).2.2.exists
    obtain ⟨U, hUW, hU, hne⟩ := open_of_reserve hj
    refine (fine_reserve H hring hchart hδ hU hne).mono fun h m hm => ?_
    refine ⟨hm.1.mono (subset_univ _), ?_⟩
    have enlarge : ∀ {B} (r : S12.Retention B ST1.Sphere),
        P537.StrongReserve r U → P537.StrongReserve r W := by
      rintro B r ⟨i, ht, hi, hr⟩
      exact ⟨i, ht, hi.trans hUW, hr⟩
    exact ⟨enlarge _ hm.2.1, hm.2.2.mono fun _ hj => enlarge _ hj⟩

end CriticalFK.P873
