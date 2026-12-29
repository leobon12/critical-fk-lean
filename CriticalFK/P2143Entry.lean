import CriticalFK.P2143Table
import CriticalFK.P2143Time
import CriticalFK.P1772
import CriticalFK.P1771Kids
import CriticalFK.P1822Cell

/-! P2143: the tree of an entry, seen as a part of the primary tree (`Placed`), satisfies the conditions `Ready` of the table. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2143
open S08 I01 P1153 P2046
open P1294 (RankedJump jumpSize)

/-! ### Ranks -/

theorem size_shift {X Y : S12.SidePath} {ℓ : ℝ≥0∞} (hR : P1772.Route X ℓ) {θ : ℝ≥0} (hY : ∀ u, Y u = X (θ + u)) {u : ℝ≥0} (hu : 0 < u) :
    jumpSize Y u = |G X (θ + u)| := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have h1 : P966.lft Y u = P966.lft X (θ + u) := by
    refine leftLim_eq_of_tendsto (((P966.lft_tendsto X (θ + u)).comp (P1772.shift_left (s := θ) u)).congr fun r => ?_)
    exact (hY r).symm
  have h2 : jumpSize Y u = ‖P1772.V X (θ + u)‖ := by
    change ‖Y u - P966.lft Y u‖ = ‖X (θ + u) - P966.lft X (θ + u)‖
    rw [h1, hY]
  rw [h2, ← hR.side, PiLp.norm_single, Real.norm_eq_abs]

theorem size_zero (Y : S12.SidePath) : jumpSize Y 0 = 0 := by
  have h := P1772.V_zero Y
  change ‖P1772.V Y 0‖ = 0
  rw [h, norm_zero]

/-- Jumps listed by decreasing size have their numbers as ranks. -/
theorem ranked {X Y : S12.SidePath} {ℓ T : ℝ≥0∞} (hR : P1772.Route X ℓ) {θ : ℝ≥0} (hY : ∀ u, Y u = X (θ + u)) {p : ℕ → ℝ} {σ : ℕ → ℝ≥0}
    (hp : StrictAnti p) (h1 : ∀ k, θ < σ k) (hT : ∀ k, ((σ k - θ : ℝ≥0) : ℝ≥0∞) < T) (h2 : ∀ k, p k = |G X (σ k)|) (h0 : ∀ k, G X (σ k) ≠ 0)
    (all : ∀ s, θ < s → G X s ≠ 0 → ∃ k, σ k = s) (k : ℕ) : RankedJump Y T k (σ k - θ) := by
  have hs : ∀ k, jumpSize Y (σ k - θ) = p k := fun k => by
    rw [size_shift hR hY (tsub_pos_of_lt (h1 k)), add_tsub_cancel_of_le (h1 k).le, h2]
  have pos : ∀ k, 0 < p k := fun k => by rw [h2]; exact abs_pos.2 (h0 k)
  have back : ∀ r, 0 < jumpSize Y r → ∃ i, r = σ i - θ := fun r hr => by
    have hr0 : 0 < r := pos_iff_ne_zero.2 fun h => by rw [h, size_zero] at hr; exact lt_irrefl _ hr
    rw [size_shift hR hY hr0, abs_pos] at hr
    obtain ⟨i, hi⟩ := all _ (lt_add_of_pos_right θ hr0) hr
    exact ⟨i, by rw [hi, add_tsub_cancel_left]⟩
  have e : {r : ℝ≥0 | (r : ℝ≥0∞) < T ∧ jumpSize Y (σ k - θ) < jumpSize Y r} = (fun i => σ i - θ) '' Iio k := by
    ext r
    constructor
    · rintro ⟨-, h⟩
      rw [hs] at h
      obtain ⟨i, rfl⟩ := back r ((pos k).trans h)
      rw [hs] at h
      exact ⟨i, hp.lt_iff_gt.1 h, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hT i, by rw [hs, hs]; exact hp hi⟩
  have inj : Function.Injective fun i => σ i - θ := fun i j h => hp.injective (by rw [← hs i, ← hs j]; exact congrArg _ h)
  refine ⟨tsub_pos_of_lt (h1 k), hT k, by rw [hs]; exact pos k, ?_, ?_, fun r _ h => ?_⟩
  · rw [e]; exact (finite_Iio k).image _
  · rw [e, ncard_image_of_injective _ inj, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
  · rw [hs] at h
    obtain ⟨i, rfl⟩ := back r (h ▸ pos k)
    rw [hs] at h
    rw [hp.injective h]

/-! ### Births in the primary tree -/

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- What is used of one sample. -/
structure Sample (p : PrimaryData Ω) (ω : Ω) : Prop where
  spot : P1471.Spot p ω
  fine : P560.Fine (p.limit ω).tree
  proper : P1694.Proper (p.limit ω).tree
  seq : P1159.Seq p.scale (fun j => p.finite j ω) (p.limit ω).tree
  place : ∀ j, Nonempty (P1159.Placement (p.finite j ω))
  route : ∀ a v, (p.limit ω).tree a = .inr v → P1772.Route (path v) (life v)

theorem births_of (S : Sample p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) : ∃ τ I, Births p ω a v τ I ∧
    ∀ k, P594.perimOf ((p.limit ω).tree (P873.child a k)) = |G (path v) (τ k)| := by
  let H := fun j => (S.place j).some
  obtain ⟨g', -⟩ := P1159.SeqBase_of _ _ _ H S.fine.good S.seq
  have g := S.spot.fine.base
  choose I τ h1 h2 h3 using P1483.kid_step g S.spot.fine.full hv
  have hs : ∀ k, P594.perimOf ((p.limit ω).tree (P873.child a k)) = |G (path v) (τ k)| := fun k => P1696.cuts_size g' S.fine hv (h2 k) (h3 k)
  have anti := P1696.perims_anti g' S.spot.fine.full S.fine a
  refine ⟨τ, I, ⟨h1, h2, h3, fun k k' h => anti.injective ?_, fun s h0 => ?_⟩, hs⟩
  · rw [hs, hs, h]
  · obtain ⟨I', k, hA, hI⟩ := P1374.jump_kid g hv (P1694.top_of ((P1160.node_good S.spot.fine.good hv).last s h0)) h0
    exact ⟨k, S.fine.good.ties a v hv _ _ (h1 k) ((hs k).symm.trans (P1696.cuts_size g' S.fine hv hA hI))⟩

theorem perims (S : Sample p ω) (a : S12.Address) : StrictAnti fun k => P594.perimOf ((p.limit ω).tree (P873.child a k)) := by
  obtain ⟨g', -⟩ := P1159.SeqBase_of _ _ _ (fun j => (S.place j).some) S.fine.good S.seq
  exact P1696.perims_anti g' S.spot.fine.full S.fine a
end

/-! ### The tree of an entry -/

/-- T is the part of the tree t from the address L [] on; the first caller begins at the time θ [], the child number k of a is the child number q a k. -/
structure Placed (t T : S12.PrimaryInput) (L : S12.Address → S12.Address) (q : S12.Address → ℕ → ℕ) (θ : S12.Address → ℝ≥0) : Prop where
  step : ∀ a k, L (a ++ [k]) = P873.child (L a) (q a k)
  mono : ∀ a, StrictMono (q a)
  zero : ∀ a k, θ (a ++ [k]) = 0
  node : ∀ a v, t (L a) = .inr v → (θ a : ℝ) < (life v).toReal ∧
    ∃ w, T a = .inr w ∧ (∀ u, path w u = path v (θ a + u)) ∧ life w = ENNReal.ofReal ((life v).toReal - θ a)
  late : ∀ a v, t (L a) = .inr v → ∀ k τ, G (path v) τ ≠ 0 → P594.perimOf (t (P873.child (L a) k)) = |G (path v) τ| →
    (k ∈ range (q a) → θ a < τ) ∧ (k ∉ range (q a) → τ ≤ θ a)

theorem child_both {a a' : S12.Address} {k k' : ℕ} (h : P873.child a k = P873.child a' k') : a = a' ∧ k = k' := by
  have h1 : a = a' := by rw [← P1822.child_dropLast a k, h, P1822.child_dropLast]
  subst h1
  exact ⟨rfl, P1696.child_inj h⟩

theorem child_length (a : S12.Address) (k : ℕ) : (P873.child a k).length = a.length + 1 := by
  unfold P873.child; split_ifs with h <;> simp [h]

theorem Placed.inj {t T L q θ} (Q : Placed t T L q θ) : Function.Injective L := by
  have len : ∀ a, (L a).length = (L []).length + a.length := fun a => by
    induction a using List.reverseRecOn with
    | nil => simp
    | append_singleton a k ih => rw [Q.step, child_length, ih, List.length_append, List.length_singleton]; ring
  intro a
  induction a using List.reverseRecOn with
  | nil => intro a' h; have := len a'; rw [← h] at this; exact (List.length_eq_zero_iff.1 (by omega)).symm
  | append_singleton a k ih =>
    intro a' h
    rcases List.eq_nil_or_concat' a' with rfl | ⟨b, k', rfl⟩
    · have := len (a ++ [k]); rw [h, List.length_append, List.length_singleton] at this; omega
    · rw [Q.step, Q.step] at h
      obtain ⟨h1, h2⟩ := child_both h
      obtain rfl := ih h1
      rw [(Q.mono a).injective h2]

theorem Placed.normal {t T L q θ} (Q : Placed t T L q θ) (e : EntryMode) : Placed t (normalTree e T) L q θ := by
  refine ⟨Q.step, Q.mono, Q.zero, fun a v hv => ?_, Q.late⟩
  obtain ⟨h1, w, h2, h3, h4⟩ := Q.node a v hv
  refine ⟨h1, ?_⟩
  unfold normalTree
  rw [h2]
  dsimp only
  split_ifs
  · exact ⟨_, rfl, h3, h4⟩
  · exact ⟨_, rfl, h3, h4⟩

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {T : S12.PrimaryInput} {L q θ}

theorem Placed.perim (S : Sample x.primary ω) (Q : Placed (x.primary.limit ω).tree T L q θ) (a : S12.Address) (k : ℕ) :
    P1295.nodePerim (T (a ++ [k])) = P594.perimOf ((x.primary.limit ω).tree (P873.child (L a) (q a k))) := by
  obtain ⟨v, hv⟩ := P1160.present_all S.spot.fine.good (L (a ++ [k]))
  obtain ⟨-, w, h1, h2, -⟩ := Q.node _ _ hv
  have h3 := h2 0
  rw [Q.zero, add_zero] at h3
  rw [← Q.step, hv, h1]
  change path w 0 0 + path w 0 1 = path v 0 0 + path v 0 1
  rw [h3]

/-- **Order of the births.** -/
theorem Placed.born (S : Sample x.primary ω) (Q : Placed (x.primary.limit ω).tree T L q θ) (a : S12.Address) {v}
    (hv : (x.primary.limit ω).tree (L a) = .inr v) {τ I} (B : Births x.primary ω (L a) v τ I)
    (hs : ∀ k, P594.perimOf ((x.primary.limit ω).tree (P873.child (L a) k)) = |G (path v) (τ k)|) (k : ℕ) :
    θ a < τ (q a k) ∧ RankedJump (pathOf (T a)) (lifeOf (T a)) k (τ (q a k) - θ a) := by
  obtain ⟨hθ, w, h1, h2, h3⟩ := Q.node a v hv
  have hl : ∀ k, θ a < τ (q a k) := fun k => (Q.late a v hv _ _ (B.jump _) (hs _)).1 ⟨k, rfl⟩
  refine ⟨hl k, ?_⟩
  rw [h1]
  refine ranked (S.route _ v hv) (Y := path w) h2 ((perims S (L a)).comp_strictMono (Q.mono a)) (σ := fun k => τ (q a k)) hl (fun k => ?_)
    (fun k => hs _) (fun k => B.jump _) (fun s h4 h5 => ?_) k
  · change _ < life w
    rw [h3, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (hl k).le]
    exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 hθ)).2 (sub_lt_sub_right ((P1160.node_good S.spot.fine.good hv).last _ (B.jump _)) _)
  · obtain ⟨n, rfl⟩ := B.all s h5
    by_cases hn : n ∈ range (q a)
    · obtain ⟨k, rfl⟩ := hn; exact ⟨k, rfl⟩
    · exact absurd ((Q.late a v hv _ _ (B.jump _) (hs _)).2 hn) (not_le.2 h4)

/-- **The entry is ready for a table.** -/
theorem Placed.ready (S : Sample x.primary ω) (Q : Placed (x.primary.limit ω).tree T L q θ) (Ψ : ST1.Sphere ≃ₜ ST1.Sphere) {e : EntryMode}
    {pl : S12.Address → ℕ → Bool} (seen : ∀ a k i, pl (a ++ [k]) i = true → (Ψ '' P1822.limitCell x ω (L (a ++ [k])) ∩ ballUnion i).Nonempty) :
    Ready (e, T, pl) fun a k => Ψ '' P1822.limitCell x ω (L (a ++ [k])) := by
  have hu : UniformContinuous Ψ := CompactSpace.uniformContinuous_of_continuous Ψ.continuous
  have pres := P1160.present_all S.spot.fine.good
  refine ⟨fun a => ?_, fun a => ?_, fun a k => ?_, fun a k j => ?_, fun ε hε => ?_, fun a ε hε => ?_, seen⟩
  · obtain ⟨v, hv⟩ := pres (L a)
    obtain ⟨h1, w, h2, h3, -⟩ := Q.node a v hv
    have h4 := h3 0
    rw [add_zero] at h4
    have h5 := fun i => (S.proper.alive _ v hv (θ a) (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (θ a).2 (P1160.node_good S.spot.fine.good hv).life_top).2 h1) i).1
    change 0 < P1295.nodePerim (T a)
    rw [h2]
    change 0 < path w 0 0 + path w 0 1
    rw [h4]
    exact add_pos (h5 0) (h5 1)
  · change StrictAnti fun k => P1295.nodePerim (T (a ++ [k]))
    simp only [Q.perim S]
    exact (perims S (L a)).comp_strictMono (Q.mono a)
  · obtain ⟨v, hv⟩ := pres (L a)
    obtain ⟨τ, I, B, hs⟩ := births_of S hv
    exact ⟨_, (Q.born S a hv B hs k).2⟩
  · rw [Q.step (a ++ [k])]
    exact image_mono (P1822.limitCell_child _ _)
  · obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu ε hε
    obtain ⟨A, hA⟩ := S.spot.mesh (δ / 3) (by positivity)
    refine (A.finite_toSet.preimage (f := L) Q.inj.injOn).subset ?_
    rintro _ ⟨b, k, rfl, h⟩
    by_contra hn
    refine h ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    refine hd ?_
    obtain ⟨y', h1, h2⟩ := Metric.mem_closure_iff.1 (P1822.limitCell_sub S.spot _ hy) (δ / 3) (by positivity)
    obtain ⟨z', h3, h4⟩ := Metric.mem_closure_iff.1 (P1822.limitCell_sub S.spot _ hz) (δ / 3) (by positivity)
    have h5 := hA _ hn (pres _) y' h1 z' h3
    rw [dist_comm] at h4
    linarith [dist_triangle4 y y' z' z]
  · obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu ε hε
    obtain ⟨v, hv⟩ := pres (L a)
    obtain ⟨τ, I, B, hs⟩ := births_of S hv
    obtain ⟨F, hF⟩ := limit_close S.spot hv B hδ
    have hb := Q.born S a hv B hs
    have iff : ∀ g k, Before T a g k ↔ τ (q a g) < τ (q a k) := fun g k => by
      constructor
      · rintro ⟨s, t, h1, h2, h3⟩
        rw [h2.time_unique (hb g).2, h3.time_unique (hb k).2] at h1
        exact lt_of_tsub_lt_tsub_right h1
      · exact fun h => ⟨_, _, tsub_lt_tsub_right_of_le (hb g).1.le h, (hb g).2, (hb k).2⟩
    refine ⟨(F.finite_toSet.preimage (f := q a) (Q.mono a).injective.injOn).toFinset, fun k hk k' hk' he => ?_⟩
    rw [Set.Finite.mem_toFinset, mem_preimage, Finset.mem_coe] at hk hk'
    have key := hF _ hk _ hk' fun f hf => by
      by_cases hr : f ∈ range (q a)
      · obtain ⟨g, rfl⟩ := hr
        have := he g (by rw [Set.Finite.mem_toFinset]; exact hf)
        change Before T a g k ↔ Before T a g k' at this
        rwa [iff, iff] at this
      · have := (Q.late a v hv _ _ (B.jump f) (hs f)).2 hr
        exact iff_of_true (this.trans_lt (hb k).1) (this.trans_lt (hb k').1)
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [Q.step] at hy hz
    exact hd (key y (P1822.limitCell_sub S.spot _ hy) z (P1822.limitCell_sub S.spot _ hz))
end

end CriticalFK.P2143
#print axioms CriticalFK.P2143.Placed.ready
