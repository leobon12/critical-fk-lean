import CriticalFK.P2286Goal
import CriticalFK.P2078Steps

/-! P2286: **at a common cut of tied surfaces the cuts are the same** (`EvenLimits2`). One cell belongs to one address, so the partner of b is b (`partner_id`); the change of time maps births to births of the same cell, and births are dense in
the life of a caller, so it is τ ↦ τ / r (`clock_scaled`); the cuts of y come from cuts of x which are as near to the marks as one likes (`P2114.cuts_near`), and which do not depend on how near, so they are the marks (`exact_pair`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2286
open I01 P701 P598 P1995 P2067 P2069 P2110 P2114 P1622

/-! ### Cuts which do not depend on the distance -/

section Exact
variable {v v' : SurfaceInput} {q q' : MosaicRequests} {u u' : MosaicMarks} {C' : ℕ → Bool → ℝ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {m : ℕ}

theorem time_lim {X : ℕ → ℝ} {Y : ℝ} (hX : Tendsto X atTop (𝓝 Y)) {A b : S12.Address} {t : MosaicTime} {c : P1645.Cut} (h : ∀ n, TimeOf v q u (X n) A b t c) : TimeOf v q u Y A b t c := by
  cases t with
  | start => exact h 0
  | stop => exact h 0
  | mark lo hi k => exact ⟨tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h n).1) hX, (h 0).2⟩
  | beforeJump i => exact h 0
  | afterJump i => exact h 0

theorem frac_lim {X : ℕ → ℝ} {Y : ℝ} (hX : Tendsto X atTop (𝓝 Y)) {t : MosaicTime} {c : ℝ} (h : ∀ n, FracOf (X n) t c) : FracOf Y t c := by
  cases t with
  | start => exact h 0
  | stop => exact h 0
  | mark lo hi k => exact ⟨tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h n).1) hX, (h 0).2⟩
  | beforeJump i => exact h 0
  | afterJump i => exact h 0

theorem tick_lim {X : ℕ → ℕ → Bool → ℝ} {Y : ℕ → Bool → ℝ} (hX : ∀ i e, Tendsto (fun n => X n i e) atTop (𝓝 (Y i e))) {b : S12.Address} {t : Tick} {c : P1645.Cut} (h : ∀ n, TickIs v q u (X n) b t c) : TickIs v q u Y b t c := by
  refine ⟨(h 0).1, ?_⟩
  cases t with
  | start => exact (h 0).2
  | first i =>
    obtain ⟨r, h1, h2, -⟩ := (h 0).2
    refine ⟨r, h1, h2, time_lim (hX i false) fun n => ?_⟩
    obtain ⟨r', h3, -, h4⟩ := (h n).2
    cases h1.symm.trans h3; exact h4
  | last i =>
    obtain ⟨r, h1, h2, -⟩ := (h 0).2
    refine ⟨r, h1, h2, time_lim (hX i true) fun n => ?_⟩
    obtain ⟨r', h3, -, h4⟩ := (h n).2
    cases h1.symm.trans h3; exact h4

/-- **Cuts of v near to C for every distance are the cuts C**, if fractions of rings do not change. -/
theorem exact_pair {C : ℕ → Bool → ℝ} (H : ∀ δ > 0, ∃ X : ℕ → Bool → ℝ, (∀ i e, |X i e - C i e| ≤ δ) ∧ CutPair v v' q u X q' u' C' m φ θ (fun _ => id)) : CutPair v v' q u C q' u' C' m φ θ (fun _ => id) := by
  choose X hX P using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  have lim : ∀ i e, Tendsto (fun n => X n i e) atTop (𝓝 (C i e)) := fun i e => by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => hX n i e) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨(P 0).inj, fun b t c' hb hT => ?_, (P 0).jump, fun i r r' b n s τ e c' hb hc hP hr hF => ?_, fun i t₁ t₁' h1 => ?_⟩
  · choose c hc hc' using fun n => (P n).tick b t c' hb hT
    have same : ∀ n, c n = c 0 := fun n => by
      have h := (hc' n).symm.trans (hc' 0)
      exact Prod.ext ((θ b).injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
    exact ⟨c 0, tick_lim lim fun n => same n ▸ hc n, hc' 0⟩
  · choose c hc hc' using fun j => (P j).slice i r r' b n s τ e c' hb hc hP hr hF
    refine ⟨c', frac_lim (lim i e) fun n => ?_, rfl⟩
    rw [show c' = c n from hc' n]; exact hc n
  · obtain ⟨t, t', h2, -⟩ := (P 0).central i t₁ t₁' h1
    refine ⟨t, t', h2, fun e c' hF => ⟨c', frac_lim (lim i e) fun n => ?_, rfl⟩⟩
    obtain ⟨s, s', h3, h4⟩ := (P n).central i t₁ t₁' h1
    cases h2.symm.trans h3
    obtain ⟨c, h5, h6⟩ := h4 e c' hF
    rw [show c' = c from h6]; exact h5

/-- Only the partners of the first m addresses matter. -/
theorem pair_id {C : ℕ → Bool → ℝ} (P : CutPair v v' q u C q' u' C' m φ θ (fun _ => id)) (h : ∀ b, Encodable.encode b < m → φ b = b) : CutPair v v' q u C q' u' C' m id θ (fun _ => id) := by
  refine ⟨fun b d _ _ e => e, fun b t c' hb hT => P.tick b t c' hb (by rw [h b hb]; exact hT), fun i r' b n' s τ' hb hP => ?_, P.slice, P.central⟩
  obtain ⟨r, n, τ, h1, h2, h3, h4, h5⟩ := P.jump i r' b n' s τ' hb (by rw [h b hb]; exact hP)
  exact ⟨r, n, τ, h1, h2, h3, by rw [h _ h5, h b hb] at h4; exact h4, h5⟩
end Exact

/-! ### Births -/

/-- The nodes in the two units. -/
theorem Shrunk.at {r : ℝ} {m : ℕ} {v v' : SurfaceInput} (S : Shrunk r m v v') (hr : 0 < r) {b : S12.Address} (hb : Encodable.encode b < m) {p : S12.PrimaryNode} (hp : nodeAt v b = some p) :
    ∃ p', nodeAt v' b = some p' ∧ lifeOf p' = lifeOf p / ENNReal.ofReal r ∧ ∀ k t, sideOf p' k t = sideOf p k (Real.toNNReal r * t) / r := by
  have h := S.node b hb
  rw [hp] at h
  cases h' : nodeAt v' b with
  | none => rw [h'] at h; cases h
  | some p' =>
    rw [h'] at h
    have h : P1899.noArea p' = P1899.noArea (convertNode r p) := Option.some.inj h
    have e1 : lifeOf p' = lifeOf p / ENNReal.ofReal r := congrArg lifeOf h
    have e2 : p'.2.2.2.2.2.2.1 = convertPath r p.2.2.2.2.2.2.1 := congrArg (fun p : S12.PrimaryNode => p.2.2.2.2.2.2.1) h
    refine ⟨p', rfl, e1, fun k t => ?_⟩
    unfold sideOf
    rw [e2, P597.convertPath_apply r hr]
    exact (div_eq_inv_mul _ _).symm

/-- **A birth of v is a birth of v'**, at the scaled time. -/
theorem born_scaled {r : ℝ} {m : ℕ} {v v' : SurfaceInput} (S : Shrunk r m v v') (F' : TreeFine v') (hr : 0 < r) {b : S12.Address} (hb : Encodable.encode b < m) {n k τ} (h : BornAt v b n k τ) :
    BornAt v' b n k (τ / Real.toNNReal r) := by
  obtain ⟨p, c, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨p', g1, g2, g3⟩ := S.at hr hb h1
  obtain ⟨c', g4, -, g5⟩ := F'.live (kid b n)
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  obtain ⟨-, s1, -, s2, -⟩ := S.kid b hb n c c' h2 g4
  have s3 : c'.2.1 = c.2.1 := congrArg (fun q : Bool × Bool => q.1) s1
  have s4 : perimOf c' = perimOf c / r := by unfold perimOf; rw [s2, s2, add_div]
  have e : Real.toNNReal r * (τ / Real.toNNReal r) = τ := mul_div_cancel₀ _ hρ.ne'
  refine ⟨p', c', g1, g4, g5, div_pos h4 hρ, ?_, ?_⟩
  · rw [g2, ENNReal.coe_div hρ.ne']
    exact ENNReal.div_lt_div_right (by simpa using hr) ENNReal.ofReal_ne_top h5
  · have t1 : Tendsto (fun t : ℝ≥0 => Real.toNNReal r * t) (𝓝[<] (τ / Real.toNNReal r)) (𝓝[<] τ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ≥0 => Real.toNNReal r * t) (𝓝 (τ / Real.toNNReal r)) (𝓝 (Real.toNNReal r * (τ / Real.toNNReal r))) := (continuous_const.mul continuous_id).tendsto _
        rw [e] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have := mul_lt_mul_of_pos_left (show t < τ / Real.toNNReal r from ht) hρ
        rwa [e] at this
    have t2 := (h6.comp t1).div_const r
    have e2 : (sideOf p k τ + if c.2.1 = true then -perimOf c else perimOf c) / r = sideOf p' k (τ / Real.toNNReal r) + if c'.2.1 = true then -perimOf c' else perimOf c' := by
      rw [g3, e, s3, s4]; split_ifs <;> ring
    rw [e2] at t2
    exact t2.congr fun t => (g3 k t).symm

/-- **Births are dense in the life of a caller.** -/
theorem births_dense {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit x ω) : BirthsDense (surfaceInput x ω) := by
  intro b p s t hp hst ht
  have F := P2066.facts_of S
  have hG := P1160.node_good S.sam.fine.good (F.tree.node b)
  cases Option.some.inj ((F.node_at b).symm.trans hp)
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := hG.jumps hst (by
    have := ENNReal.toReal_mono (F.tree.top b) ht.le
    rw [ENNReal.coe_toReal] at this; exact this)
  obtain ⟨n, h4⟩ := F.tree.jump b τ h3
  obtain ⟨k, h5⟩ := F.born_of h3 h4
  exact ⟨n, k, τ, h5, h1, h2⟩

/-! ### Partners -/

section Env
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ}
  {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} (E : P2110.Env x y z a h ω u ω' h' l' w₀ m φ θ)
include E

/-- One cell has one address. -/
theorem core_one {b d : S12.Address} (h : core .marks (surfaceInput y ω') b = core .marks (surfaceInput y ω') d) : b = d :=
  rest_zero E.fit' E.unique' E.fine' (by rw [P2078.rest_zero E.fit', P2078.rest_zero E.fit']; exact h)

theorem pull {A B : Set ST1.Sphere} (h : A = affineSphere z a '' B) : affineSphere z a ⁻¹' A = B := by
  rw [h, ← P1991.move_coe E.ha]; exact preimage_image_eq _ (P1991.move z a E.ha).injective

/-- **The partner of b is b.** -/
theorem partner_id (hc : ∀ d, Encodable.encode d < m → core .marks (surfaceInput x ω) d = affineSphere z a '' core .marks (surfaceInput y ω') d) {b : S12.Address} (hb : Encodable.encode b < m) : φ b = b := by
  have h1 := E.left0 hb
  rw [P2078.rest_zero E.fit', P2078.rest_zero E.fit, pull E (hc b hb)] at h1
  exact core_one E h1

/-- **The clock of y is the scaled clock of x.** -/
theorem clock_scaled {r : ℝ} (hr : 0 < r) (S : Shrunk r m (surfaceInput x ω) (surfaceInput y ω'))
    (hc : ∀ d, Encodable.encode d < m → core .marks (surfaceInput x ω) d = affineSphere z a '' core .marks (surfaceInput y ω') d)
    (hk : ∀ d, Encodable.encode d < m → ∀ j, core .marks (surfaceInput x ω) (kid d j) = affineSphere z a '' core .marks (surfaceInput y ω') (kid d j)) : ClockScaled r m (surfaceInput x ω) θ := by
  intro b p τ hb hp hτ
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have hφ := partner_id E hc hb
  -- births
  have key : ∀ n k σ, BornAt (surfaceInput x ω) b n k σ → θ b σ = σ / Real.toNNReal r := fun n k σ h => by
    obtain ⟨i, h1, h2, -⟩ := (E.partners.route b hb).kids n k σ h
    rw [hφ] at h1 h2
    rw [P1991.core_reframe E.ha E.inj, pull E (hk b hb n)] at h2
    obtain rfl : i = n := P2067.kid_inj (core_one E h2)
    exact E.fine'.once _ _ _ _ _ _ h1 (born_scaled S E.fine' hr hb h)
  have dn := births_dense E.fit
  suffices H : θ b τ = τ / Real.toNNReal r by rw [H, NNReal.coe_div, Real.coe_toNNReal r hr.le]
  rcases lt_trichotomy (θ b τ) (τ / Real.toNNReal r) with h0 | h0 | h0
  · exfalso
    have h1 : θ b τ * Real.toNNReal r < τ := (lt_div_iff₀ hρ).1 h0
    obtain ⟨n, k, σ, h2, h3, h4⟩ := dn b p _ _ hp h1 hτ
    have h5 := (θ b).lt_iff_lt.2 h4
    rw [key _ _ _ h2, div_lt_iff₀ hρ] at h5
    exact absurd h3 (not_lt.2 h5.le)
  · exact h0
  · exfalso
    have h1 : τ < θ b τ * Real.toNNReal r := (div_lt_iff₀ hρ).1 h0
    obtain ⟨t, h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hτ (ENNReal.coe_lt_coe.2 h1))
    obtain ⟨n, k, σ, h4, h5, h6⟩ := dn b p _ _ hp (ENNReal.coe_lt_coe.1 h2) (h3.trans_le (min_le_left _ _))
    have h7 := (θ b).lt_iff_lt.2 h5
    rw [key _ _ _ h4, lt_div_iff₀ hρ] at h7
    exact absurd (h6.trans (ENNReal.coe_lt_coe.1 (h3.trans_le (min_le_right _ _)))) (not_lt.2 h7.le)

/-- **The cuts are the same.** -/
theorem cuts_same {ρ ρ' : S12.Address → ℝ → ST1.Sphere} (R : Rims x y z a h ω u ω' m φ ρ ρ' (fun _ => id))
    (hc : ∀ d, Encodable.encode d < m → core .marks (surfaceInput x ω) d = affineSphere z a '' core .marks (surfaceInput y ω') d) :
    CutPair (surfaceInput x ω) (surfaceInput y ω') (mosaicRequests h) u (cutsOf (mosaicRequests h) u) (mosaicRequests h') (w₀,l') (cutsOf (mosaicRequests h') (w₀,l')) m id θ (fun _ => id) := by
  refine pair_id (exact_pair fun δ hδ => ?_) fun b hb => partner_id E hc hb
  have inj : Inj m φ := fun b d hb hd e => by rwa [partner_id E hc hb, partner_id E hc hd] at e
  obtain ⟨X, h1, h2⟩ := (cuts_near E R (fun _ _ _ => continuousOn_id) inj ∅ hδ).self_of_nhds
  have e : mix (∅ : Set ℕ) w₀ w₀ = w₀ := by funext key; unfold mix; split_ifs <;> rfl
  rw [e] at h2
  exact ⟨X, h1, h2⟩
end Env

/-- **`EvenLimits2`.** -/
theorem EvenLimits2_of : EvenLimits2 := by
  intro Ω Ω' _ _ x y z a h ω u ω' h' l' w₀ m φ θ r D D' V V' hr E _ _ _ _ R S P
  exact ⟨clock_scaled E hr S P.cell P.kid, cuts_same E R P.cell⟩

end CriticalFK.P2286
#print axioms CriticalFK.P2286.EvenLimits2_of
#print axioms CriticalFK.P2286.exact_pair
#print axioms CriticalFK.P2286.births_dense
