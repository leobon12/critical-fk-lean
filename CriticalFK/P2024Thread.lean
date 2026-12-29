import CriticalFK.P1624Defs

/-! P2024, part 1 (deterministic, topology only). `Thread`: a simple curve c on [A,B] which cuts off the sets K k, k ∈ own, at the times τ k on the sides σ k. The curve is fixed as a set by the K k (`curve`);
a positive set is not met before its time, a negative one not after it; sets on different sides meet on the curve only, and a negative set has a positive neighbour on its side off the curve.
Two threads with the same sets (up to a homeomorphism), signs and directions have the same sides (`Thread.sides`); and the same order in time, if one pair of negative sets has it (`Thread.order`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Classical
namespace CriticalFK.P2024
open P1624

structure Thread {S : Type} [TopologicalSpace S] (c : ℝ≥0 → S) (A B : ℝ≥0) (own : Set ℕ) (K : ℕ → Set S) (pos up : ℕ → Prop) (τ : ℕ → ℝ≥0) (σ : ℕ → Fin 2) : Prop where
  lt : A < B
  cont : ContinuousOn c (Icc A B)
  inj : InjOn c (Icc A B)
  inside : ∀ k ∈ own, A < τ k ∧ τ k < B
  curve : c '' Icc A B = {z | ∀ F : Finset ℕ, z ∈ closure (⋃ k ∈ {k | k ∈ own ∧ k ∉ F}, K k)}
  touch : ∀ k ∈ own, c (τ k) ∈ K k
  before : ∀ k ∈ own, pos k → ∀ u ∈ Icc A B, c u ∈ K k → τ k ≤ u
  after : ∀ k ∈ own, ¬ pos k → ∀ u ∈ Icc A B, c u ∈ K k → u ≤ τ k
  turn : ∀ k ∈ own, pos k → (σ k = 1 ↔ up k)
  apart : ∀ k ∈ own, ∀ l ∈ own, σ k ≠ σ l → K k ∩ K l ⊆ c '' Icc A B
  near : ∀ k ∈ own, ¬ pos k → ∃ l ∈ own, pos l ∧ σ l = σ k ∧ ¬ (K k ∩ K l ⊆ c '' Icc A B)

variable {S : Type} [TopologicalSpace S] {c c' : ℝ≥0 → S} {A B A' B' : ℝ≥0} {own : Set ℕ} {K K' : ℕ → Set S} {pos pos' up up' : ℕ → Prop}
  {τ τ' : ℕ → ℝ≥0} {σ σ' : ℕ → Fin 2}

theorem fin_two {a b : Fin 2} (h : a = 1 ↔ b = 1) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- The curves correspond. -/
theorem Thread.curves (h : Thread c A B own K pos up τ σ) (h' : Thread c' A' B' own K' pos' up' τ' σ') (f : S ≃ₜ S) (hK : ∀ k ∈ own, K' k = f ⁻¹' K k) :
    c' '' Icc A' B' = f ⁻¹' (c '' Icc A B) := by
  rw [h.curve, h'.curve]
  ext z
  refine forall_congr' fun F => ?_
  have e : (⋃ k ∈ {k | k ∈ own ∧ k ∉ F}, K' k) = f ⁻¹' ⋃ k ∈ {k | k ∈ own ∧ k ∉ F}, K k := by
    rw [preimage_iUnion₂]
    exact iUnion₂_congr fun k hk => hK k hk.1
  rw [e, ← f.preimage_closure]; rfl

/-- **The same sides.** -/
theorem Thread.sides (h : Thread c A B own K pos up τ σ) (h' : Thread c' A' B' own K' pos' up' τ' σ') (f : S ≃ₜ S) (hK : ∀ k ∈ own, K' k = f ⁻¹' K k)
    (hp : ∀ k ∈ own, (pos' k ↔ pos k)) (hu : ∀ k ∈ own, (up' k ↔ up k)) : ∀ k ∈ own, σ' k = σ k := by
  have h0 : ∀ k ∈ own, pos k → σ' k = σ k := fun k hk hk' =>
    fin_two ((h'.turn k hk ((hp k hk).2 hk')).trans ((hu k hk).trans (h.turn k hk hk').symm))
  intro k hk
  by_cases h1 : pos k
  · exact h0 k hk h1
  obtain ⟨l, hl, h2, h3, h4⟩ := h'.near k hk fun h => h1 ((hp k hk).1 h)
  have h5 := h0 l hl ((hp l hl).1 h2)
  by_contra hn
  refine h4 ?_
  rw [h.curves h' f hK, hK k hk, hK l hl, ← preimage_inter]
  exact preimage_mono (h.apart k hk l hl fun e => hn (h3.symm.trans (h5.trans e.symm)))

/-- The change of time. -/
theorem Thread.clock [T2Space S] (h : Thread c A B own K pos up τ σ) (h' : Thread c' A' B' own K' pos' up' τ' σ') (f : S ≃ₜ S) (hK : ∀ k ∈ own, K' k = f ⁻¹' K k) :
    ∃ φ : ℝ≥0 → ℝ≥0, (∀ u ∈ Icc A B, φ u ∈ Icc A' B' ∧ c' (φ u) = f.symm (c u)) ∧ (∀ u' ∈ Icc A' B', ∃ u ∈ Icc A B, φ u = u') ∧ (StrictMonoOn φ (Icc A B) ∨ StrictAntiOn φ (Icc A B)) := by
  have e := h.curves h' f hK
  have h1 : ∀ u ∈ Icc A B, ∃ u' ∈ Icc A' B', c' u' = f.symm (c u) := fun u hu => by
    have : f.symm (c u) ∈ c' '' Icc A' B' := by rw [e, mem_preimage, f.apply_symm_apply]; exact mem_image_of_mem _ hu
    exact this
  choose! φ h2 h3 using h1
  have hinj : InjOn φ (Icc A B) := fun u hu w hw he => h.inj hu hw (f.symm.injective ((h3 u hu).symm.trans ((congrArg c' he).trans (h3 w hw))))
  have hcont : ContinuousOn φ (Icc A B) := by
    have : CompactSpace (Icc A' B') := isCompact_iff_compactSpace.1 isCompact_Icc
    have he : IsClosedEmbedding ((Icc A' B').domRestrict c') := (continuousOn_iff_continuous_domRestrict.1 h'.cont).isClosedEmbedding (injOn_iff_injective.1 h'.inj)
    rw [continuousOn_iff_continuous_domRestrict]
    have h4 : Continuous fun u : Icc A B => (⟨φ u, h2 u u.2⟩ : Icc A' B') := by
      rw [he.isInducing.continuous_iff]
      refine (f.symm.continuous.comp (continuousOn_iff_continuous_domRestrict.1 h.cont)).congr fun u => ?_
      exact (h3 u u.2).symm
    exact continuous_subtype_val.comp h4
  refine ⟨φ, fun u hu => ⟨h2 u hu, h3 u hu⟩, fun u' hu' => ?_, hcont.strictMonoOn_of_injOn_Icc' h.lt.le hinj⟩
  have : f (c' u') ∈ c '' Icc A B := by have := e ▸ mem_image_of_mem c' hu'; exact this
  obtain ⟨u, hu, he⟩ := this
  exact ⟨u, hu, h'.inj (h2 u hu) hu' (by rw [h3 u hu, he, f.symm_apply_apply])⟩

/-- **The same order in time**, if there are two negative sets with the same order such that the later one is not met before the time of the earlier one. -/
theorem Thread.order [T2Space S] (h : Thread c A B own K pos up τ σ) (h' : Thread c' A' B' own K' pos' up' τ' σ') (f : S ≃ₜ S) (hK : ∀ k ∈ own, K' k = f ⁻¹' K k)
    (hp : ∀ k ∈ own, (pos' k ↔ pos k))
    (hx : ∃ k ∈ own, ∃ l ∈ own, ¬ pos k ∧ τ k < τ l ∧ τ' k < τ' l ∧ ∀ u ∈ Ioc A B, c u ∈ K l → τ k ≤ u) :
    ∀ k ∈ own, ∀ l ∈ own, (τ' l ≤ τ' k ↔ τ l ≤ τ k) := by
  obtain ⟨φ, h1, h2, h3⟩ := h.clock h' f hK
  have hin : ∀ k ∈ own, τ k ∈ Icc A B := fun k hk => ⟨(h.inside k hk).1.le, (h.inside k hk).2.le⟩
  have hin' : ∀ k ∈ own, τ' k ∈ Icc A' B' := fun k hk => ⟨(h'.inside k hk).1.le, (h'.inside k hk).2.le⟩
  -- the point of y at the time of k lies in the set k of x
  have key : ∀ k ∈ own, ∀ u ∈ Icc A B, φ u = τ' k → c u ∈ K k := fun k hk u hu e => by
    have h4 := h'.touch k hk
    rw [← e, (h1 u hu).2, hK k hk, mem_preimage, f.apply_symm_apply] at h4
    exact h4
  have key' : ∀ k ∈ own, c' (φ (τ k)) ∈ K' k := fun k hk => by
    rw [(h1 _ (hin k hk)).2, hK k hk, mem_preimage, f.apply_symm_apply]; exact h.touch k hk
  have hmono : StrictMonoOn φ (Icc A B) := by
    refine h3.resolve_right fun ha => ?_
    obtain ⟨k, hk, l, hl, p1, p2, p3, p4⟩ := hx
    obtain ⟨u, hu, e⟩ := h2 _ (hin' k hk)
    obtain ⟨w, hw, e'⟩ := h2 _ (hin' l hl)
    have q1 := h.after k hk p1 u hu (key k hk u hu e)
    have hA : A < w := by
      refine lt_of_le_of_ne hw.1 fun h0 => ?_
      -- the start goes to the end
      have h5 : B' ≤ φ A := by
        obtain ⟨v, hv, e2⟩ := h2 B' ⟨h'.lt.le, le_rfl⟩
        rw [← e2]; exact ha.antitoneOn ⟨le_rfl, h.lt.le⟩ hv hv.1
      rw [h0, e'] at h5
      exact (h'.inside l hl).2.not_ge h5
    have q2 := p4 w ⟨hA, hw.2⟩ (key l hl w hw e')
    have := ha.antitoneOn hu hw (q1.trans q2)
    rw [e, e'] at this
    exact p3.not_ge this
  have hφ : ∀ k ∈ own, φ (τ k) = τ' k := fun k hk => by
    obtain ⟨u, hu, e⟩ := h2 _ (hin' k hk)
    by_cases hc : pos k
    · refine le_antisymm ?_ (h'.before k hk ((hp k hk).2 hc) _ (h1 _ (hin k hk)).1 (key' k hk))
      rw [← e]; exact hmono.monotoneOn (hin k hk) hu (h.before k hk hc u hu (key k hk u hu e))
    · refine le_antisymm (h'.after k hk (fun h => hc ((hp k hk).1 h)) _ (h1 _ (hin k hk)).1 (key' k hk)) ?_
      rw [← e]; exact hmono.monotoneOn hu (hin k hk) (h.after k hk hc u hu (key k hk u hu e))
  intro k hk l hl
  rw [← hφ k hk, ← hφ l hl]
  exact hmono.le_iff_le (hin l hl) (hin k hk)

end CriticalFK.P2024
