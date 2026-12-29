import CriticalFK.P2179Rim
import CriticalFK.P2221
import CriticalFK.P2222

/-! P2179, the interfaces of a block: what a passage or a terminal consumes is numbered without gaps (`full_of`), every consumed interface has a length (`reach_ex`), an interface with many common labels belongs to a passage or a terminal (`many`),
and close consumed slots have close edges, by `P2178.Gap2` (`close_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2179
open I01 P1548 P2153
open P598 (nodeAt sideOf perimOf lifeOf sourceOf)
open P2178 (trace SlotAt RimAt Smooth Sweeps Lasts Quiet Shown Even)
open P2176 (Gapless Moves Admitted piece_valid)

/-- In a list numbered without gaps every number is below the length. -/
theorem gapless_all {x : PalmSample} {L : List (ℕ × ℕ)} (h : Gapless x L) {c : ℕ × ℕ} (hc : c ∈ L) : c.2 < L.length ∧ ∃ s : S03.TutteSide (ST1.representative x.2.1.1.1), sideNumber s = c.1 := by
  choose! g g1 g2 using h
  have hI : (Finset.range L.length).image (fun k => (g k, k)) ⊆ L.toFinset := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact List.mem_toFinset.2 (g1 k (Finset.mem_range.1 hk))
  have hcard : L.toFinset.card ≤ ((Finset.range L.length).image (fun k => (g k, k))).card := by
    rw [Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, Finset.card_range]
    exact List.toFinset_card_le L
  have := Finset.eq_of_subset_of_card_le hI hcard
  rw [← List.mem_toFinset, ← this] at hc
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨Finset.mem_range.1 hk, g2 k (Finset.mem_range.1 hk)⟩

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {p i l : ℕ} {Q : P1548.Part} {M : ℝ}

theorem trace_some {j ℓ : ℕ} (h : ∃ s : S03.TutteSide (ST1.representative (y.primary.finite j b.ω).2.1.1.1), sideNumber s = ℓ) : (trace y b.ω j ℓ).Nonempty := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨z, hz⟩ := P2064.trace_nonempty s
  exact ⟨_, mem_image_of_mem _ (mem_iUnion₂.2 ⟨s, hs, hz⟩)⟩

/-- **An interface with more than three slots is consumed by a passage or a terminal**, and it has no gaps. -/
theorem full_of (hA : Admitted y b) (hQ : Reads b.r.1.1 (mosaicRequests b.h) b.u i Q) (big : ¬ ∀ᶠ j in atTop, (b.face y (i,false,l) j).length ≤ 3) : Moves Q ∧ Full y b (i,false,l) := by
  suffices h : Moves Q ∧ ∀ᶠ j in atTop, Gapless (y.primary.finite j b.ω) (b.face y (i,false,l) j) by
    refine ⟨h.1, h.2.mono fun j hj => ⟨fun n hn => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨v, v1, -⟩ := hj n hn
      exact ⟨_, v1, rfl⟩
    · obtain ⟨c1, c2⟩ := gapless_all hj hc
      exact ⟨c1, trace_some c2⟩
  cases Q with
  | sweep a e f =>
    obtain ⟨A, t, t', hi, -⟩ := hQ
    exact ⟨trivial, hA.mono fun n ha => P2176.sweep_full hi (piece_valid ha hi) l⟩
  | rest a e =>
    obtain ⟨A, t, hi, -⟩ := hQ
    refine ⟨trivial, hA.mono fun n ha => P2176.stop_full hi ?_ l⟩
    refine ha.2.2.2.2.2.2.2.2.1.2.1 _ (List.mem_of_getElem? (i := i) (by rw [P874.pieces_get, hi]; rfl)) A t rfl
  | bridge a n =>
    obtain ⟨A, ε, hi, -⟩ := hQ
    exact (big (hA.mono fun n ha => P2176.jump_few hi rfl (piece_valid ha hi) l)).elim
  | slice a n e f =>
    obtain ⟨A, ε, t, t', hi, -⟩ := hQ
    exact (big (hA.mono fun n ha => P2176.jump_few hi rfl (piece_valid ha hi) l)).elim
  | central e f =>
    obtain ⟨t, t', hi, -⟩ := hQ
    refine (big (.of_forall fun n => ?_)).elim
    rw [Block.face, P2176.central_none hi]; exact Nat.zero_le _

theorem home_of (h : Moves Q) : ∃ c, Q.home = some c := by
  cases Q <;> first | exact ⟨_, rfl⟩ | exact h.elim

/-- **Many common labels need many slots.** -/
theorem many {s t : BoundaryPort} {d : S12.Address} {σ : Bool} {v : ℕ → ℤ} {L α β : ℝ} (hs : Tendsto y.primary.scale atTop atTop) (R : Runs y b s d) (r1 : b.Reach y s L) (h0 : 0 ≤ α) (h : α < β) (h1 : β < L) (C : Shared y b s t σ v α β) :
    ¬ ∀ᶠ j in atTop, (b.face y t j).length ≤ 3 := fun hn => by
  set ρ := (β - α) / 8 with hρ
  have ρ0 : 0 < ρ := by linarith
  have hw : ∀ᶠ j in atTop, ∀ n ∈ Finset.range 4, ∃ a ∈ b.face y s j, (α + 2 * n * ρ) * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ (α + (2 * n + 1) * ρ) * y.primary.scale j := by
    refine (Filter.eventually_all_finset _).2 fun n hn => ?_
    have hn : (n : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ρ0.le
    have := mul_le_mul_of_nonneg_right hn ρ0.le
    exact runs_some hs R r1 (by linarith) (by linarith) (by linarith)
  obtain ⟨j, k1, k2, k3, k4⟩ := (hn.and (hw.and (C.and (hs.eventually_gt_atTop 0)))).exists
  have k5 : 0 < ρ * y.primary.scale j := mul_pos ρ0 k4
  have key : ∀ n ∈ Finset.range 4, ∃ a c : ℕ × ℕ, c ∈ b.face y t j ∧ (c.2 : ℝ) = spot σ (v j) a.2 ∧ (α + 2 * n * ρ) * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ (α + (2 * n + 1) * ρ) * y.primary.scale j := by
    intro n hn
    obtain ⟨a, a1, a2, a3⟩ := k2 n hn
    have hn : (n : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have q1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) k5.le
    have q2 := mul_le_mul_of_nonneg_right hn k5.le
    have q3 : β * y.primary.scale j = α * y.primary.scale j + 8 * (ρ * y.primary.scale j) := by rw [hρ]; ring
    obtain ⟨c, c1, -, c3⟩ := k3 a a1 (by linarith) (by linarith)
    exact ⟨a, c, c1, c3, a2, a3⟩
  choose! a c c1 c3 a2 a3 using key
  have inj : Set.InjOn c (Finset.range 4 : Set ℕ) := by
    have lt : ∀ m ∈ Finset.range 4, ∀ n ∈ Finset.range 4, m < n → c m ≠ c n := fun m hm n hn hmn e => by
      have e1 := c3 m hm
      have e2 := c3 n hn
      rw [e, e2] at e1
      have e3 : ((a n).2 : ℝ) = (a m).2 := by cases σ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] at e1 <;> linarith
      have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      have := mul_le_mul_of_nonneg_right hmn k5.le
      linarith [a2 n hn, a3 m hm]
    intro m hm n hn e
    rcases lt_trichotomy m n with h | h | h
    · exact (lt m hm n hn h e).elim
    · exact h
    · exact (lt n hn m hm h e.symm).elim
  have := Finset.card_le_card_of_injOn (s := Finset.range 4) (t := (b.face y t j).toFinset) c (fun n hn => List.mem_toFinset.2 (c1 n hn)) inj
  rw [Finset.card_range] at this
  have := List.toFinset_card_le (b.face y t j)
  omega

/-- What the interface l of a piece which consumes is. -/
theorem consumed (S : Sweeps y b) (T : Lasts y b) (hp : b.Spot p i Q) (hP : Proper b.r.1.1 Q) (hl : l < 2) :
    b.Reach y (i,false,l) 0 ∨ ∃ a nd, nodeAt b.r.1.1 a = some nd ∧ ((∃ N, Shown y (b.face y (i,false,l)) (fun j => RimAt y b.ω j a) N) ∨
      ∃ (s : ℝ≥0) (F : ℕ → ℕ) (k : Fin 2) (N : ℝ), (s : ℝ≥0∞) < lifeOf nd ∧ P1823.Stop y.primary b.ω a nd 1 F s ∧ Shown y (b.face y (i,false,l)) (fun j => SlotAt y b.ω j a (F j) k) N) := by
  cases Q with
  | sweep a e f =>
    obtain ⟨s, t, nd, h1, h2, h3, h4, h5⟩ := hP
    obtain ⟨F, H, f1, -, f3⟩ := S p i a e f hp s t nd h2 h3 h1 h4 h5
    obtain ⟨E, L, L', -, -, g, -⟩ := f3 ⟨l, hl⟩
    exact .inr ⟨a, nd, h1, .inr ⟨s, F, ⟨l, hl⟩, L, (ENNReal.coe_lt_coe.2 h4).trans h5, f1, g⟩⟩
  | rest a e =>
    obtain ⟨s, nd, h1, h2, h3, h4⟩ := hP
    obtain ⟨g1, g2⟩ := (T p i _ hp).2 s nd h2 h1 h3 h4
    by_cases h : s = 0 ∧ sourceOf nd ≠ 0
    · obtain ⟨g3, g4⟩ := g1 h.1 h.2
      interval_cases l
      · exact .inr ⟨a, nd, h1, .inl ⟨_, g3⟩⟩
      · exact .inl g4
    · obtain ⟨F, f1, f2⟩ := g2 h
      exact .inr ⟨a, nd, h1, .inr ⟨s, F, ⟨l, hl⟩, _, h3, f1, f2 ⟨l, hl⟩⟩⟩
  | bridge a n => exact .inl ((T p i _ hp).1 l hl)
  | slice a n e f => exact .inl (T p i _ hp l hl)
  | central e f => exact .inl (T p i _ hp l hl)

theorem reach_ex (S : Sweeps y b) (T : Lasts y b) (hp : b.Spot p i Q) (hP : Proper b.r.1.1 Q) (hl : l < 2) : ∃ M, b.Reach y (i,false,l) M := by
  rcases consumed S T hp hP hl with h | ⟨a, nd, -, ⟨N, h⟩ | ⟨s, F, k, N, -, -, h⟩⟩
  exacts [⟨_, h⟩, ⟨N, h.1⟩, ⟨N, h.1⟩]

theorem close_even {q : BoundaryPort} {G : ℕ → ℕ → ℕ → Prop} {N : ℝ} (hF : Shown y (b.face y q) G N) (hE : Even y b.ω G) : Close y b q := by
  intro M hM ψ hψ ε hε
  obtain rfl := tendsto_nhds_unique hM hF.1
  obtain ⟨δ, δ0, h⟩ := hE ε hε
  refine ⟨δ, δ0, ?_⟩
  filter_upwards [h, hF.2 ψ hψ] with j k1 k2 a ha a' ha' h1 h2 h3
  exact k1 _ _ _ _ ((k2 _ _ h1).1 ha) ((k2 _ _ h2).1 ha') h3

/-- **Close consumed slots have close edges**, if this holds for the sides and rims of callers. -/
theorem close_of (hs : Tendsto y.primary.scale atTop atTop) (e : surfaceInput y b.ω = b.r.1.1) (H : Smooth y b.ω) (S : Sweeps y b) (T : Lasts y b) (hp : b.Spot p i Q) (hP : Proper b.r.1.1 Q) (hl : l < 2) : Close y b (i,false,l) := by
  rcases consumed S T hp hP hl with h | ⟨a, nd, h1, ⟨N, h⟩ | ⟨s, F, k, N, h2, h3, h⟩⟩
  · intro M hM ψ hψ ε hε
    obtain rfl := tendsto_nhds_unique hM h
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hs.eventually_gt_atTop 0] with j k a _ a' _ h1
    exact absurd ((Nat.cast_nonneg a.2).trans h1) (not_le.2 (mul_neg_of_neg_of_pos hψ k))
  · exact close_even h (H.round a)
  · exact close_even h (H.side a nd s F (e ▸ h1) h2 h3.1 k)

end CriticalFK.P2179
