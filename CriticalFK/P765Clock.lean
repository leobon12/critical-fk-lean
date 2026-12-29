import CriticalFK.P469Plan

/-! P765: the recovered clock of raw births which are matched with the jumps of a corner path up to
ties at the current time. In every window the raw count is at most the path count and at least the
path count minus two, one possible tie for each side. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P765
open S07 P469

/-- Jumps of the path up to time `t` with size in `(ε, 2ε]`. -/
def pathWindow (v : CornerPath) (t : ℝ≥0) (ε : ℝ) : Set (ℝ≥0 × Side) :=
  {j | IsJump v j ∧ j.1 ≤ t ∧ sideJump v j.2 j.1 ∈ Ioc ε (2 * ε)}

lemma window_bij (v : CornerPath) (t : ℝ≥0) (ε : ℝ) :
    BijOn (fun n => (jumpEnumeration v n).getD (0, .left))
      {n | n ∈ enumBefore v t ∧ enumJump v n ∈ Ioc ε (2 * ε)} (pathWindow v t ε) := by
  simpa only [one_mul, pathWindow] using enum_window_bij v t 1 ε

lemma cnt_eq (v : CornerPath) (t : ℝ≥0) (ε : ℝ) :
    P230.cnt (enumJump v) (enumBefore v t) ε = ((pathWindow v t ε).ncard : ℝ) :=
  congrArg Nat.cast (window_bij v t ε).ncard_eq

lemma pathWindow_finite {v : CornerPath} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {ε : ℝ}
    (hε : 0 < ε) : (pathWindow v t ε).Finite :=
  (window_bij v t ε).finite_iff_finite.1
    ((enumLarge_count ht hε).1.subset fun _ hn => ⟨hn.1, hn.2.1⟩)

/-- The two counts differ by at most two. -/
theorem count_bounds {D : Type} {raw : S05.Offspring D} {v : CornerPath} {a : ℝ≥0 → ℝ≥0}
    (h : RawClockCoupling raw v a) (r : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    S05.positiveCount raw 0 r ε ≤ ((pathWindow v (a r) ε).ncard : ℝ) ∧
      ((pathWindow v (a r) ε).ncard : ℝ) ≤ S05.positiveCount raw 0 r ε + 2 := by
  obtain ⟨hlt, q, hf, hu, hc, ho⟩ := h
  let A : Set ℕ := {n | ∃ ch, raw n = some ch ∧ ch.positive = true ∧
    S05.InWindow 0 r ε (2 * ε) ch}
  have hfin := pathWindow_finite (hlt r) hε
  have hinj : InjOn q A := by
    rintro n ⟨ch, hn, -⟩ m ⟨ch', hm, -⟩ he
    exact hu n m ch ch' hn hm he
  have hsub : q '' A ⊆ pathWindow v (a r) ε := by
    rintro _ ⟨n, ⟨ch, hn, hp, ht, hs⟩, rfl⟩
    obtain ⟨-, hj, hl, hsign⟩ := hf n ch hn
    rw [hl, abs_of_pos (hsign.1 hp)] at hs
    exact ⟨hj, (ho r n ch hn).2 ht.2, hs⟩
  have hsup : pathWindow v (a r) ε ⊆ q '' A ∪ {(a r, Side.left), (a r, Side.right)} := by
    rintro j ⟨hj, ht, hs⟩
    rcases ht.lt_or_eq with ht | ht
    · obtain ⟨n, ch, hn, rfl⟩ := hc j hj
      obtain ⟨h0, -, hl, hsign⟩ := hf n ch hn
      have hp : 0 < sideJump v (q n).2 (q n).1 := hε.trans hs.1
      refine .inl ⟨n, ⟨ch, hn, hsign.2 hp, ⟨h0, (ho r n ch hn).1 ht⟩, ?_⟩, rfl⟩
      rwa [hl, abs_of_pos hp]
    · obtain ⟨t, s⟩ := j
      obtain rfl : t = a r := ht
      cases s <;> simp
  have hA : (q '' A).ncard = A.ncard := hinj.ncard_image
  have h1 : A.ncard ≤ (pathWindow v (a r) ε).ncard := hA ▸ ncard_le_ncard hsub hfin
  have h2 : (pathWindow v (a r) ε).ncard ≤ A.ncard + 2 := by
    refine (ncard_le_ncard hsup ((hfin.subset hsub).union (toFinite _))).trans ?_
    refine (ncard_union_le _ _).trans ?_
    rw [hA]
    exact Nat.add_le_add_left ((ncard_insert_le _ _).trans (by rw [ncard_singleton])) _
  have h3 : S05.positiveCount raw 0 r ε = (A.ncard : ℝ) := rfl
  rw [h3]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The raw births obey the law of all small sizes, with the clock `a`. -/
theorem raw_window_limit {D : Type} {raw : S05.Offspring D} {v : CornerPath} {a : ℝ≥0 → ℝ≥0}
    (h : RawClockCoupling raw v a) (r : ℝ≥0)
    (hC : ∀ s, P229.SideClock (sidePath v s) (a r)) :
    Tendsto (fun ε => 2 * ε * S05.positiveCount raw 0 r ε) (𝓝[>] 0) (𝓝 (a r : ℝ)) := by
  have h1 := enum_window_limit (h.1 r) hC
  have h2 : Tendsto (fun ε : ℝ => 4 * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 4 * ε) (𝓝 0) (𝓝 (4 * 0)) := tendsto_id.const_mul 4
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h1 ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with ε hε
  · have hε : (0 : ℝ) < ε := hε
    have := mul_le_mul_of_nonneg_left (count_bounds h r hε).2 (by positivity : 0 ≤ 2 * ε)
    rw [cnt_eq]
    linarith
  · have hε : (0 : ℝ) < ε := hε
    rw [cnt_eq]
    exact mul_le_mul_of_nonneg_left (count_bounds h r hε).1 (by positivity)

theorem Gap2_of : P469.Gap2 := by
  intro D raw v a h hC r
  refine Tendsto.limUnder_eq
    (((raw_window_limit h r (hC _ (h.1 r))).comp (P230.dyad_tendsto one_pos)).congr fun m => ?_)
  rw [P230.rate_two, div_inv_eq_mul, Function.comp, one_mul, mul_comm]

end CriticalFK.P765

#check (CriticalFK.P765.Gap2_of : CriticalFK.P469.Gap2)
#print axioms CriticalFK.P765.Gap2_of
