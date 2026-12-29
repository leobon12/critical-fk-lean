import CriticalFK.P1456Law
import CriticalFK.P1311Marks

/-! P1456: the order of designated steps and marked times of one caller is fixed from some size on. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1456
open S08 I01 P1153 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- Upper end of the times of a node. -/
abbrev top (v : S12.PrimaryNode) : ℝ≥0 := ((life v).toReal + 2).toNNReal

/-- The jump times of a node. -/
def jumpTimes (v : S12.PrimaryNode) : Set ℝ≥0 := {τ | τ ≤ top v ∧ 0 < |G (path v) τ|}

theorem jumpTimes_countable (v : S12.PrimaryNode) : (jumpTimes v).Countable := by
  refine (countable_iUnion fun n : ℕ => (finite_big (path v) (top v) (η := 1 / ((n : ℝ) + 1)) (by positivity)).countable).mono ?_
  rintro τ ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h2
  exact mem_iUnion.2 ⟨n, h1, hn.le⟩

/-- The step number `s j` is the image of the jump time `τ`, for all fine matchings. -/
def Track (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (τ : ℝ≥0) (s : ℕ → ℕ) : Prop :=
  τ ∈ jumpTimes v ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ j in atTop, ∀ R,
    Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε R → R (s j) τ

/-- A designated step follows one jump time. -/
theorem track_of (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    {f : Bool} {r : ℕ} {s : ℕ → ℕ} (h : ∀ᶠ j in atTop, (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some (s j)) :
    ∃ τ, Track p ω a v τ s := by
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := top v) (fun η hη => finite_big _ _ hη) hκ'
    fun τ _ => (g.free a v hv κ hκ τ).1
  have ev := fun ε hε => matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring (ε := ε) hε
  obtain ⟨τ, hτ, hd, hr⟩ : ∃ τ ∈ J, decide (0 < G (path v) τ) = f ∧ rk (G (path v)) J τ = r := by
    obtain ⟨j, hj, ⟨R, M⟩, hP⟩ := (h.and ((ev ε₀ hε₀).and (g.scale.eventually_gt_atTop 0))).exists
    obtain ⟨τ, h1, -, h2, h3⟩ := of_rank M (hS _ le_rfl) hP hj
    exact ⟨τ, h1, h2, h3⟩
  have h0 := ((hS _ le_rfl).mem τ).mp hτ
  refine ⟨τ, ⟨h0.1, hκ'.trans h0.2⟩, ε₀, hε₀, fun ε hε hle => ?_⟩
  filter_upwards [h, g.scale.eventually_gt_atTop 0] with j hj hP R M
  obtain ⟨τ', h1, h2, h3, h4⟩ := of_rank M (hS _ hle) hP hj
  obtain rfl := rk_inj h1 hτ (h3.trans hd.symm) (h4.trans hr.symm)
  exact h2

theorem Track.pair (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {τ τ' : ℝ≥0} {s s' : ℕ → ℕ}
    (h : Track p ω a v τ s) (h' : Track p ω a v τ' s') :
    (∀ᶠ j in atTop, s j < s' j) ∨ (∀ᶠ j in atTop, s' j = s j) ∨ (∀ᶠ j in atTop, s' j < s j) := by
  obtain ⟨-, ε, h1, h2⟩ := h
  obtain ⟨-, ε', h1', h2'⟩ := h'
  have h3 : ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) (min ε ε') R ∧
      R (s j) τ ∧ R (s' j) τ' := by
    filter_upwards [matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring (lt_min h1 h1'),
      h2 _ (lt_min h1 h1') (min_le_left _ _), h2' _ (lt_min h1 h1') (min_le_right _ _)] with j ⟨R, M⟩ q1 q2
    exact ⟨R, M, q1 R M, q2 R M⟩
  rcases lt_trichotomy τ τ' with h | rfl | h
  · exact .inl (h3.mono fun j ⟨R, M, q1, q2⟩ => (M.mono q1 q2).2 h)
  · exact .inr (.inl (h3.mono fun j ⟨R, M, q1, q2⟩ => M.right q2 q1))
  · exact .inr (.inr (h3.mono fun j ⟨R, M, q1, q2⟩ => (M.mono q2 q1).2 h))

/-- The place of a cut among the designated steps is decided. -/
def Decided (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (l : ℕ → ℕ) : Prop :=
  ∀ τ s, Track p ω a v τ s → (∀ᶠ j in atTop, s j < l j) ∨ (∀ᶠ j in atTop, l j ≤ s j)

theorem Decided.congr {a : S12.Address} {v} {l l' : ℕ → ℕ} (h : Decided p ω a v l) (e : ∀ᶠ j in atTop, l' j = l j) :
    Decided p ω a v l' := fun τ s hs => (h τ s hs).imp
  (fun q => (q.and e).mono fun _ ⟨h1, h2⟩ => h2 ▸ h1) (fun q => (q.and e).mono fun _ ⟨h1, h2⟩ => h2 ▸ h1)

theorem decided_zero {a : S12.Address} {v} : Decided p ω a v fun _ => 0 :=
  fun _ _ _ => .inr (.of_forall fun _ => Nat.zero_le _)

theorem decided_before (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {τ : ℝ≥0} {l : ℕ → ℕ}
    (h : Track p ω a v τ l) : Decided p ω a v l := fun τ' s hs => by
  rcases hs.pair g hv h with q | q | q
  · exact .inl q
  · exact .inr (q.mono fun _ h => h.le)
  · exact .inr (q.mono fun _ h => h.le)

theorem decided_after (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {τ : ℝ≥0} {l : ℕ → ℕ}
    (h : Track p ω a v τ l) : Decided p ω a v fun j => l j + 1 := fun τ' s hs => by
  rcases hs.pair g hv h with q | q | q
  · exact .inl (q.mono fun _ h => Nat.lt_succ_of_lt h)
  · exact .inl (q.mono fun _ h => Nat.lt_succ_of_le h.ge)
  · exact .inr q

theorem decided_mark (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {t : ℝ} (ht : 0 ≤ t)
    (hn : t ∉ (fun τ : ℝ≥0 => (τ : ℝ)) '' jumpTimes v) :
    Decided p ω a v fun j => ⌊F05.peelingTime (p.scale j) * t⌋₊ := fun τ s hs => by
  obtain ⟨h0, ε₀, h1, h2⟩ := hs
  have hne : (τ : ℝ) ≠ t := fun h => hn ⟨τ, h0, h⟩
  have hd : 0 < |(τ : ℝ) - t| := abs_pos.2 (sub_ne_zero.2 hne)
  set ε := min ε₀ (|(τ : ℝ) - t| / 2) with hε
  have hε0 : 0 < ε := lt_min h1 (by positivity)
  have hε2 : ε ≤ |(τ : ℝ) - t| / 2 := min_le_right _ _
  have hT : Tendsto (fun j => F05.peelingTime (p.scale j)) atTop atTop := T_atTop g.scale
  have h3 : ∀ᶠ j in atTop, |(s j : ℝ) / F05.peelingTime (p.scale j) - τ| ≤ ε := by
    filter_upwards [matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring hε0, h2 _ hε0 (min_le_left _ _)]
      with j ⟨R, M⟩ q using M.near (q R M)
  rcases lt_or_gt_of_ne hne with h | h
  · left
    rw [abs_of_neg (sub_neg.2 h)] at hε2
    have hg : 0 < t - τ := sub_pos.2 h
    filter_upwards [h3, hT.eventually_gt_atTop 0, hT.eventually_ge_atTop (2 / (t - τ))] with j q1 q2 q3
    have q4 := (abs_le.1 q1).2
    have q5 : (s j : ℝ) / F05.peelingTime (p.scale j) ≤ τ + (t - τ) / 2 := by linarith
    rw [div_le_iff₀ q2] at q5
    rw [div_le_iff₀ hg] at q3
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity)]
    push_cast
    nlinarith
  · right
    rw [abs_of_pos (sub_pos.2 h)] at hε2
    filter_upwards [h3, hT.eventually_gt_atTop 0] with j q1 q2
    have q4 := (abs_le.1 q1).1
    have q5 : t ≤ (s j : ℝ) / F05.peelingTime (p.scale j) := by linarith
    rw [le_div_iff₀ q2] at q5
    refine Nat.floor_le_of_le ?_
    linarith

/-- The marks avoid the jump times of all nodes. -/
def Avoids (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → ∀ lo hi k, lo < hi →
    mosaicTime m (.mark lo hi k) ∉ (fun τ : ℝ≥0 => (τ : ℝ)) '' jumpTimes v

theorem avoids_ae (p : PrimaryData Ω) (ω : Ω) : ∀ᵐ m ∂mosaicMarkLaw, Avoids p ω m := by
  have := P657.seeds_probability
  refine ae_all_iff.2 fun a => ?_
  cases ht : (p.limit ω).tree a with
  | inl u => exact .of_forall fun m v hv => by cases hv
  | inr w =>
    suffices H : ∀ᵐ m ∂mosaicMarkLaw, ∀ lo hi k, lo < hi →
        mosaicTime m (.mark lo hi k) ∉ (fun τ : ℝ≥0 => (τ : ℝ)) '' jumpTimes w from
      H.mono fun m hm v hv => by cases hv; exact hm
    refine ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ae_all_iff.2 fun hlt => ?_
    have h2' : (lo:ℝ) < hi := by exact_mod_cast hlt
    have hS := (jumpTimes_countable w).image fun τ : ℝ≥0 => (τ : ℝ)
    have e1 : ∀ᵐ u ∂seedLaw, lo + ((hi:ℝ) - lo) * u ∉ (fun τ : ℝ≥0 => (τ : ℝ)) '' jumpTimes w := by
      refine ae_restrict_of_ae ?_
      have : ((fun u : ℝ => lo + ((hi:ℝ) - lo) * u) ⁻¹' ((fun τ : ℝ≥0 => (τ : ℝ)) '' jumpTimes w)).Countable :=
        hS.preimage fun x y h => by
          have h3 : (hi:ℝ) - lo ≠ 0 := by linarith
          simpa [h3] using h
      exact this.ae_notMem volume
    have e2 : ∀ᵐ u ∂seedsLaw, lo + ((hi:ℝ) - lo) * u (4, [], k) ∉ (fun τ : ℝ≥0 => (τ : ℝ)) '' jumpTimes w := by
      have : IsProbabilityMeasure seedLaw := P657.seed_probability
      exact (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) (4, [], k)).quasiMeasurePreserving.ae e1
    exact Measure.quasiMeasurePreserving_fst.ae e2

/-- **The cuts of a request are decided.** -/
theorem time_decided (g : Good p ω) {m : MosaicMarks} (hm : Avoids p ω m) {n a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q)
    {t : MosaicTime} (ht : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) :
    Decided p ω a v fun j => requestStep (p.finite j ω) (p.scale j) q m n t := by
  have key : ∀ i, (∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome) →
      ∃ τ, Track p ω a v τ fun j => (designatedStep (p.finite j ω) (p.scale j) q m n i).getD 0 := fun i h => by
    obtain ⟨j₀, h0⟩ := h.exists
    obtain ⟨r, hr, κ, f, ha, hD⟩ := designated_asks h0
    refine track_of g hv (hq.asks hr ha) (f := f) (r := m.2[i]?.getD 0) ?_
    filter_upwards [h, hf] with j h1 h2
    rw [← jumps_same h2, ← hD]
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h1
    rw [hs]; rfl
  cases t with
  | mark lo hi k =>
    obtain ⟨j, h1, -⟩ := ht.exists
    have h0 : (0 : ℝ) ≤ mosaicTime m (.mark lo hi k) := h1.1.trans h1.2.2.1.le
    exact decided_mark g hv h0 (hm a v hv lo hi k h1.2.1)
  | start => exact decided_zero
  | stop => exact absurd rfl (ht.exists.choose_spec.2.1)
  | beforeJump i =>
    obtain ⟨τ, hτ⟩ := key i (ht.mono fun j h => h.2.2 i (.inl rfl))
    exact decided_before g hv hτ
  | afterJump i =>
    have h1 := ht.mono fun j h => h.2.2 i (.inr rfl)
    obtain ⟨τ, hτ⟩ := key i h1
    refine (decided_after g hv hτ).congr (h1.mono fun j h => ?_)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
    simp [requestStep, hs]

end CriticalFK.P1456
