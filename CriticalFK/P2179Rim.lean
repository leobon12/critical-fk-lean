import CriticalFK.P2179Defs
import CriticalFK.P2178Window
import CriticalFK.P2176Rim

/-! P2179: from labels to limits. If an interface runs along a ring (`Follows`), its rim is the part of the ring with these numbers (`ring_in`, `in_ring`); so two interfaces whose rims agree run along the same ring and, on the same side, at the same place (`same_place`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2179
open I01 P1548 P2153
open P2178 (trace rim_part Show)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {q s t : BoundaryPort} {g d g' d' : S12.Address} {rev rev' : Bool} {κ κ' u w u' w' φ ψ φ' ψ' : ℝ}

theorem low_high (rev : Bool) (κ φ ψ : ℝ) : high rev κ φ ψ = low rev κ φ ψ + (ψ - φ) := by cases rev <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem low_mono (rev : Bool) (κ : ℝ) (h1 : u ≤ φ) (h2 : ψ ≤ w) : low rev κ u w ≤ low rev κ φ ψ ∧ high rev κ φ ψ ≤ high rev κ u w := by
  cases rev <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

/-- A slot whose number on the ring lies in the window has a depth in the window. -/
theorem back {S x n η : ℝ} (h1 : low rev κ φ ψ * S ≤ x) (h2 : x ≤ high rev κ φ ψ * S) (h : |x - spot rev (κ * S) n| ≤ η * S) : (φ - η) * S ≤ n ∧ n ≤ (ψ + η) * S := by
  rw [abs_le] at h
  cases rev <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at h1 h2 h <;> constructor <;> linarith [h.1, h.2]

/-- A window inside of the image of a window is the image of a window. -/
theorem pull {σ : Bool} {o : ℝ} (h1 : low σ o u w < u') (h2 : u' < w') (h3 : w' < high σ o u w) : ∃ φ ψ, u < φ ∧ φ < ψ ∧ ψ < w ∧ low σ o φ ψ = u' ∧ high σ o φ ψ = w' := by
  cases σ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true] at h1 h3 ⊢
  · exact ⟨u' - o, w' - o, by linarith, by linarith, by linarith, by ring, by ring⟩
  · exact ⟨o - w', o - u', by linarith, by linarith, by linarith, by ring, by ring⟩

/-- The part of the ring lies on the rim of the interface. -/
theorem ring_in (h : ∀ᶠ j in atTop, ∀ x ℓ ℓ', Ring y b.ω j g d x ℓ → Ring y b.ω j g d x ℓ' → ℓ = ℓ') (F : Follows y b q g d rev κ u w) (h1 : u ≤ φ) (h2 : ψ ≤ w) {η : ℝ} (hη : 0 < η) (hs : Tendsto y.primary.scale atTop atTop) :
    ringRim y b.ω g d (low rev κ φ ψ + η) (high rev κ φ ψ - η) ⊆ b.rim y q φ ψ := by
  rw [rim_part]
  obtain ⟨m1, m2⟩ := low_mono rev κ h1 h2
  refine P2078.upper_mono ?_
  filter_upwards [h, F.full η hη, hs.eventually_gt_atTop 0] with j k1 k2 k3
  refine iUnion₂_subset fun a ⟨a1, a2, a3⟩ => ?_
  obtain ⟨c, c1, c2, c3⟩ := k2 a.2 ((mul_le_mul_of_nonneg_right (by linarith) k3.le).trans a2) (a3.trans (mul_le_mul_of_nonneg_right (by linarith) k3.le))
  have e := k1 _ _ _ a1 c2
  rw [e]
  refine subset_biUnion_of_mem (u := fun a : ℕ × ℕ => trace y b.ω j a.1) (show c ∈ _ from ⟨c1, ?_, ?_⟩)
  all_goals
    rw [abs_le] at c3
    cases rev <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at a2 a3 c3 <;> linarith [c3.1, c3.2]

/-- The rim of the interface lies on the part of the ring. -/
theorem in_ring (F : Follows y b q g d rev κ u w) (h1 : u ≤ φ) (h2 : ψ ≤ w) {η : ℝ} (hη : 0 < η) (hs : Tendsto y.primary.scale atTop atTop) :
    b.rim y q φ ψ ⊆ ringRim y b.ω g d (low rev κ φ ψ - η) (high rev κ φ ψ + η) := by
  rw [rim_part]
  refine P2078.upper_mono ?_
  filter_upwards [F.sound η hη, hs.eventually_gt_atTop 0] with j k2 k3
  refine iUnion₂_subset fun a ⟨a1, a2, a3⟩ => ?_
  obtain ⟨x, c2, c3⟩ := k2 a a1 ((mul_le_mul_of_nonneg_right h1 k3.le).trans a2) (a3.trans (mul_le_mul_of_nonneg_right h2 k3.le))
  refine fun p hp => mem_iUnion₂.2 ⟨(a.1, x), ⟨c2, ?_, ?_⟩, hp⟩
  all_goals
    rw [abs_le] at c3
    dsimp only
    cases rev <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at c3 ⊢ <;> linarith [c3.1, c3.2]

/-- **Equal rims lie on the same ring**, and on one side at the same place. -/
theorem same_place (hs : Tendsto y.primary.scale atTop atTop) (hl : Labels y b.ω) (hL : Loops y b.ω) (F : Follows y b s g d rev κ u w) (F' : Follows y b t g' d' rev' κ' u' w')
    (h1 : u ≤ φ) (h2 : φ < ψ) (h3 : ψ ≤ w) (h1' : u' ≤ φ') (h2' : φ' < ψ') (h3' : ψ' ≤ w') (h : b.rim y s φ ψ ⊆ b.rim y t φ' ψ') :
    g = g' ∧ (d = d' → low rev' κ' φ' ψ' ≤ low rev κ φ ψ ∧ high rev κ φ ψ ≤ high rev' κ' φ' ψ') := by
  obtain ⟨m1, m2⟩ := low_mono rev κ h1 h3
  obtain ⟨m1', m2'⟩ := low_mono rev' κ' h1' h3'
  have e := low_high rev κ φ ψ
  have e' := low_high rev' κ' φ' ψ'
  have p := F.pos; have p' := F'.pos; have l := F.lt; have l' := F'.lt
  have key : ∀ η : ℝ, 0 < η → η < (ψ - φ) / 2 → η < low rev' κ' φ' ψ' → η < size (surfaceInput y b.ω) g' d' - high rev' κ' φ' ψ' → g = g' ∧ (d = d' → low rev' κ' φ' ψ' - η ≤ low rev κ φ ψ + η ∧ high rev κ φ ψ - η ≤ high rev' κ' φ' ψ' + η) :=
    fun η a1 a2 a3 a4 => hL g d g' d' F.side F'.side _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      ((ring_in (hl.one g d F.side) F h1 h3 a1 hs).trans (h.trans (in_ring F' h1' h3' a1 hs)))
  obtain ⟨η₀, z0, z1⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < min ((ψ - φ) / 2) (min (low rev' κ' φ' ψ') (size (surfaceInput y b.ω) g' d' - high rev' κ' φ' ψ')) :=
    exists_between (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨z1, z2⟩ := lt_min_iff.1 z1
  obtain ⟨z2, z3⟩ := lt_min_iff.1 z2
  refine ⟨(key η₀ z0 z1 z2 z3).1, fun hd => ⟨le_of_forall_pos_le_add fun ε hε => ?_, le_of_forall_pos_le_add fun ε hε => ?_⟩⟩
  all_goals
    have x1 : min η₀ (ε / 2) ≤ η₀ := min_le_left _ _
    have x2 : min η₀ (ε / 2) ≤ ε / 2 := min_le_right _ _
    have := (key (min η₀ (ε / 2)) (lt_min z0 (by linarith)) (by linarith) (by linarith) (by linarith)).2 hd
  · linarith [this.1]
  · linarith [this.2]

/-! ### Labels in every window -/

/-- A natural number in a window. -/
theorem nat_in (hs : Tendsto y.primary.scale atTop atTop) (h0 : 0 ≤ φ) (h : φ < ψ) : ∀ᶠ j in atTop, ∃ n : ℕ, φ * y.primary.scale j ≤ n ∧ (n : ℝ) ≤ ψ * y.primary.scale j := by
  filter_upwards [hs.eventually_ge_atTop (1 / (ψ - φ)), hs.eventually_gt_atTop 0] with j g3 g4
  have hd := sub_pos.2 h
  rw [div_le_iff₀ hd] at g3
  exact ⟨⌈φ * y.primary.scale j⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (mul_nonneg h0 g4.le)]⟩

/-- An interface which runs along rings has a slot in every window; there it lies on the ring. -/
theorem some_in (hs : Tendsto y.primary.scale atTop atTop) (F : Follows y b q g d rev κ u w) (h1 : u ≤ φ) (h2 : φ < ψ) (h3 : ψ ≤ w) :
    ∀ᶠ j in atTop, ∃ a ∈ b.face y q j, φ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * y.primary.scale j := by
  obtain ⟨m1, m2⟩ := low_mono rev κ h1 h3
  have e := low_high rev κ φ ψ
  have p := F.pos
  have hη : 0 < (ψ - φ) / 4 := by linarith
  filter_upwards [nat_in hs (φ := low rev κ φ ψ + (ψ - φ) / 4) (ψ := high rev κ φ ψ - (ψ - φ) / 4) (by linarith) (by linarith), F.full _ hη, hs.eventually_gt_atTop 0] with j ⟨x, x1, x2⟩ k2 k3
  obtain ⟨c, c1, -, c3⟩ := k2 x ((mul_le_mul_of_nonneg_right (by linarith) k3.le).trans x1) (x2.trans (mul_le_mul_of_nonneg_right (by linarith) k3.le))
  refine ⟨c, c1, ?_, ?_⟩
  all_goals
    rw [abs_le] at c3
    cases rev <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at x1 x2 c3 <;> linarith [c3.1, c3.2]

theorem runs_some (hs : Tendsto y.primary.scale atTop atTop) (R : Runs y b q d) {L : ℝ} (hL : b.Reach y q L) (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ ≤ L) :
    ∀ᶠ j in atTop, ∃ a ∈ b.face y q j, φ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * y.primary.scale j := by
  obtain ⟨u, w, g, rev, κ, a1, a2, a3, F⟩ := R L hL φ ψ h0 h1 h2
  filter_upwards [some_in hs F le_rfl a2 le_rfl, hs.eventually_gt_atTop 0] with j ⟨a, k1, k2, k3⟩ k4
  exact ⟨a, k1, (mul_le_mul_of_nonneg_right a1.le k4.le).trans k2, k3.trans (mul_le_mul_of_nonneg_right a3.le k4.le)⟩

/-- Slots near every place of a window, at once. -/
theorem runs_net (hs : Tendsto y.primary.scale atTop atTop) (R : Runs y b q d) {L : ℝ} (hL : b.Reach y q L) (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ θ : ℝ, φ * y.primary.scale j ≤ θ → θ ≤ ψ * y.primary.scale j → ∃ a ∈ b.face y q j, φ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * y.primary.scale j ∧ |(a.2 : ℝ) - θ| ≤ δ * y.primary.scale j := by
  obtain ⟨T, t1, t2⟩ := P2178.net (D := univ) h1 (fun u w _ hu _ => by obtain ⟨c, c1, c2⟩ := exists_between hu; exact ⟨c, trivial, c1, c2⟩) (half_pos hδ)
  have hT : ∀ᶠ j in atTop, ∀ c ∈ T, ∃ a ∈ b.face y q j, φ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ ψ * y.primary.scale j ∧ |(a.2 : ℝ) - c * y.primary.scale j| ≤ δ / 2 * y.primary.scale j := by
    refine (Filter.eventually_all_finset T).2 fun c hc => ?_
    obtain ⟨-, a1, a2⟩ := t1 c hc
    have x : c < min ψ (c + δ / 2) := lt_min a2 (by linarith)
    filter_upwards [runs_some hs R hL (h0.trans a1.le) x ((min_le_left _ _).trans h2), hs.eventually_gt_atTop 0] with j ⟨a, k1, k2, k3⟩ k4
    have k5 : (a.2 : ℝ) ≤ (c + δ / 2) * y.primary.scale j := k3.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) k4.le)
    refine ⟨a, k1, (mul_le_mul_of_nonneg_right a1.le k4.le).trans k2, k3.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k4.le), ?_⟩
    rw [abs_le]; constructor <;> linarith
  filter_upwards [hT, hs.eventually_gt_atTop 0] with j k1 k2 θ x1 x2
  obtain ⟨c, hc, h⟩ := t2 (θ / y.primary.scale j) ⟨(le_div_iff₀ k2).2 x1, (div_le_iff₀ k2).2 x2⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := k1 c hc
  refine ⟨a, a1, a2, a3, ?_⟩
  have e : θ - c * y.primary.scale j = (θ / y.primary.scale j - c) * y.primary.scale j := by field_simp
  have h' : |θ - c * y.primary.scale j| ≤ δ / 2 * y.primary.scale j := by
    rw [e, abs_mul, abs_of_pos k2]; exact mul_le_mul_of_nonneg_right h.le k2.le
  rw [abs_le] at a4 h' ⊢
  constructor <;> linarith [a4.1, a4.2, h'.1, h'.2]

/-! ### Two interfaces -/

variable {σ : Bool} {o : ℝ}

/-- The rims of s and t agree between α and β. -/
def Agrees (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (σ : Bool) (o α β : ℝ) : Prop :=
  ∀ α' β', α ≤ α' → α' < β' → β' ≤ β → b.rim y s α' β' = b.rim y t (low σ o α' β') (high σ o α' β')

theorem overlap_iff : b.Overlap y s t σ o φ ↔ ∃ L M, b.Reach y s L ∧ b.Reach y t M ∧ ∃ α β, 0 ≤ α ∧ α < φ ∧ φ < β ∧ β < L ∧ 0 ≤ low σ o α β ∧ high σ o α β < M ∧ Agrees y b s t σ o α β := by
  unfold Block.Overlap Agrees
  cases σ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true, add_comm o]

/-- Slots between α and β are common, moved by v. -/
def Shared (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (σ : Bool) (v : ℕ → ℤ) (α β : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ a ∈ b.face y s j, α * y.primary.scale j ≤ a.2 → (a.2 : ℝ) ≤ β * y.primary.scale j → ∃ c ∈ b.face y t j, c.1 = a.1 ∧ (c.2 : ℝ) = spot σ (v j) a.2

/-- The slots of t: numbered from 0 without gaps, and with edges. -/
def Full (y : RawSurfaceData Ω) (b : Block Ω) (t : BoundaryPort) : Prop :=
  ∀ᶠ j in atTop, (∀ n < (b.face y t j).length, ∃ c ∈ b.face y t j, c.2 = n) ∧ ∀ c ∈ b.face y t j, c.2 < (b.face y t j).length ∧ (trace y b.ω j c.1).Nonempty

end CriticalFK.P2179
