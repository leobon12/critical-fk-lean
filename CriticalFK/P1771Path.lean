import CriticalFK.P1772Law
import CriticalFK.P1694Eval
import CriticalFK.P1624Defs

/-! P1771: a clean path, seen from a time θ on, is a route in the sense of `P1624.IsRoute` with its later jumps. No probability. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1771
open P1153 P1694 P229 P151 P1624

/-- The jump of the side i. -/
abbrev J (X : S12.SidePath) (i : Fin 2) (t : ℝ≥0) : ℝ := MoT.Lev.jump (fun s => X s i) t

theorem J_zero (X : S12.SidePath) (i : Fin 2) : J X i 0 = 0 := by
  unfold J MoT.Lev.jump
  rw [leftLim_eq_of_isBot (fun _ => zero_le), sub_self]

theorem G_split (X : S12.SidePath) (t : ℝ≥0) : G X t = J X 0 t + J X 1 t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [G_zero, J_zero, J_zero, add_zero]
  have ht := pos_iff_ne_zero.2 ht
  unfold G J MoT.Lev.jump
  rw [left_tot X ht, left_coord X ht, left_coord X ht]
  unfold tot
  ring

section
variable {X : S12.SidePath} (h1 : ∀ t, J X 0 t = 0 ∨ J X 1 t = 0)
include h1

/-- A jump of one side is the whole jump. -/
theorem J_eq {i : Fin 2} {t : ℝ≥0} (h : J X i t ≠ 0) : J X i t = G X t := by
  rw [G_split]
  fin_cases i
  · rw [(h1 t).resolve_left h, add_zero]; rfl
  · rw [(h1 t).resolve_right h, zero_add]; rfl

def sideAt (X : S12.SidePath) (t : ℝ≥0) : Fin 2 := if J X 0 t ≠ 0 then 0 else 1

theorem single_J (t : ℝ≥0) (i : Fin 2) : EuclideanSpace.single (sideAt X t) (G X t) i = J X i t := by
  rw [G_split]
  unfold sideAt
  rcases h1 t with h | h
  · rw [ite_eq_right (not_not.2 h)]
    fin_cases i <;> simp [h]
  · by_cases h' : J X 0 t = 0
    · rw [ite_eq_right (not_not.2 h')]
      fin_cases i <;> simp [h, h']
    · rw [ite_eq_left h']
      fin_cases i <;> simp [h]

/-- The left limit at a time. -/
theorem left_lim {t : ℝ≥0} (ht : 0 < t) : Tendsto (fun s => X s) (𝓝[<] t) (𝓝 (X t - EuclideanSpace.single (sideAt X t) (G X t))) := by
  have e : X t - EuclideanSpace.single (sideAt X t) (G X t) = Function.leftLim (fun s => X s) t := by
    ext i
    rw [PiLp.sub_apply, single_J h1, ← left_coord X ht]
    unfold J MoT.Lev.jump
    ring
  rw [e]
  exact left_tendsto X t

theorem quiet_lim {t : ℝ≥0} (ht : 0 < t) (h : G X t = 0) : Tendsto (fun s => X s) (𝓝[<] t) (𝓝 (X t)) := by
  have := left_lim h1 ht
  have e : (EuclideanSpace.single (sideAt X t) (0 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; simp [PiLp.single_apply]
  rwa [h, e, sub_zero] at this

/-- The large jumps up to a time. -/
def big (X : S12.SidePath) (ε : ℝ) (t : ℝ≥0) : Set ℝ≥0 := {u | u ∈ Ioc 0 t ∧ ε < |G X u|}

omit h1 in
theorem big_finite (X : S12.SidePath) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) : (big X ε t).Finite :=
  (finite_big X t hε).subset fun _ h => ⟨h.1.2, h.2.le⟩

theorem sum_big (ε : ℝ) (t : ℝ≥0) (i : Fin 2) : ∑ᶠ u ∈ big X ε t, J X i u = largeSum (fun s => X s i) ε t := by
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext u
  simp only [mem_inter_iff, Function.mem_support]
  refine and_congr_left fun h => and_congr_right fun _ => ?_
  change _ ↔ ε < |J X i u|
  rw [J_eq h1 h]

theorem count_big {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) : (({u | u ∈ big X ε t ∧ 0 < G X u}.ncard : ℕ) : ℝ) =
    (bigJumps (fun s => X s 0) ε t).ncard + (bigJumps (fun s => X s 1) ε t).ncard := by
  have key : ∀ i u, u ∈ bigJumps (fun s => X s i) ε t ↔ u ∈ Ioc 0 t ∧ ε < J X i u := fun i u => Iff.rfl
  have hd : Disjoint (bigJumps (fun s => X s 0) ε t) (bigJumps (fun s => X s 1) ε t) := disjoint_left.2 fun u h h' => by
    have h := ((key 0 u).1 h).2; have h' := ((key 1 u).1 h').2
    rcases h1 u with h3 | h3 <;> linarith
  have e : {u | u ∈ big X ε t ∧ 0 < G X u} = bigJumps (fun s => X s 0) ε t ∪ bigJumps (fun s => X s 1) ε t := by
    ext u
    rw [mem_union, key, key, ← and_or_left]
    change (u ∈ Ioc 0 t ∧ ε < |G X u|) ∧ 0 < G X u ↔ _
    rw [and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h2, h3⟩
      rw [abs_of_pos h3, G_split] at h2
      rcases h1 u with h4 | h4 <;> rw [h4] at h2
      · right; linarith
      · left; linarith
    · rintro (h2 | h2)
      · rw [← J_eq h1 (hε.trans h2).ne', abs_of_pos (hε.trans h2)]; exact ⟨h2, hε.trans h2⟩
      · rw [← J_eq h1 (hε.trans h2).ne', abs_of_pos (hε.trans h2)]; exact ⟨h2, hε.trans h2⟩
  have hf := (big_finite X hε t).subset (fun u (h : u ∈ {u | u ∈ big X ε t ∧ 0 < G X u}) => h.1)
  rw [e] at hf ⊢
  rw [ncard_union_eq hd (hf.subset subset_union_left) (hf.subset subset_union_right)]
  push_cast; rfl
end

theorem clean_clock {X : S12.SidePath} {l : ℝ≥0∞} (hR : P1772.Route X l) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < l) :
    Tendsto (fun ε : ℝ => ε * (({u | u ∈ big X ε t ∧ 0 < G X u}.ncard : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 (t : ℝ)) := by
  have h : ∀ i, Tendsto (fun ε : ℝ => 2 * ε * ((bigJumps (fun s => X s i) ε t).ncard : ℝ)) (𝓝[>] 0) (𝓝 (t : ℝ)) := fun i =>
    (hR.clean t ht i).2.tendsto_at (mem_Iic.2 le_rfl)
  have h2 := ((h 0).add (h 1)).div_const 2
  rw [add_self_div_two] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [count_big hR.one hε]; ring

theorem clean_sum {X : S12.SidePath} {l : ℝ≥0∞} (hR : P1772.Route X l) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < l) (i : Fin 2) :
    Tendsto (fun ε : ℝ => ∑ᶠ u ∈ big X ε t, J X i u) (𝓝[>] 0) (𝓝 (X t i - X 0 i)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [(hR.clean t ht i).1 η hη] with ε h
  rw [sum_big hR.one ε, dist_comm, Real.dist_eq]
  exact h t le_rfl

theorem signed_abs {pos : Prop} {p g : ℝ} (h0 : g ≠ 0) (hp : p = |g|) (hs : pos ↔ 0 < g) : signed pos p = g := by
  unfold signed
  split_ifs with h
  · rw [hp, abs_of_pos (hs.1 h)]
  · rw [hp, abs_of_neg (lt_of_le_of_ne (not_lt.1 fun h' => h (hs.2 h')) h0), neg_neg]

/-- What the children of a node know of its path X after the time θ. -/
structure Kids (X : S12.SidePath) (θ : ℝ≥0) (pos : ℕ → Prop) (p : ℕ → ℝ) (τ : ℕ → ℝ≥0) : Prop where
  late : ∀ k, θ < τ k
  jump : ∀ k, G X (τ k) ≠ 0
  size : ∀ k, p k = |G X (τ k)|
  sign : ∀ k, pos k ↔ 0 < G X (τ k)
  inj : Function.Injective τ
  all : ∀ s, θ < s → G X s ≠ 0 → ∃ k, τ k = s

/-- **A clean path from the time θ on is a route.** -/
theorem route_of {X Y : S12.SidePath} {l : ℝ≥0∞} {θ ζ : ℝ≥0} (hR : P1772.Route X l) (hl : l = ((θ + ζ : ℝ≥0) : ℝ≥0∞)) (hζ : 0 < ζ)
    (hY : ∀ u, Y u = X (θ + u)) (hstop : ∀ s : ℝ≥0, l ≤ s → X s = 0) (hlast : ∀ τ : ℝ≥0, G X τ ≠ 0 → (τ : ℝ≥0∞) < l)
    (hdense : ∀ u τ : ℝ≥0, u < τ → (τ : ℝ≥0∞) ≤ l → ∃ σ ∈ Ioo u τ, G X σ ≠ 0)
    (hties : ∀ σ τ, G X σ ≠ 0 → |G X σ| = |G X τ| → σ = τ) {pos : ℕ → Prop} {p : ℕ → ℝ} {τ : ℕ → ℝ≥0} (K : Kids X θ pos p τ) :
    IsRoute 1 univ pos p ζ Y (fun k => τ k - θ) fun k => sideAt X (τ k) := by
  have h1 := hR.one
  have hle : ∀ k, θ ≤ τ k := fun k => (K.late k).le
  have hsg : ∀ k, signed (pos k) (p k) = G X (τ k) := fun k => signed_abs (K.jump k) (K.size k) (K.sign k)
  have hτl : ∀ k, (τ k : ℝ≥0∞) < l := fun k => hlast _ (K.jump k)
  have hθl : (θ : ℝ≥0∞) < l := by rw [hl]; exact_mod_cast lt_add_of_pos_right θ hζ
  have shift : ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => θ + s) (𝓝[<] t) (𝓝[<] (θ + t)) := fun t ht => by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right hs θ
  have hYe : (fun s => Y s) = fun s => X (θ + s) := funext hY
  -- the children in a set of late large jumps
  have pick : ∀ (k : ℕ) (ε : ℝ), 0 < ε → τ '' {l | l ∈ univ ∧ τ l - θ ≤ τ k - θ ∧ ε < p l} = big X ε (τ k) \ big X ε θ := by
    intro k ε hε
    ext u
    simp only [mem_image, mem_ofPred_eq, mem_univ, true_and, Set.mem_sdiff, big, mem_Ioc]
    constructor
    · rintro ⟨l, ⟨h2, h3⟩, rfl⟩
      have h4 : τ l ≤ τ k := (tsub_le_tsub_iff_right (hle k)).1 h2
      exact ⟨⟨⟨zero_le.trans_lt (K.late l), h4⟩, K.size l ▸ h3⟩, fun h => absurd h.1.2 (not_le.2 (K.late l))⟩
    · rintro ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩
      have h6 : θ < u := by
        by_contra h
        exact h5 ⟨⟨h2, not_lt.1 h⟩, h4⟩
      obtain ⟨l, rfl⟩ := K.all u h6 (abs_pos.1 (hε.trans h4))
      exact ⟨l, ⟨tsub_le_tsub_right h3 θ, K.size l ▸ h4⟩, rfl⟩
  have mono : ∀ ε k, big X ε θ ⊆ big X ε (τ k) := fun ε k u h => ⟨⟨h.1.1, h.1.2.trans (hle k)⟩, h.2⟩
  refine ⟨fun k _ => ?_, fun k _ k' _ h => ?_, fun k _ => ?_, fun s hs e he => ?_, fun k _ => ?_, fun k _ => ?_, fun k _ => ?_, fun s hs => ?_, fun _ => ?_⟩
  · rw [K.size]; exact abs_pos.2 (K.jump k)
  · exact K.inj (hties _ _ (K.jump k) (by rw [← K.size, ← K.size]; exact h))
  · refine ⟨tsub_pos_of_lt (K.late k), ?_⟩
    have := hτl k
    rw [hl] at this
    rw [tsub_lt_iff_left (hle k)]
    exact_mod_cast this
  · obtain ⟨u, ⟨h2, h3⟩, h4⟩ := hdense (θ + s) (θ + min e ζ) (add_lt_add_right (lt_min he hs) θ) (by
      rw [hl]; exact_mod_cast add_le_add_right (min_le_right e ζ) θ)
    obtain ⟨k, rfl⟩ := K.all u (le_self_add.trans_lt h2) h4
    refine ⟨k, mem_univ _, lt_tsub_iff_left.2 h2, (tsub_lt_iff_left (hle k)).2 (h3.trans_le (add_le_add_right (min_le_left _ _) θ))⟩
  · have h2 := (left_lim h1 (zero_le.trans_lt (K.late k))).comp (add_tsub_cancel_of_le (hle k) ▸ shift (τ k - θ) (tsub_pos_of_lt (K.late k)))
    rw [hYe]
    simp only [hsg, hY, add_tsub_cancel_of_le (hle k)]
    exact h2
  · have h2 := (clean_clock hR (hτl k)).sub (clean_clock hR hθl)
    rw [NNReal.coe_sub (hle k)]
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have e : τ '' {l | l ∈ univ ∧ pos l ∧ τ l - θ ≤ τ k - θ ∧ ε < p l} = {u | u ∈ big X ε (τ k) ∧ 0 < G X u} \ {u | u ∈ big X ε θ ∧ 0 < G X u} := by
      have h3 := pick k ε hε
      ext u
      have h4 := Set.ext_iff.1 h3 u
      simp only [mem_image, mem_ofPred_eq, mem_univ, true_and, Set.mem_sdiff] at h4 ⊢
      constructor
      · rintro ⟨l, ⟨h5, h6⟩, rfl⟩
        have := h4.1 ⟨l, h6, rfl⟩
        exact ⟨⟨this.1, (K.sign l).1 h5⟩, fun h => this.2 h.1⟩
      · rintro ⟨⟨h5, h6⟩, h7⟩
        obtain ⟨l, h8, rfl⟩ := h4.2 ⟨h5, fun h => h7 ⟨h, h6⟩⟩
        exact ⟨l, ⟨(K.sign l).2 h6, h8⟩, rfl⟩
    have hf : ∀ t, {u | u ∈ big X ε t ∧ 0 < G X u}.Finite := fun t => (big_finite X hε t).subset fun _ h => h.1
    have hs : {u | u ∈ big X ε θ ∧ 0 < G X u} ⊆ {u | u ∈ big X ε (τ k) ∧ 0 < G X u} := fun u h => ⟨mono ε k h.1, h.2⟩
    rw [← ncard_image_of_injective _ K.inj, e, ncard_sdiff hs (hf θ), Nat.cast_sub (ncard_le_ncard hs (hf _))]
    ring
  · have h2 : ∀ i, Tendsto (fun ε : ℝ => (∑ᶠ l ∈ {l | l ∈ univ ∧ τ l - θ ≤ τ k - θ ∧ ε < p l},
        (EuclideanSpace.single (sideAt X (τ l)) (signed (pos l) (p l)) : EuclideanSpace ℝ (Fin 2))) i) (𝓝[>] 0) (𝓝 ((Y (τ k - θ) - Y 0) i)) := by
      intro i
      have h3 := (clean_sum hR (hτl k) i).sub (clean_sum hR hθl i)
      rw [hY, hY, add_tsub_cancel_of_le (hle k), add_zero, PiLp.sub_apply]
      rw [sub_sub_sub_cancel_right] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have e := pick k ε hε
      have hf : {l | l ∈ univ ∧ τ l - θ ≤ τ k - θ ∧ ε < p l}.Finite :=
        Finite.of_finite_image (e ▸ (big_finite X hε _).subset sdiff_subset) K.inj.injOn
      let φ : EuclideanSpace ℝ (Fin 2) →+ ℝ := ⟨⟨fun u => u i, rfl⟩, fun _ _ => rfl⟩
      have e2 : (∑ᶠ l ∈ {l | l ∈ univ ∧ τ l - θ ≤ τ k - θ ∧ ε < p l},
        (EuclideanSpace.single (sideAt X (τ l)) (signed (pos l) (p l)) : EuclideanSpace ℝ (Fin 2))) i =
          ∑ᶠ l ∈ {l | l ∈ univ ∧ τ l - θ ≤ τ k - θ ∧ ε < p l}, J X i (τ l) := by
        change φ _ = _
        rw [φ.map_finsum_mem _ hf]
        exact finsum_mem_congr rfl fun l _ => by rw [hsg]; exact single_J h1 _ _
      refine Eq.trans ?_ e2.symm
      rw [← finsum_mem_image (f := J X i) K.inj.injOn, e, sub_eq_iff_eq_add]
      have h4 := finsum_mem_union (f := J X i) (disjoint_sdiff_left (s := big X ε θ) (t := big X ε (τ k))) ((big_finite X hε _).subset sdiff_subset) (big_finite X hε θ)
      rw [sdiff_union_of_subset (mono ε k)] at h4
      exact h4
    exact ((PiLp.homeomorph 2 fun _ : Fin 2 => ℝ).isInducing.tendsto_nhds_iff).2 (tendsto_pi_nhds.2 h2)
  · rw [hY, hY, hstop _ (by rw [hl]; exact_mod_cast add_le_add_right hs θ), hstop _ hl.le]
  · have h0 : G X (θ + ζ) = 0 := by
      by_contra h
      exact absurd (hlast _ h) (by rw [hl]; exact lt_irrefl _)
    rw [hYe, hY]
    exact (quiet_lim h1 (by positivity) h0).comp (shift ζ hζ)

end CriticalFK.P1771
