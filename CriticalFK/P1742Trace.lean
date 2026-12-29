import CriticalFK.P1742Draw

/-! P1742: every point of a trunk is joined to the tips of the two neighbouring states by at most four
flags of the closed disk, consecutive ones with a common point in the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open I01 P490 P1285

section
variable {n : ℕ} (s : ST1.Sample (ST4.size n))

/-- The point lies in the placed closed flag. -/
def On (t : ST1.Flag (ST4.size n)) (x : ST1.Sphere) : Prop :=
  ∃ q, pl s (pt (ST1.representative s.1) t q) = x

/-- `k` flags lead from one point to the other; all common points are in `K`. -/
inductive Hop (K : Set ST1.Sphere) : ℕ → ST1.Sphere → ST1.Sphere → Prop
  | refl (x) (hx : x ∈ K) : Hop K 0 x x
  | step (k x y z) (t) (hx : x ∈ K) (h : On s t x) (h' : On s t y) (g : Hop K k y z) : Hop K (k+1) x z

variable {s}
theorem Hop.snoc {K : Set ST1.Sphere} {k x y z t} (g : Hop s K k x y) (h : On s t y) (h' : On s t z)
    (hz : z ∈ K) : Hop s K (k+1) x z := by
  induction g with
  | refl x hx => exact .step 0 x z z t hx h h' (.refl z hz)
  | step k x y w u hx a b _ ih => exact .step _ _ _ _ u hx a b (ih h)

theorem Hop.symm {K : Set ST1.Sphere} {k x y} (g : Hop s K k x y) : Hop s K k y x := by
  induction g with
  | refl x hx => exact .refl x hx
  | step k x y w u hx a b _ ih => exact ih.snoc b a hx

/-- A pseudometric on the flags which is small for flags with a common point of `K` is small along a hop. -/
theorem Hop.bound {K : Set ST1.Sphere} {δ : ST1.Flag (ST4.size n) → ST1.Flag (ST4.size n) → ℝ} {c : ℝ}
    (tri : ∀ a b d, δ a d ≤ δ a b + δ b d)
    (hδ : ∀ z ∈ K, ∀ t u, On s t z → On s u z → δ t u ≤ c) {k x y} (g : Hop s K k x y) :
    ∀ t u, On s t x → On s u y → δ t u ≤ (k+1) * c := by
  induction g with
  | refl x hx => intro t u h h'; simpa using hδ x hx t u h h'
  | step k x y w a hx h1 h2 _ ih =>
    intro t u h h'
    have e1 := hδ x hx t a h h1
    have e2 := ih a u h2 h'
    have e3 := tri t a u
    push_cast; linarith

theorem Hop.bound4 {K : Set ST1.Sphere} {δ : ST1.Flag (ST4.size n) → ST1.Flag (ST4.size n) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (tri : ∀ a b d, δ a d ≤ δ a b + δ b d)
    (hδ : ∀ z ∈ K, ∀ t u, On s t z → On s u z → δ t u ≤ c) {k x y} (g : Hop s K k x y) (hk : k ≤ 4)
    {t u} (h : On s t x) (h' : On s u y) : δ t u ≤ 5 * c := by
  refine (g.bound tri hδ t u h h').trans (mul_le_mul_of_nonneg_right ?_ hc)
  have : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  linarith

/-- A point of a drawing with at most four lines is near both ends. -/
theorem polygon_hop {K : Set ST1.Sphere} {w : PolygonalCode} (hv : w.Valid s) (hl : w.length ≤ 4)
    {b x y : ST1.Sphere} (h0 : polygonalPoint s b w 0 = x) (h1 : polygonalPoint s b w 1 = y)
    (hK : range (fun t : unitInterval => polygonalPoint s b w t) ⊆ K) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (∃ k ≤ 4, Hop s K k x (polygonalPoint s b w r)) ∧ ∃ k ≤ 4, Hop s K k (polygonalPoint s b w r) y := by
  have mem : ∀ r ∈ Icc (0:ℝ) 1, polygonalPoint s b w r ∈ K := fun r hr => hK ⟨⟨r, hr⟩, rfl⟩
  by_cases hw : w = []
  · subst hw
    rw [polygonalPoint_empty] at h0 h1 ⊢
    subst h0 h1
    have hb := mem 0 ⟨le_rfl, zero_le_one⟩
    rw [polygonalPoint_empty] at hb
    exact ⟨⟨0, by omega, .refl _ hb⟩, 0, by omega, .refl _ hb⟩
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have hlr : (0:ℝ) < w.length := by exact_mod_cast hlen
  let f : ℕ → ℝ → ST1.Sphere := fun i => flagLinePoint s ((w[i]? : Option FlagLine).getD (0,(0,0),(0,0)))
  have hs : ∀ i, i+1 < w.length → f i 1 = f (i+1) 0 := hv.2
  have at_ : ∀ {i} (_ : i < w.length) {u : ℝ}, u ∈ Icc (i:ℝ) (i+1) →
      polygonalPoint s b w (u / w.length) = f i (u-i) := by
    intro i hi u hu
    have hi' : (i:ℝ) + 1 ≤ w.length := by exact_mod_cast hi
    have hu0 : 0 ≤ u := (Nat.cast_nonneg i).trans hu.1
    have hle : u / w.length ≤ 1 := by rw [div_le_one hlr]; exact hu.2.trans hi'
    rw [P1287.polygonalPoint_eq s b hw, min_eq_right hle, max_eq_right (by positivity),
      div_mul_cancel₀ _ hlr.ne']
    exact P1287.rawChain_on hs hi hu
  have on : ∀ i u, On s (numberedFlag n (w[i]?.getD (0,(0,0),(0,0))).1) (f i u) := fun i u => ⟨_, rfl⟩
  let E : ℕ → ST1.Sphere := fun i => polygonalPoint s b w ((i:ℝ) / w.length)
  have E0 : ∀ i < w.length, E i = f i 0 := by
    intro i hi
    have := at_ hi (u := i) ⟨le_rfl, by linarith⟩
    rwa [sub_self] at this
  have E1 : ∀ i < w.length, E (i+1) = f i 1 := by
    intro i hi
    have := at_ hi (u := ((i+1 : ℕ) : ℝ)) (by push_cast; exact ⟨by linarith, le_rfl⟩)
    refine this.trans ?_
    push_cast; rw [add_sub_cancel_left]
  have EK : ∀ i ≤ w.length, E i ∈ K := by
    intro i hi
    have hi : (i:ℝ) ≤ w.length := by exact_mod_cast hi
    exact mem _ ⟨by positivity, by rw [div_le_one hlr]; exact hi⟩
  have hop : ∀ k i, i + k ≤ w.length → Hop s K k (E i) (E (i+k)) := by
    intro k
    induction k with
    | zero => intro i hi; exact .refl _ (EK i hi)
    | succ k ih =>
      intro i hi
      have h := ih (i+1) (by omega)
      rw [show i + 1 + k = i + (k+1) by omega] at h
      exact .step k _ _ _ _ (EK i (by omega)) (by rw [E0 i (by omega)]; exact on i 0)
        (by rw [E1 i (by omega)]; exact on i 1) h
  have ex : E 0 = x := by rw [← h0]; simp [E]
  have ey : E w.length = y := by rw [← h1]; simp only [E]; rw [div_self hlr.ne']
  obtain ⟨i, hi, hu⟩ := P1287.exists_piece hlen (u := r * w.length)
    ⟨mul_nonneg hr.1 hlr.le, mul_le_of_le_one_left hlr.le hr.2⟩
  have hz := at_ hi hu
  rw [mul_div_cancel_right₀ _ hlr.ne'] at hz
  have hzK := mem r hr
  have oz : On s (numberedFlag n (w[i]?.getD (0,(0,0),(0,0))).1) (polygonalPoint s b w r) := by
    rw [hz]; exact on i _
  refine ⟨⟨i+1, by omega, ?_⟩, w.length - (i+1) + 1, by omega, ?_⟩
  · have h := hop i 0 (by omega)
    rw [ex, Nat.zero_add] at h
    exact h.snoc (by rw [E0 i hi]; exact on i 0) oz hzK
  · have h := hop (w.length - (i+1)) (i+1) (by omega)
    rw [show i + 1 + (w.length - (i+1)) = w.length by omega, ey] at h
    exact .step _ _ _ _ _ hzK oz (by rw [E1 i hi]; exact on i 1) h
end

/-- The states of a trunk. -/
def states {n : ℕ+} {M : ST1.Decorated n} (z : EmbeddedCode M) : List (EmbeddedDisk M) :=
  embeddedSegment z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2

def tipAt {n : ℕ} (s : ST1.Sample (ST4.size n)) (z : EmbeddedCode (ST1.representative s.1)) (i : ℕ) :
    ST1.Sphere := pl s ((states z)[i]?.getD z.2).tip

/-- **The trunk near the tips of its states**, for one original sphere. -/
theorem trunk_at {n : ℕ} (s : ST1.Sample (ST4.size n)) (z : EmbeddedCode (ST1.representative s.1))
    (hg : P1253.Good z) (hp : 0 < z.1.perimeter) :
    (states z).length = (S19.balancedSegment z.1).word.length + 1 ∧
    0 < (S19.balancedSegment z.1).word.length ∧ Continuous (originalTrunkPoint s z) ∧
    ∀ r ∈ Icc (0:ℝ) (S19.balancedSegment z.1).word.length,
      let i := min ⌊r⌋₊ ((S19.balancedSegment z.1).word.length - 1)
      let x := originalTrunkPoint s z (r / F14.segmentBudget z.1.perimeter)
      (∃ k ≤ 4, Hop s (pl s '' z.2.cell) k (tipAt s z i) x) ∧
        ∃ k ≤ 4, Hop s (pl s '' z.2.cell) k x (tipAt s z (i+1)) := by
  obtain ⟨hlen, hlong, hsteps⟩ := P1288.Gap8_of P1282.Gap2_of P1283.Gap3_of
    P1253.inheritance _ _ z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2 hg.wf hg.rep hg.geo
  have hbudget : 0 < F14.segmentBudget z.1.perimeter := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hnot : z.1 ≠ .point := by
    intro he; rw [he] at hp; exact absurd hp (Nat.lt_irrefl 0)
  have hband : F14.InBand z.1.perimeter z.1.perimeter := by constructor <;> omega
  have hlength : 1 < (states z).length := hlong hbudget hband hnot
  have hN : (states z).length = (S19.balancedSegment z.1).word.length + 1 := hlen
  change ∀ i, i + 1 < (states z).length → _ at hsteps
  generalize (S19.balancedSegment z.1).word.length = N at hN ⊢
  have hN0 : 0 < N := by omega
  let base := tipAt s z
  let codes := fun i : ℕ =>
    let T := (states z)[i]?.getD z.2
    let U := (states z)[i+1]?.getD T
    originalAdvanceCode s ((F14.DiskCode.retained^[i]) z.1) T U
  have hpieces : ∀ i < N, (codes i).length ≤ 4 ∧ (codes i).Valid s ∧
      polygonalPoint s (base i) (codes i) 0 = base i ∧
      polygonalPoint s (base i) (codes i) 1 = base (i+1) ∧
      range (fun t : unitInterval => polygonalPoint s (base i) (codes i) t) ⊆ pl s '' z.2.cell := by
    intro i hi
    have hi' : i+1 < (states z).length := by omega
    obtain ⟨hw, hT, hU, hret, hreg⟩ := hsteps i hi'
    obtain ⟨h4, h⟩ := original_draws s _ _ _ hw hT hU hret
    refine ⟨h4, h.1, h.2.1, h.2.2.1.trans ?_, h.2.2.2.trans (image_mono hreg)⟩
    change pl s _ = pl s _
    congr 2
    exact P506.list_default_irrelevant (states z) (i+1) hi' _ _
  have hk : (states z).length - 1 = N := by omega
  have hchain := (P1287.Gap7_of n s N base codes (pl s '' z.2.cell) hN0 fun i hi => (hpieces i hi).2).1
  have heq : originalTrunkPoint s z = fun t =>
      P506.clampedChain N (fun i => polygonalPoint s (base i) (codes i))
        (F14.segmentBudget z.1.perimeter * t) := by
    funext t
    have := P1254.trunkPoint_eq_chain s z t
    refine this.trans ?_
    change P506.clampedChain ((states z).length - 1) _ _ = _
    rw [hk]; rfl
  have hB : (0:ℝ) < F14.segmentBudget z.1.perimeter := by exact_mod_cast hbudget
  refine ⟨hN, hN0, ?_, ?_⟩
  · rw [heq]; exact hchain.comp (continuous_const.mul continuous_id)
  · intro r hr
    dsimp only
    have hi : min ⌊r⌋₊ (N-1) < N := by omega
    have e : originalTrunkPoint s z (r / F14.segmentBudget z.1.perimeter) =
        polygonalPoint s (base (min ⌊r⌋₊ (N-1))) (codes (min ⌊r⌋₊ (N-1))) (r - (min ⌊r⌋₊ (N-1) : ℕ)) := by
      rw [heq]
      dsimp only
      rw [mul_div_cancel₀ _ hB.ne']
      simp only [P506.clampedChain, min_eq_right hr.2, max_eq_right hr.1]
    rw [e]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpieces _ hi
    refine polygon_hop h2 h1 h3 h4 h5 ⟨sub_nonneg.2 ?_, ?_⟩
    · exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hr.1)
    · rcases le_total ⌊r⌋₊ (N-1) with h | h
      · rw [min_eq_left h]; linarith [Nat.lt_floor_add_one r]
      · rw [min_eq_right h, Nat.cast_pred hN0]; linarith [hr.2]

end CriticalFK.P1742
#print axioms CriticalFK.P1742.trunk_at
