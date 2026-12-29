import CriticalFK.P2200Cover
import CriticalFK.P2199Twin
import CriticalFK.P2178Ports

/-! P2200, two inputs (deterministic). `Win`: a passage of one input, the caller a between s and s + r, with the entries of its block: every child which is born in the passage is an entry (tree and cells), and jumps are children.
`track_of`: two passages with the same side path and the same entries are a `P2178.Track`; so the children correspond, with their trees and cells. `Win.seen`: a passage under a similarity and a change of the unit. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2200
open I01 P701 P2178 P2199
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt below')
open P1996 (seenBy side_unit perim_unit life_unit born_seen core_seen time_back)

/-- The tree T with the cells `cells` is the caller d with everything below it. -/
def EntryAt (v : SurfaceInput) (T : S12.PrimaryInput) (cells : S12.Address → Set ST1.Sphere) (d : S12.Address) : Prop :=
  ∀ e, nodeBare (T e) = (nodeAt v (below' d e)).map bare ∧ cells e = core .marks v (below' d e)

theorem EntryAt.like {v v' : SurfaceInput} {T : S12.PrimaryInput} {cells : S12.Address → Set ST1.Sphere} {d d' : S12.Address} (h : EntryAt v T cells d) (h' : EntryAt v' T cells d') : Like v d v' d' :=
  fun e => ⟨(h e).1.symm.trans (h' e).1, (h e).2.symm.trans (h' e).2⟩

/-- The entries with numbers from m on are the children cut off in the passages of a block, and a is cut between s and s + r in one of them. -/
structure Win (v : SurfaceInput) (a : S12.Address) (s r : ℝ≥0) (p : S12.PrimaryNode) (m : ℕ) (T : ℕ → S12.PrimaryInput) (cells : ℕ → S12.Address → Set ST1.Sphere) : Prop where
  node : nodeAt v a = some p
  alive : ((s + r : ℝ≥0) : ℝ≥0∞) < lifeOf p
  kids : ∀ i k u, 0 < u → u < r → BornAt v a i k (s + u) → ∃ ι, m ≤ ι ∧ EntryAt v (T ι) (cells ι) (kid a i)
  has : ∀ ι, m ≤ ι → ∃ d, EntryAt v (T ι) (cells ι) d
  jump : ∀ k u (c : ℝ), 0 < u → u < r → c ≠ 0 → Tendsto (sideOf p k) (𝓝[<] (s + u)) (𝓝 (sideOf p k (s + u) + c)) → ∃ i q, nodeAt v (kid a i) = some q ∧ perimOf q = |c|
  one : ∀ i d q q', nodeAt v (kid a i) = some q → nodeAt v d = some q' → perimOf q = perimOf q' → kid a i = d

variable {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} {m : ℕ} {T : ℕ → S12.PrimaryInput} {cells : ℕ → S12.Address → Set ST1.Sphere}

/-- Births have partners. -/
theorem Win.born (h : Win v a s r p m T cells) (h' : Win v' a' s' r p' m T cells) (hs : ∀ k, ∀ u < r, sideOf p' k (s' + u) - sideOf p' k s' = sideOf p k (s + u) - sideOf p k s) {i : ℕ} {k : Fin 2} {u : ℝ≥0} (h0 : 0 < u) (hu : u < r)
    (hb : BornAt v a i k (s + u)) : ∃ i', BornAt v' a' i' k (s' + u) ∧ Like v (kid a i) v' (kid a' i') := by
  obtain ⟨ι, hι, K⟩ := h.kids i k u h0 hu hb
  obtain ⟨d', K'⟩ := h'.has ι hι
  have L := K.like K'
  obtain ⟨p₁, c, h1, h2, h3, h4, h5, h6⟩ := hb
  cases Option.some.inj (h1.symm.trans h.node)
  obtain ⟨c', g1, g2⟩ := L.node h2
  have e2 : c'.2.1 = c.2.1 := (congrArg (fun x => x.1.1) g2).symm
  -- the side of the partner jumps in the same way
  have lim : Tendsto (sideOf p' k) (𝓝[<] (s' + u)) (𝓝 (sideOf p' k (s' + u) + if c'.2.1 = true then -perimOf c' else perimOf c')) := by
    rw [e2, ← bare_perim g2]
    have q := (h6.comp (slide s s' h0)).add_const (sideOf p' k s' - sideOf p k s)
    have e : sideOf p k (s + u) + (if c.2.1 = true then -perimOf c else perimOf c) + (sideOf p' k s' - sideOf p k s) = sideOf p' k (s' + u) + if c.2.1 = true then -perimOf c else perimOf c := by
      linarith [hs k u hu]
    rw [e] at q
    refine q.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_add_of_pos_right s' h0)), self_mem_nhdsWithin] with w (hw : s' < w) (hw' : w < s' + u)
    obtain ⟨w, rfl⟩ := exists_add_of_le hw.le
    have hw' : w < u := lt_of_add_lt_add_left hw'
    simp only [Function.comp_apply, add_tsub_cancel_left]
    linarith [hs k w (hw'.trans hu)]
  have pos : 0 < perimOf c' := bare_perim g2 ▸ h3
  obtain ⟨i', q, f1, f2⟩ := h'.jump k u (if c'.2.1 = true then -perimOf c' else perimOf c') h0 hu (by split_ifs <;> linarith) lim
  have f2 : perimOf q = perimOf c' := by
    rw [f2]; split_ifs
    · rw [abs_neg, abs_of_pos pos]
    · exact abs_of_pos pos
  obtain rfl := h'.one i' d' q c' f1 g1 f2
  exact ⟨i', ⟨p', c', h'.node, g1, pos, by positivity, lt_trans (ENNReal.coe_lt_coe.2 (by gcongr)) h'.alive, lim⟩, L⟩

/-- **Two passages with the same path and the same entries.** -/
theorem track_of (h : Win v a s r p m T cells) (h' : Win v' a' s' r p' m T cells) (hs : ∀ k, ∀ u < r, sideOf p' k (s' + u) - sideOf p' k s' = sideOf p k (s + u) - sideOf p k s) : Track v a s v' a' s' r p p' :=
  ⟨h.node, h'.node, hs, fun _ _ _ h0 hu hb => h.born h' hs h0 hu hb, fun _ _ _ h0 hu hb => h'.born h (fun k u hu => (hs k u hu).symm) h0 hu hb⟩

section seen
variable {t : ℝ} {z a₀ : ℂ} (ht : 0 < t) (ha : a₀ ≠ 0)
include ht ha

omit ht in
theorem EntryAt.seen (hd : Function.Injective v.2.1.1.1.2) {T : S12.PrimaryInput} {cells : S12.Address → Set ST1.Sphere} {d : S12.Address} (h : EntryAt v T cells d) :
    EntryAt (seenBy t z a₀ v) (convertTree t T) (fun e => affineSphere z a₀ ⁻¹' cells e) d := by
  intro e
  refine ⟨?_, by dsimp only; rw [core_seen ha hd, (h e).2]⟩
  rw [node_seen]
  have h1 := (h e).1
  unfold convertTree
  cases hn : T e with
  | inl u =>
    rw [hn] at h1
    rw [Option.map_eq_none_iff.1 h1.symm]; rfl
  | inr q =>
    rw [hn] at h1
    obtain ⟨q', h2, h3⟩ := Option.map_eq_some_iff.1 h1.symm
    rw [h2]
    change some (bare (convertNode t q)) = some (bare (convertNode t q'))
    rw [bare_to, bare_to, h3]

theorem Win.seen (hd : Function.Injective v.2.1.1.1.2) (h : Win v a (t.toNNReal * s) (t.toNNReal * r) p m T cells) :
    Win (seenBy t z a₀ v) a s r (convertNode t p) m (fun ι => convertTree t (T ι)) (fun ι e => affineSphere z a₀ ⁻¹' cells ι e) := by
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  refine ⟨by rw [node_seen, h.node]; rfl, by rw [life_unit ht, mul_add]; exact h.alive, fun i k u h0 hu hb => ?_, fun ι hι => ?_, fun k u c h0 hu hc hl => ?_, fun i d q q' h1 h2 h3 => ?_⟩
  · have hb := (born_seen ht _ _ _ _).1 hb
    rw [mul_add] at hb
    obtain ⟨ι, h1, h2⟩ := h.kids i k _ (by positivity) (by gcongr) hb
    exact ⟨ι, h1, h2.seen ha hd⟩
  · obtain ⟨d, h1⟩ := h.has ι hι
    exact ⟨d, h1.seen ha hd⟩
  · have g : Tendsto (fun w : ℝ≥0 => t.toNNReal⁻¹ * w) (𝓝[<] (t.toNNReal * s + t.toNNReal * u)) (𝓝[<] (s + u)) := by
      have e : t.toNNReal⁻¹ * (t.toNNReal * s + t.toNNReal * u) = s + u := by rw [← mul_add, inv_mul_cancel_left₀ hT.ne']
      refine tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w (hw : w < _)
      refine mem_Iio.2 ?_
      rw [← e]; exact mul_lt_mul_of_pos_left hw (inv_pos.2 hT)
    have q := (hl.comp g).const_mul t
    obtain ⟨i, q, f1, f2⟩ := h.jump k (t.toNNReal * u) (t * c) (by positivity) (by gcongr) (mul_ne_zero ht.ne' hc) (by
      have e : t * (sideOf (convertNode t p) k (s + u) + c) = sideOf p k (t.toNNReal * s + t.toNNReal * u) + t * c := by
        rw [side_unit ht, mul_add, mul_add, mul_inv_cancel_left₀ ht.ne']
      rw [e] at q
      refine q.congr fun w => ?_
      rw [Function.comp_apply, side_unit ht, time_back ht, mul_inv_cancel_left₀ ht.ne'])
    exact ⟨i, convertNode t q, by rw [node_seen, f1]; rfl, by rw [perim_unit ht, f2, abs_mul, abs_of_pos ht, inv_mul_cancel_left₀ ht.ne']⟩
  · obtain ⟨q, m1, rfl⟩ := node_back h1
    obtain ⟨q', m2, rfl⟩ := node_back h2
    rw [perim_unit ht, perim_unit ht, mul_right_inj' hi.ne'] at h3
    exact h.one i d q q' m1 m2 h3

end seen

/-! ### Rims of twin passages -/

section rims
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {ω' : Ω'}

/-- What the interfaces of one passage are: G o k is the created (`true`) or consumed (`false`) interface on the side k. -/
def Ports (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (s t : ℝ≥0) (p : S12.PrimaryNode) (G : Bool → Fin 2 → ℕ → List (ℕ × ℕ)) : Prop :=
  ∃ F H : ℕ → ℕ, P1823.Stop x.primary ω a p 1 F s ∧ P1823.Stop x.primary ω a p 0 H t ∧ ∀ k : Fin 2, ∃ E L L', Spent p k s t E L L' ∧ L ≤ sideOf p k s ∧
    Shown x (G false k) (fun j => SlotAt x ω j a (F j) k) L ∧ Taken x.primary.scale (G false k) L ∧ Shown x (G true k) (fun j => SlotAt x ω j a (H j) k) L' ∧ Taken x.primary.scale (G true k) L'

/-- **Interfaces of twin passages convert.** -/
theorem ports_convert {g g' : Rule} (S : Sound g g' x ω) (S' : Sound g g' y ω') {t : ℝ} {z a₀ : ℂ} (ht : 0 < t) (ha : a₀ ≠ 0) (hd : Function.Injective (surfaceInput x ω).2.1.1.1.2) {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (hr : 0 < r)
    (hp : nodeAt (surfaceInput x ω) a = some p) (l : ((t.toNNReal * (s + r) : ℝ≥0) : ℝ≥0∞) < lifeOf p) (l' : ((s' + r : ℝ≥0) : ℝ≥0∞) < lifeOf p')
    (T : Track (seenBy t z a₀ (surfaceInput x ω)) a s (surfaceInput y ω') a' s' r (convertNode t p) p') {G G' : Bool → Fin 2 → ℕ → List (ℕ × ℕ)}
    (P : Ports x ω a (t.toNNReal * s) (t.toNNReal * (s + r)) p G) (P' : Ports y ω' a' s' (s' + r) p' G') (o : Bool) (k : Fin 2) : P2025.Converts x y t z a₀ ω ω' (G o k) (G' o k) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have hst : t.toNNReal * s < t.toNNReal * (s + r) := by gcongr; exact lt_add_of_pos_right _ hr
  have hst' : s' < s' + r := lt_add_of_pos_right _ hr
  obtain ⟨F, H, f1, f2, f3⟩ := P
  obtain ⟨F', H', f1', f2', f3'⟩ := P'
  obtain ⟨E, L, L', g1, g2, g3, c3, g4, c4⟩ := f3 k
  obtain ⟨E₁, L₁, L₁', g1', g2', g3', c3', g4', c4'⟩ := f3' k
  have G₀ := spent_seen ht g1
  have G₁ := T.spent hr G₀
  obtain ⟨rfl, rfl, rfl⟩ := Spent.unique hst' G₁ g1'
  have div : ∀ {φ ψ M : ℝ}, 0 ≤ φ → φ < ψ → ψ < M → 0 ≤ φ / t ∧ φ / t < ψ / t ∧ ψ / t < M / t := fun h0 h1 h2 => ⟨by positivity, by gcongr, by gcongr⟩
  cases o with
  | false =>
    refine converts_from ht S.scale S'.scale (fun _ _ h0 h1 => covers_of S.scale g3.1 c3 h0 h1) (fun _ _ h0 h1 => covers_of S'.scale g3'.1 c3' h0 h1) fun φ ψ x0 x1 x2 => ?_
    obtain ⟨y0, y1, y2⟩ := div x0 x1 x2
    rw [old_part S hp ((ENNReal.coe_lt_coe.2 hst).trans l) f1 g3 g2 x0 x1 x2, old_part S' T.node' ((ENNReal.coe_lt_coe.2 hst').trans l') f1' g3' g2' y0 y1 y2]
    refine closure_back ht ha fun c u _ c2 => ?_
    have hc : c / t < L / t := div_lt_div_of_pos_right (c2.trans x2) ht
    rw [← names_eq (partner_spent T G₀ hc) (partner_spent T.symm G₁ hc) u, deep_seen ht, loc_seen ht ha hd]
    exact Iff.rfl
  | true =>
    refine converts_from ht S.scale S'.scale (fun _ _ h0 h1 => covers_of S.scale g4.1 c4 h0 h1) (fun _ _ h0 h1 => covers_of S'.scale g4'.1 c4' h0 h1) fun φ ψ x0 x1 x2 => ?_
    obtain ⟨y0, y1, y2⟩ := div x0 x1 x2
    rw [new_part S hp hst l f2 g1 g4 x0 x1 x2, new_part S' T.node' hst' l' f2' G₁ g4' y0 y1 y2]
    refine closure_back ht ha fun c u _ _ => ?_
    rw [← T.fresh_iff, fresh_seen ht ha hd]

end rims
end CriticalFK.P2200
