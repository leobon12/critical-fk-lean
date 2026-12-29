import CriticalFK.P1996Move

/-! P1996: a passage or a remaining cell of x in W has its partner in y (`Passages`, `Ends`); if the partner of the piece is unique, times, parts and children correspond. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P701 P1621 P1622 P598 P1998

theorem below_nil (a : S12.Address) : below' a [] = a := by
  unfold below'; split_ifs with h
  · exact h.symm
  · exact List.append_nil a

theorem SameChild.core_eq {v v' : SurfaceInput} {c c' : S12.Address} (h : SameChild .marks v c v' c') : core .marks v c = core .marks v' c' := by
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  simpa only [below_nil] using h []

theorem SameChild.perim {v v' : SurfaceInput} {c c' : S12.Address} (h : SameChild .marks v c v' c') :
    ∃ p p', nodeAt v c = some p ∧ nodeAt v' c' = some p' ∧ perimOf p' = perimOf p := by
  obtain ⟨p, p', h1, h2, -, h4, -⟩ := h
  refine ⟨p, p', h1, h2, ?_⟩
  have key {v : SurfaceInput} {c : S12.Address} {p : S12.PrimaryNode} (h : nodeAt v c = some p) :
      ∃ q, normalTree (modeOf p) (treeBelow c v.1) [] = .inr q ∧ q.2.2.2.2.2.2.1 = p.2.2.2.2.2.2.1 := by
    have e : treeBelow c v.1 [] = .inr (Encodable.encode ([] : S12.Address), p.2) := by
      unfold treeBelow
      rw [below_nil]
      unfold nodeAt at h
      cases h' : v.1 c with
      | inl u => rw [h'] at h; cases h
      | inr p₀ => rw [h'] at h; cases h; rfl
    unfold normalTree
    rw [e]
    dsimp only
    split_ifs <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨q, e1, e2⟩ := key h1
  obtain ⟨q', e3, e4⟩ := key h2
  rw [h4, e3] at e1
  cases e1
  unfold perimOf sideOf
  rw [← e2, e4]

/-! Twins and ranks. -/

/-- d' is d seen through f, with perimeter r times as large. -/
def Twin (f : ST1.Sphere → ST1.Sphere) (r : ℝ) (v : SurfaceInput) (d : S12.Address) (v' : SurfaceInput) (d' : S12.Address) : Prop :=
  (∀ e, core .marks v' (below' d' e) = f ⁻¹' core .marks v (below' d e)) ∧ ∃ p p', nodeAt v d = some p ∧ nodeAt v' d' = some p' ∧ perimOf p' = r * perimOf p

/-- Every caller in D has a twin in D', and conversely. -/
def Twins (f : ST1.Sphere → ST1.Sphere) (r : ℝ) (v : SurfaceInput) (D : Set S12.Address) (v' : SurfaceInput) (D' : Set S12.Address) : Prop :=
  (∀ d ∈ D, ∃ d' ∈ D', Twin f r v d v' d') ∧ ∀ d' ∈ D', ∃ d ∈ D, Twin f r v d v' d'

theorem Twins.iUnion {f : ST1.Sphere → ST1.Sphere} {r : ℝ} {v v' : SurfaceInput} {K : Set ℕ} {D D' : ℕ → Set S12.Address} (h : ∀ k ∈ K, Twins f r v (D k) v' (D' k)) :
    Twins f r v (⋃ k ∈ K, D k) v' (⋃ k ∈ K, D' k) := by
  constructor
  · intro d hd
    obtain ⟨k, hk, hd⟩ := mem_iUnion₂.1 hd
    obtain ⟨d', h1, h2⟩ := (h k hk).1 d hd
    exact ⟨d', mem_iUnion₂.2 ⟨k, hk, h1⟩, h2⟩
  · intro d hd
    obtain ⟨k, hk, hd⟩ := mem_iUnion₂.1 hd
    obtain ⟨d', h1, h2⟩ := (h k hk).2 d hd
    exact ⟨d', mem_iUnion₂.2 ⟨k, hk, h1⟩, h2⟩

theorem Twins.rank {f : ST1.Sphere → ST1.Sphere} {r : ℝ} (hr : 0 < r) {v v' : SurfaceInput} {D D' : Set S12.Address} (h : Twins f r v D v' D') {d d' : S12.Address}
    (hd : d ∈ D) (hd' : d' ∈ D') (ht : Twin f r v d v' d') (n : ℕ) : HasRank v' D' d' n ↔ HasRank v D d n := by
  obtain ⟨-, p, p', e1, e2, e3⟩ := ht
  have key : {π : ℝ | ∃ c ∈ D', ∃ q, nodeAt v' c = some q ∧ perimOf q = π ∧ perimOf p' < π} =
      (fun π => r * π) '' {π : ℝ | ∃ c ∈ D, ∃ q, nodeAt v c = some q ∧ perimOf q = π ∧ perimOf p < π} := by
    ext π
    constructor
    · rintro ⟨c', h1, q', h2, rfl, h4⟩
      obtain ⟨c, g1, -, q, q₁, g2, g3, g4⟩ := h.2 c' h1
      rw [h2] at g3; cases g3
      exact ⟨_, ⟨c, g1, q, g2, rfl, by rw [e3, g4] at h4; exact lt_of_mul_lt_mul_left h4 hr.le⟩, g4.symm⟩
    · rintro ⟨_, ⟨c, h1, q, h2, rfl, h4⟩, rfl⟩
      obtain ⟨c', g1, -, q₁, q', g2, g3, g4⟩ := h.1 c h1
      rw [h2] at g2; cases g2
      exact ⟨c', g1, q', g3, g4, by rw [e3]; exact mul_lt_mul_of_pos_left h4 hr⟩
  have hc : {π : ℝ | ∃ c ∈ D', ∃ q, nodeAt v' c = some q ∧ perimOf q = π ∧ perimOf p' < π}.encard =
      {π : ℝ | ∃ c ∈ D, ∃ q, nodeAt v c = some q ∧ perimOf q = π ∧ perimOf p < π}.encard := by
    rw [key]; exact (mul_right_injective₀ hr.ne').encard_image _
  constructor
  · rintro ⟨-, q, g1, g2⟩
    rw [e2] at g1; cases g1
    exact ⟨hd, p, e1, hc ▸ g2⟩
  · rintro ⟨-, q, g1, g2⟩
    rw [e1] at g1; cases g1
    exact ⟨hd', p', e2, hc.trans g2⟩

theorem Twins.ranked {f : ST1.Sphere → ST1.Sphere} {r : ℝ} (hr : 0 < r) {v v' : SurfaceInput} {D D' : Set S12.Address} (h : Twins f r v D v' D') (n : ℕ) (e : S12.Address) :
    ranked v' D' n e = f ⁻¹' ranked v D n e := by
  unfold P1996.ranked
  simp only [preimage_iUnion]
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨d', h1, h2⟩
    obtain ⟨d, g1, g2⟩ := h.2 d' h1.1
    exact ⟨d, (h.rank hr g1 h1.1 g2 n).1 h1, g2.1 e ▸ h2⟩
  · rintro ⟨d, h1, h2⟩
    obtain ⟨d', g1, g2⟩ := h.1 d h1.1
    exact ⟨d', (h.rank hr h1.1 g1 g2 n).2 h1, (g2.1 e).symm ▸ h2⟩

/-! Partners of passages and of remaining cells. -/
section Partners
variable {v v' : SurfaceInput} {W : Set ℂ}

theorem trunk_span (a : S12.Address) (s t : ℝ≥0) : trunk .marks v a s t ⊆ span v a s t := by
  refine (iInter₂_subset (1 : ℝ) one_pos).trans (closure_mono ?_)
  refine iUnion₂_subset fun i ⟨k, τ, c, h1, h2, h3, _⟩ => ?_
  exact subset_iUnion₂_of_subset (i) (⟨k, τ, h1, h2, h3⟩) subset_rfl

theorem kid_span {a : S12.Address} {i : ℕ} {k : Fin 2} {s t τ : ℝ≥0} (h : BornAt v a i k τ) (h1 : s < τ) (h2 : τ < t) : core .marks v (kid a i) ⊆ span v a s t :=
  fun _ hy => subset_closure (mem_iUnion₂.2 ⟨i, ⟨k, τ, h, h1, h2⟩, hy⟩)

theorem passage_partner (hP : (v,v') ∈ Passages .marks W) {l : Spot} (hl : IsSpan v l) (hin : span v l.1 l.2.1 l.2.2 ⊆ pt '' W) :
    ∃ l' : Spot, IsSpan v' l' ∧ l'.2.2 = l'.2.1 + (l.2.2 - l.2.1) ∧
      (∀ u r : ℝ≥0, r ≤ l.2.2 - l.2.1 → span v l.1 (l.2.1 + u) (l.2.1 + r) = span v' l'.1 (l'.2.1 + u) (l'.2.1 + r)) ∧
      (∀ d ∈ kidsIn v l, ∃ d' ∈ kidsIn v' l', SameChild .marks v d v' d') ∧ ∀ d' ∈ kidsIn v' l', ∃ d ∈ kidsIn v l, SameChild .marks v d v' d' := by
  obtain ⟨a, s, t⟩ := l
  obtain ⟨p, h1, h2, h3⟩ := hl
  dsimp only at h1 h2 h3 hin ⊢
  obtain ⟨a', s', q, q', e1, e2, -, -, -, e6, -, e8, -⟩ := hP a s t p h1 h2 h3 ((trunk_span a s t).trans hin)
  have hℓ : 0 < t - s := tsub_pos_of_lt h2
  have hst : s + (t - s) = t := add_tsub_cancel_of_le h2.le
  -- children in W, both directions
  have k1 (u : ℝ≥0) (k : Fin 2) (i : ℕ) (hu : 0 < u) (hu' : u < t - s) (hb : BornAt v a i k (s + u)) :
      ∃ i', BornAt v' a' i' k (s' + u) ∧ SameChild .marks v (kid a i) v' (kid a' i') := by
    obtain ⟨i', g1, g2⟩ := (e8 u k hu hu'.le).1 i hb
    exact ⟨i', g1, g2.2.1 ((kid_span hb (lt_add_of_pos_right s hu) (hst ▸ add_lt_add_right hu' s)).trans hin)⟩
  have k2 (u : ℝ≥0) (k : Fin 2) (i' : ℕ) (hu : 0 < u) (hu' : u < t - s) (hb : BornAt v' a' i' k (s' + u)) :
      ∃ i, BornAt v a i k (s + u) ∧ SameChild .marks v (kid a i) v' (kid a' i') := by
    obtain ⟨i, g1, g2⟩ := (e8 u k hu hu'.le).2 i' hb
    exact ⟨i, g1, g2.2.1 ((kid_span g1 (lt_add_of_pos_right s hu) (hst ▸ add_lt_add_right hu' s)).trans hin)⟩
  have dec {s τ r : ℝ≥0} (h1 : s < τ) (h2 : τ < s + r) : ∃ u, 0 < u ∧ u < r ∧ τ = s + u :=
    ⟨τ - s, tsub_pos_of_lt h1, by rwa [← add_lt_add_iff_left s, add_tsub_cancel_of_le h1.le], (add_tsub_cancel_of_le h1.le).symm⟩
  refine ⟨(a', s', s' + (t - s)), ⟨q', e2, lt_add_of_pos_right s' hℓ, e6⟩, rfl, fun u r hr => ?_, ?_, ?_⟩
  · unfold span
    congr 1
    refine Subset.antisymm (iUnion₂_subset ?_) (iUnion₂_subset ?_)
    · rintro i ⟨k, τ, g1, g2, g3⟩
      obtain ⟨y, y1, y2, rfl⟩ := dec ((le_self_add).trans_lt g2) g3
      obtain ⟨i', g4, g5⟩ := k1 y k i y1 (y2.trans_le hr) g1
      rw [SameChild.core_eq g5]
      exact subset_iUnion₂_of_subset i' ⟨k, _, g4, add_lt_add_right ((add_lt_add_iff_left s).1 g2) s', add_lt_add_right y2 s'⟩ subset_rfl
    · rintro i ⟨k, τ, g1, g2, g3⟩
      obtain ⟨y, y1, y2, rfl⟩ := dec ((le_self_add).trans_lt g2) g3
      obtain ⟨i', g4, g5⟩ := k2 y k i y1 (y2.trans_le hr) g1
      rw [← SameChild.core_eq g5]
      exact subset_iUnion₂_of_subset i' ⟨k, _, g4, add_lt_add_right ((add_lt_add_iff_left s').1 g2) s, add_lt_add_right y2 s⟩ subset_rfl
  · rintro _ ⟨i, k, τ, rfl, g1, g2, g3⟩
    obtain ⟨y, y1, y2, rfl⟩ := dec g2 (show τ < s + (t - s) from hst.symm ▸ g3)
    obtain ⟨i', g4, g5⟩ := k1 y k i y1 y2 g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right s' y1, add_lt_add_right y2 s'⟩, g5⟩
  · rintro _ ⟨i, k, τ, rfl, g1, g2, g3⟩
    obtain ⟨y, y1, y2, rfl⟩ := dec g2 g3
    obtain ⟨i', g4, g5⟩ := k2 y k i y1 y2 g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right s y1, hst ▸ add_lt_add_right y2 s⟩, g5⟩

theorem end_partner (hE : (v,v') ∈ Ends .marks W) {l : Spot} (hl : IsRest v l) (hr : HasRim v l.1) (hin : rest .marks v l.1 l.2.1 ⊆ pt '' W) :
    ∃ l' : Spot, IsRest v' l' ∧ rest .marks v l.1 l.2.1 = rest .marks v' l'.1 l'.2.1 ∧
      (∀ d ∈ kidsAfter v l, ∃ d' ∈ kidsAfter v' l', SameChild .marks v d v' d') ∧ ∀ d' ∈ kidsAfter v' l', ∃ d ∈ kidsAfter v l, SameChild .marks v d v' d' := by
  obtain ⟨p, h1, h2⟩ := hl
  obtain ⟨p₀, h3, h4⟩ := hr
  rw [h1] at h3; cases h3
  obtain ⟨a', s', q, q', e1, e2, -, -, -, e6, -, -, e9, e10⟩ := hE l.1 l.2.1 p h1 h2 h4 hin
  rw [h1] at e1; cases e1
  have dec {s τ : ℝ≥0} (h1 : s < τ) : ∃ u, 0 < u ∧ τ = s + u := ⟨τ - s, tsub_pos_of_lt h1, (add_tsub_cancel_of_le h1.le).symm⟩
  refine ⟨(a', s', 0), ⟨q', e2, ?_⟩, e9, ?_, ?_⟩
  · simpa using (e6 0).1 (by simpa using h2)
  · rintro _ ⟨i, k, τ, rfl, g1, g2⟩
    obtain ⟨y, y1, rfl⟩ := dec g2
    obtain ⟨i', g4, g5⟩ := (e10 y k y1).1 i g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right s' y1⟩, g5⟩
  · rintro _ ⟨i, k, τ, rfl, g1, g2⟩
    obtain ⟨y, y1, rfl⟩ := dec g2
    obtain ⟨i', g4, g5⟩ := (e10 y k y1).2 i g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right l.2.1 y1⟩, g5⟩
end Partners

end CriticalFK.P1996
