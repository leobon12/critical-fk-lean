import CriticalFK.P1742Trace
import CriticalFK.P1742Same
import CriticalFK.P1742Compare
import CriticalFK.P1257Blue
import CriticalFK.P506Joined

/-! P1742: two trunks of one code pass the corresponding tips at the same times; between two tips they stay
on at most four flags of the disk. So a comparison of distances at the tips is one at all points. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open I01 S19 P490 P1285 P1257 P1257.Red

/-! ### The states -/

theorem getD_same {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {a : α} {b : β} (hab : R a b) (i : ℕ) : R (l[i]?.getD a) (l'[i]?.getD b) := by
  induction h generalizing i with
  | nil => simpa using hab
  | cons h _ ih => cases i with
    | zero => simpa using h
    | succ i => simpa using ih i

section
variable {n : ℕ+} {M : ST1.Decorated n}

theorem retained_blue {c : F14.DiskCode} {T U : EmbeddedDisk M} (h : retainedEmbedding c T = some U) :
    U.blue = T.blue := by
  unfold retainedEmbedding at h
  cases hq : embeddedSplit c T with
  | none => rw [hq] at h; cases h
  | some q =>
    have hs : IsEmbeddedSplit c T q.1 q.2 := by
      unfold embeddedSplit at hq
      split_ifs at hq with hh
      cases hq; exact hh.choose_spec
    rw [hq] at h
    cases c with
    | point => cases h
    | bridge a b =>
      obtain ⟨-, -, -, -, -, -, D₀, hr, e, -, -, -, b1, b2, -⟩ := hs
      cases Option.some.inj h
      split_ifs
      · exact b2
      · exact hr.2.2.1.trans b1
    | ring _ s r a b =>
      obtain ⟨-, -, -, -, -, -, E₀, hr, -, -, -, e, -, -, -, -, b2, -⟩ := hs
      cases Option.some.inj h
      exact hr.2.2.1.trans b2

theorem segment_blue (p fuel : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M) :
    ∀ U ∈ embeddedSegment p fuel c T, U.blue = T.blue := by
  induction fuel generalizing c T with
  | zero => intro U hU; rw [List.mem_singleton.1 hU]
  | succ fuel ih =>
    intro U hU
    unfold embeddedSegment at hU
    split_ifs at hU
    · cases hr : retainedEmbedding c T with
      | none => rw [hr] at hU; rw [List.mem_singleton.1 hU]
      | some V =>
        rw [hr] at hU
        rcases List.mem_cons.1 hU with rfl | hU
        · rfl
        · exact (ih _ _ U hU).trans (retained_blue hr)
    · rw [List.mem_singleton.1 hU]
end

/-! ### Flags at the points of a trunk -/
section
variable {n : ℕ} (s : ST1.Sample (ST4.size n))

theorem on_exists (w) : ∃ t, On s t (pl s w) := by
  obtain ⟨⟨t, q⟩, rfl⟩ := Quotient.exists_rep w
  exact ⟨t, q, rfl⟩

theorem tipFlag_on (w) : On s (P1740.tipFlag s (pl s w)) (pl s w) := by
  obtain ⟨t, ht⟩ := on_exists s w
  have h : ∃ j, j < 4*(n+1) ∧ pl s w ∈ range (fun q : ST1.Triangle =>
      ST4.uniformization (ST1.representative s.1).1 s.2
        (ST1.flagInclusion (ST1.representative s.1).1.val (numberedFlag n j) q)) := by
    obtain ⟨j, hj, he⟩ := P1740.numberedFlag_surj n t
    exact ⟨j, hj, by rw [he]; exact ht⟩
  have := Nat.find_spec h
  unfold P1740.tipFlag Coloured.leastFlag
  rw [dite_eq_left h]
  exact this.2

theorem Hop.right {K : Set ST1.Sphere} {k x y} (g : Hop s K k x y) : y ∈ K := by
  induction g with
  | refl x hx => exact hx
  | step _ _ _ _ _ _ _ _ _ ih => exact ih

variable {s} {z : EmbeddedCode (ST1.representative s.1)}

abbrev steps (z : EmbeddedCode (ST1.representative s.1)) : ℕ := (balancedSegment z.1).word.length
abbrev piece (z : EmbeddedCode (ST1.representative s.1)) (r : ℝ) : ℕ := min ⌊r⌋₊ (steps z - 1)
abbrev at_ (s : ST1.Sample (ST4.size n)) (z : EmbeddedCode (ST1.representative s.1)) (r : ℝ) : ST1.Sphere :=
  originalTrunkPoint s z (r / F14.segmentBudget z.1.perimeter)

/-- A pseudometric on the flags, small for flags with a common point of the disk. -/
structure Metric (s : ST1.Sample (ST4.size n)) (K : Set (ST1.FlagSphere (ST1.representative s.1).1.val))
    (δ : ST1.Flag (ST4.size n) → ST1.Flag (ST4.size n) → ℝ) (c : ℝ) : Prop where
  pos : 0 ≤ c
  symm : ∀ a b, δ a b = δ b a
  tri : ∀ a b d, δ a d ≤ δ a b + δ b d
  near : ∀ t u q q', pt (ST1.representative s.1) t q = pt (ST1.representative s.1) u q' →
    pt (ST1.representative s.1) t q ∈ K → δ t u ≤ c

theorem near (hg : P1253.Good z) (hp : 0 < z.1.perimeter)
    {δ : ST1.Flag (ST4.size n) → ST1.Flag (ST4.size n) → ℝ} {c : ℝ} (hδ : Metric s z.2.cell δ c)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) (steps z)) {k : ℕ} (hk : k = piece z r ∨ k = piece z r + 1) {u}
    (hu : On s u (tipAt s z k)) : δ (P1740.tipFlag s (at_ s z r)) u ≤ 5 * c := by
  obtain ⟨-, -, -, h⟩ := trunk_at s z hg hp
  obtain ⟨⟨k1, hk1, g1⟩, k2, hk2, g2⟩ := h r hr
  have hx := g1.right
  have on : On s (P1740.tipFlag s (at_ s z r)) (at_ s z r) := by
    obtain ⟨w, -, hw⟩ := hx
    change _ = at_ s z r at hw
    rw [← hw]; exact tipFlag_on s w
  have hn : ∀ x ∈ pl s '' z.2.cell, ∀ t u, On s t x → On s u x → δ t u ≤ c := by
    rintro _ ⟨w, hw, rfl⟩ t u ⟨q, hq⟩ ⟨q', hq'⟩
    have e1 := P266.uniformization_injective _ _ hq
    have e2 := P266.uniformization_injective _ _ hq'
    exact hδ.near t u q q' (e1.trans e2.symm) (e1 ▸ hw)
  rcases hk with rfl | rfl
  · exact g1.symm.bound4 hδ.pos hδ.tri hn hk1 on hu
  · exact g2.bound4 hδ.pos hδ.tri hn hk2 on hu

theorem unit_near (hg : P1253.Good z) (hp : 0 < z.1.perimeter)
    {δ : ST1.Flag (ST4.size n) → ST1.Flag (ST4.size n) → ℝ} {c : ℝ} (hδ : Metric s z.2.cell δ c)
    {r r' : ℝ} (hr : r ∈ Icc (0:ℝ) (steps z)) (hr' : r' ∈ Icc (0:ℝ) (steps z)) (h : |r-r'| ≤ 1) :
    δ (P1740.tipFlag s (at_ s z r)) (P1740.tipFlag s (at_ s z r')) ≤ 10 * c := by
  have key : ∃ k, (k = piece z r ∨ k = piece z r + 1) ∧ (k = piece z r' ∨ k = piece z r' + 1) := by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have f1 : ⌊r⌋₊ ≤ ⌊r'⌋₊ + 1 := by
      rw [← Nat.floor_add_one hr'.1]; exact Nat.floor_mono (by linarith)
    have f2 : ⌊r'⌋₊ ≤ ⌊r⌋₊ + 1 := by
      rw [← Nat.floor_add_one hr.1]; exact Nat.floor_mono (by linarith)
    by_cases h : piece z r ≤ piece z r'
    · exact ⟨piece z r', by simp only [piece] at h ⊢; omega, .inl rfl⟩
    · exact ⟨piece z r, .inl rfl, by simp only [piece] at h ⊢; omega⟩
  obtain ⟨k, k1, k2⟩ := key
  obtain ⟨u, hu⟩ := on_exists s ((states z)[k]?.getD z.2).tip
  have a1 := near hg hp hδ hr k1 hu
  have a2 := near hg hp hδ hr' k2 hu
  have a3 := hδ.tri (P1740.tipFlag s (at_ s z r)) u (P1740.tipFlag s (at_ s z r'))
  rw [hδ.symm u] at a3; linarith

/-- Two trunks of one code: from the tips to all points. -/
theorem compare {m : ℕ} {s' : ST1.Sample (ST4.size m)} {z' : EmbeddedCode (ST1.representative s'.1)}
    (hg : P1253.Good z) (hg' : P1253.Good z') (hp : 0 < z.1.perimeter) (hz : z'.1 = z.1)
    {δ δ' c c'} (hδ : Metric s z.2.cell δ c) (hδ' : Metric s' z'.2.cell δ' c')
    (h : ∀ i j, ∃ t u t' u', On s t (tipAt s z i) ∧ On s u (tipAt s z j) ∧ On s' t' (tipAt s' z' i) ∧
      On s' u' (tipAt s' z' j) ∧ δ t u ≤ δ' t' u')
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) (steps z)) (hb : b ∈ Icc (0:ℝ) (steps z)) :
    δ (P1740.tipFlag s (at_ s z a)) (P1740.tipFlag s (at_ s z b)) ≤
      δ' (P1740.tipFlag s' (at_ s' z' a)) (P1740.tipFlag s' (at_ s' z' b)) + (10 * c + 10 * c') := by
  have hs : steps z' = steps z := by unfold steps; rw [hz]
  obtain ⟨t, u, t', u', h1, h2, h3, h4, h5⟩ := h (piece z a) (piece z b)
  have hp' : 0 < z'.1.perimeter := hz ▸ hp
  have a1 := near hg hp hδ ha (.inl rfl) h1
  have a2 := near hg hp hδ hb (.inl rfl) h2
  have a3 := near hg' hp' hδ' (hs ▸ ha) (.inl (by simp only [piece, hs])) h3
  have a4 := near hg' hp' hδ' (hs ▸ hb) (.inl (by simp only [piece, hs])) h4
  have b1 := hδ.tri (P1740.tipFlag s (at_ s z a)) t (P1740.tipFlag s (at_ s z b))
  have b2 := hδ.tri t u (P1740.tipFlag s (at_ s z b))
  have b3 := hδ'.tri t' (P1740.tipFlag s' (at_ s' z' a)) u'
  have b4 := hδ'.tri (P1740.tipFlag s' (at_ s' z' a)) (P1740.tipFlag s' (at_ s' z' b)) u'
  rw [hδ.symm u] at b2
  rw [hδ'.symm t' (P1740.tipFlag s' (at_ s' z' a))] at b3
  linarith

theorem siteDistance_flags (x y : ST1.Sphere) : siteDistance s (blueRepresentative s x) (blueRepresentative s y) =
    dartDist (ST1.representative s.1) (P1740.tipFlag s x).1 (P1740.tipFlag s y).1 := by
  unfold siteDistance; rw [P1740.blue_origin, P1740.blue_origin]; rfl
end
end CriticalFK.P1742
