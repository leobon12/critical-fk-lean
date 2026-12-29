import CriticalFK.P865Rows

/-! P865: the properties of ONE realization which the convergence pieces of the plan deliver, and
`Names` from them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

/-- `Chains`, for a list of requests. -/
def ChainsQ (q : MosaicRequests) : Prop := ∀ n, Occurs q n → ∃ S J, Served q n S J

/-- The request `i` works on the caller `n`. -/
def Works (q : MosaicRequests) (n : S12.Address) (i : ℕ) (r : MosaicRequest) : Prop :=
  q[i]? = some r ∧ r.address = n ∧ (r.isSweep = true ∨ r.isJump = true ∨ ∃ t, r = .terminal n t)

/-- First (`false`) or last (`true`) step of a piece, read from the list of pieces. -/
def edgeOf {x : PalmSample} (ps : List (MosaicPiece x)) (u : ℕ × Bool) : ℕ :=
  (ps[u.1]?.map fun p => if u.2 then p.last else p.first).getD 0

/-- Pairs of ends of pieces of one caller. -/
def edges (q : MosaicRequests) : Finset ((ℕ × Bool) × (ℕ × Bool)) :=
  (((Finset.range q.length) ×ˢ Finset.univ) ×ˢ ((Finset.range q.length) ×ˢ Finset.univ)).filter
    fun w => ∃ n r r', Works q n w.1.1 r ∧ Works q n w.2.1 r'

/-- No holes: every caller ends in a terminal; every piece begins at step 0 or where another piece of
the same caller ends; jumps are neither at step 0 nor next to each other. -/
def Tight (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Prop :=
  let e := edgeOf (finiteMosaicPieces x P h m)
  ∀ n, Occurs (mosaicRequests h) n →
    (∃ (i : ℕ) (t : MosaicTime), (mosaicRequests h)[i]? = some (MosaicRequest.terminal n t)) ∧
    ∀ i r, Works (mosaicRequests h) n i r →
      (e (i, false) = 0 ∨ ∃ k r', Works (mosaicRequests h) n k r' ∧ (∀ t, r' ≠ .terminal n t) ∧ e (k, true) = e (i, false)) ∧
      (r.isJump = true → 0 < e (i, false) ∧
        ∀ k r', Works (mosaicRequests h) n k r' → r'.isJump = true → e (k, true) ≠ e (i, false))

/-- Which ends coincide. -/
def Pattern (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (R : Finset ((ℕ × Bool) × (ℕ × Bool))) : Prop :=
  ∀ w ∈ edges (mosaicRequests h), edgeOf (finiteMosaicPieces x P h m) w.1 = edgeOf (finiteMosaicPieces x P h m) w.2 ↔ w ∈ R

/-- Under every designated jump the detached disk carries requests. -/
def FilledAt (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → r.isJump = true →
    ∃ (s : ℕ) (d : _) (e : PeelEvent (ST1.representative x.2.1.1.1)), Occurs q (child r.address s) ∧
      mosaicCaller x (child r.address s) = some d ∧ (mosaicTrace x r.address)[firstAt x P m q i]? = some e ∧
      d.disk = e.child

def Filled (c : FiniteChartCode) : Prop := ∃ x P m, c.Realized x P m ∧ FilledAt x P (reqs c) m

/-- Kind of a child, read from its number. -/
def OfKind (f : Bool) (s : ℕ) : Prop := ∃ κ ρ, Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, ρ)

/-- All bridge children of `n` are named with the cutoff `κ n`. -/
def OneCut (κ : S12.Address → ℚ) (q : MosaicRequests) : Prop :=
  ∀ n s, Occurs q (child n s) → OfKind false s → ∃ ρ, s = kid false (κ n) ρ

/-- A change of names: roots and ring children are kept, bridge children get the cutoff `κ` of the new parent. -/
def Renaming (q : MosaicRequests) (φ : S12.Address → S12.Address) (κ : S12.Address → ℚ) : Prop :=
  φ [] = [] ∧ φ [0] = [0] ∧ InjOn φ {a | Occurs q a} ∧
  ∀ n s, Occurs q (child n s) → ∃ s', φ (child n s) = child (φ n) s' ∧
    (OfKind true s ∧ s' = s ∨ OfKind false s ∧ ∃ ρ, s' = kid false (κ (φ n)) ρ)

theorem kid_decode (f : Bool) (κ : ℚ) (ρ : ℕ) : Encodable.decode (α := Bool × ℚ × ℕ) (kid f κ ρ) = some (f, κ, ρ) :=
  Encodable.encodek _

/-- **`Names`** from one good realization. -/
theorem names_of {c : FiniteChartCode} (hC : Chains c) {κ : S12.Address → ℚ} (hO : OneCut κ (reqs c)) (hF : Filled c) :
    Names c := by
  obtain ⟨x, P, m, hR, hF⟩ := hF
  have A : Adm x P (reqs c) m := adm_of hR.1
  intro n S J hS
  obtain ⟨i0, t0, hi0, hch⟩ := id hS
  obtain ⟨finj, -, hnd, -⟩ := first_inj A.toFine hch
  have hJ := (chain_ledger A.toFine hch).2.2.2.2.1
  set B := J.filter fun i => ((reqs c)[i]?.map isBridge).getD false with hB
  -- the child of a designated bridge
  have pick : ∀ j ∈ B, ∃ ρ, ∃ (d : _) (e : PeelEvent (ST1.representative x.2.1.1.1)),
      Occurs (reqs c) (child n (kid false (κ n) ρ)) ∧
      mosaicCaller x (child n (kid false (κ n) ρ)) = some d ∧
      (mosaicTrace x n)[firstAt x P m (reqs c) j]? = some e ∧ d.disk = e.child := by
    intro j hj
    obtain ⟨hj, hb⟩ := List.mem_filter.mp hj
    obtain ⟨r, hr, hju, ha⟩ := hJ j hj
    subst ha
    simp only [hr, Option.map_some, Option.getD_some] at hb
    obtain ⟨s, d, e, h1, h2, h3, h4⟩ := hF j r hr hju
    obtain ⟨f, κ', ρ', l, e', k0, -, k2, k3, k4⟩ := child_data h2
    have hf : f = false := by
      rcases jump_kind A hr hju rfl h3 with ⟨⟨a, k, hs⟩, -⟩ | ⟨-, h, -⟩
      · -- both events detach the same disk, hence the steps agree
        obtain ⟨c', hc', -⟩ := under_some (.single ⟨s, rfl⟩) h2
        obtain ⟨i1, t1, hi1, -⟩ := (hC _ h1).choose_spec.choose_spec
        obtain ⟨d', hd', hne, hsub⟩ := A.darts hi1
        obtain ⟨y, hy⟩ := hne.mono hsub
        obtain rfl := Option.some.inj (h2.symm.trans hd')
        have y1 := child_at hc' h3 (by rw [nameDarts_eq h2, h4] at hy; exact hy)
        have y2 := child_at hc' k2 (by rw [nameDarts_eq h2, k3] at hy; exact hy)
        have hl : l = firstAt x P m (reqs c) j := by
          by_contra hne
          exact Set.disjoint_left.mp (at_disj hc' hne) y2 y1
        subst hl
        obtain rfl := Option.some.inj (h3.symm.trans k2)
        rw [hs] at k4; exact k4
      · rw [h] at hb; cases hb
    subst hf
    obtain ⟨ρ, rfl⟩ := hO _ s h1 ⟨_, _, k0⟩
    exact ⟨ρ, d, e, h1, h2, h3, h4⟩
  choose! g hg using pick
  refine ⟨κ n, B.map g, ?_, by rw [List.length_map], fun s => ⟨?_, ?_⟩⟩
  · refine List.Nodup.map_on (fun j hj j' hj' he => ?_) (hnd.filter _)
    obtain ⟨d, e, h1, h2, h3, h4⟩ := hg j hj
    obtain ⟨d', e', h1', h2', h3', h4'⟩ := hg j' hj'
    rw [← he] at h2'
    obtain rfl := Option.some.inj (h2.symm.trans h2')
    obtain ⟨c', hc', -⟩ := under_some (.single ⟨_, rfl⟩) h2
    obtain ⟨i1, t1, hi1, -⟩ := (hC _ h1).choose_spec.choose_spec
    obtain ⟨d', hd', hne, hsub⟩ := A.darts hi1
    obtain ⟨y, hy⟩ := hne.mono hsub
    refine finj (List.mem_filter.mp hj).1 (List.mem_filter.mp hj').1 ?_
    by_contra hne
    exact Set.disjoint_left.mp (at_disj hc' hne) (child_at hc' h3 (by rw [nameDarts_eq h2, h4] at hy; exact hy))
      (child_at hc' h3' (by rw [nameDarts_eq h2, h4'] at hy; exact hy))
  · rintro ⟨hk, hocc⟩
    obtain ⟨i1, t1, hi1, -⟩ := (hC _ hocc).choose_spec.choose_spec
    obtain ⟨d, hd, -⟩ := A.darts hi1
    obtain ⟨f, κ', ρ', l, e, k0, -, k2, k3, k4⟩ := child_data hd
    obtain ⟨c', hc', -⟩ := under_some (.single ⟨_, rfl⟩) hd
    obtain ⟨j, hj, hjl⟩ := birth_step A hi1 hS (l := l) (by rw [nameDarts_eq hd, k3]; exact child_at hc' k2)
    subst hjl
    obtain ⟨r, hr, hju, ha⟩ := hJ j hj
    have hjB : j ∈ B := by
      refine List.mem_filter.mpr ⟨hj, ?_⟩
      rcases jump_kind A hr hju ha k2 with ⟨-, h, -⟩ | ⟨⟨a, b, hs⟩, -⟩
      · simp [hr, h]
      · rw [hs] at k4
        obtain ⟨_, _, h⟩ := hk
        rw [k0] at h
        subst k4
        simp at h
    obtain ⟨d', e', h1', h2', h3', h4'⟩ := hg j hjB
    obtain rfl := Option.some.inj (k2.symm.trans h3')
    exact ⟨g j, List.mem_map.mpr ⟨j, hjB, rfl⟩,
      child_inj (A.unique _ _ hocc h1' _ _ hd h2' (by rw [k3, h4']))⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨-, -, h1, -⟩ := hg j hj
    exact ⟨⟨_, _, kid_decode _ _ _⟩, h1⟩

end CriticalFK.P865
