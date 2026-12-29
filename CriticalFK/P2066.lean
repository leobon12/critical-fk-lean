import CriticalFK.P2066Names
import CriticalFK.P2036Law
import CriticalFK.P1866Ends
import CriticalFK.P1995Plan

/-! P2066: `P1995.Gap1`, names in the tree. The bounds are read from the finite maps: the code of the caller of a mosaic address is a Borel function of the finite sample (`P1866.codeOf`) and is constant
from some size on, and the child of a jump is found by its perimeter, the limit of the sizes of the steps. So the sets E m are Borel, and no projection is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2066
open S08 I01 P1153 P1374
open P594 (perimOf)
open P2036 (nd)
open P1995 (Picks TreeName Below jumpOf)
open P1866 (codeOf)

/-! ## The size of a jump, read from the pieces -/

/-- Size of the first step of the piece number i. -/
def sizeAt (i : ℕ) (x : PalmSample) (l : List (MosaicPiece x)) : ℕ := (((l[i]?).bind (·.events.head?)).map fun e => stepSize e.step).getD 0

theorem sizeAt_measurable (c : FiniteChartCode) (i : ℕ) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => sizeAt i z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine P1302.pieces_reader c P (fun x l => sizeAt i x l) fun M t v w l => ?_
  unfold sizeAt
  rw [List.getElem?_map]
  cases l[i]? <;> rfl

theorem sizeAt_jump {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) {f : Bool} {ε : ℚ}
    (hj : jumpOf r = some (f, ε)) {k : ℕ} {e} (he : mosaicJump x r.address P ε f (m.2[i]?.getD 0) = some (k, e)) :
    sizeAt i x (finiteMosaicPieces x P h m) = stepSize e.step := by
  unfold sizeAt
  rw [P1159.piece_at hr]
  cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;>
    simp only [MosaicRequest.address] at he <;> simp [readMosaicPiece, MosaicRequest.address, he]

/-! ## The bound -/

section sample
variable {Ω : Type} [MeasurableSpace Ω]

/-- From some size on the address A is the caller number N of the tree. -/
def Coded (x : RawSurfaceData Ω) (ω : Ω) (A : S12.Address) (N : ℕ) : Prop := ∀ᶠ j in atTop, codeOf (x.primary.finite j ω) A = N

/-- The sizes of the jump number i approach the perimeter of the child a. -/
def Sized (x : RawSurfaceData Ω) (h i : ℕ) (z : Ω × MosaicMarks) (a : S12.Address) : Prop := ∀ ρ : ℚ, 0 < ρ → ∀ᶠ j in atTop,
  |(sizeAt i (x.primary.finite j z.1) (finiteMosaicPieces (x.primary.finite j z.1) (x.primary.scale j) h z.2) : ℝ) / x.primary.scale j -
    perimOf ((x.primary.limit z.1).tree a)| ≤ ρ

/-- What is read from the finite maps and the tree in place of `Below`. -/
def Bound (x : RawSurfaceData Ω) (h m : ℕ) (z : Ω × MosaicMarks) : Prop := ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r →
  (∀ n ≤ r.address.length, ∃ b : S12.Address, Encodable.encode b < m ∧ Coded x z.1 (r.address.take n) (Encodable.encode b)) ∧
  (jumpOf r ≠ none → ∃ (b : S12.Address) (k : ℕ), Encodable.encode (P873.child b k) < m ∧ Coded x z.1 r.address (Encodable.encode b) ∧ Sized x h i z (P873.child b k))

theorem Bound.mono {x : RawSurfaceData Ω} {h m m' : ℕ} {z : Ω × MosaicMarks} (H : Bound x h m z) (hm : m ≤ m') : Bound x h m' z := fun i r hr => by
  obtain ⟨h1, h2⟩ := H i r hr
  refine ⟨fun n hn => ?_, fun hj => ?_⟩
  · obtain ⟨b, h3, h4⟩ := h1 n hn; exact ⟨b, h3.trans_le hm, h4⟩
  · obtain ⟨b, k, h3, h4⟩ := h2 hj; exact ⟨b, k, h3.trans_le hm, h4⟩

theorem bound_measurable {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (c : FiniteChartCode) (m : ℕ) :
    MeasurableSet {z : Ω × MosaicMarks | Bound x c.key.requests m z} := by
  have hf := (P886.surface_borel κ x hx).1
  have ht : Measurable fun z : Ω × MosaicMarks => (x.primary.limit z.1).tree := (P1819.tree_measurable hx).comp measurable_fst
  have m1 : ∀ A N, Measurable fun z : Ω × MosaicMarks => Coded x z.1 A N := fun A N => P1819.ev_measurable fun j =>
    ((P1866.codeOf_measurable A).comp ((hf j).comp measurable_fst)).eq measurable_const
  have m2 : ∀ i a, Measurable fun z : Ω × MosaicMarks => Sized x c.key.requests i z a := fun i a => by
    refine Measurable.forall fun ρ => Measurable.imp measurable_const (P1819.ev_measurable fun j => ?_)
    have h1 : Measurable fun z : Ω × MosaicMarks =>
        (sizeAt i (x.primary.finite j z.1) (finiteMosaicPieces (x.primary.finite j z.1) (x.primary.scale j) c.key.requests z.2) : ℝ) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ((sizeAt_measurable c i (x.primary.scale j)).comp (((hf j).comp measurable_fst).prodMk measurable_snd))
    have h2 : Measurable fun z : Ω × MosaicMarks => perimOf ((x.primary.limit z.1).tree a) := P1311.start_measurable.comp ((measurable_pi_apply a).comp ht)
    exact measurableSet_setOfPred.1 (measurableSet_le ((h1.div_const _).sub h2).abs measurable_const)
  refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.forall fun r => Measurable.imp measurable_const (Measurable.and ?_ ?_))
  · exact Measurable.forall fun n => Measurable.imp measurable_const (Measurable.exists fun b => measurable_const.and (m1 _ _))
  · exact Measurable.imp measurable_const (Measurable.exists fun b => Measurable.exists fun k => measurable_const.and ((m1 _ _).and (m2 _ _)))

variable {x : RawSurfaceData Ω} {ω : Ω}

/-- **The names of one request**: addresses and jumps in the tree. -/
theorem request_names (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h) {i : ℕ} {r : MosaicRequest}
    (hr : (mosaicRequests h)[i]? = some r) :
    (∀ n, ∃ a, P873.Follows x.primary ω (r.address.take n) a ∧ TreeName (surfaceInput x ω) (r.address.take n) a) ∧
    ∀ f ε, jumpOf r = some (f, ε) → ∃ a k, P873.Follows x.primary ω r.address a ∧ TreeName (surfaceInput x ω) r.address a ∧
      Picks (surfaceInput x ω) a f ε (u.2[i]?.getD 0) k ∧ Sized x h i (ω, u) (P873.child a k) := by
  have g := S.sam.fine.base
  have hV := hl.at hr
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) r.address = some c := hV.mono fun j hj => by
    have h1 := hj.2.1
    by_contra hn
    have h2 : ∀ k, mosaicState (x.primary.finite j ω) r.address k = none := fun k => by
      by_contra h3
      exact hn (P1311.state_caller (Option.isSome_iff_ne_none.2 h3))
    cases r <;> simp only [readMosaicPiece, h2] at h1 <;> first | (simp at h1) | (split at h1 <;> simp at h1)
  refine ⟨fun n => names S _ (hc.mono fun j ⟨c, h⟩ => P964.take_some _ h n), fun f ε hj => ?_⟩
  obtain ⟨a, h1, h2⟩ := names S _ hc
  have hv := (facts_of S).tree.node a
  have ha : P1311.asks r = some (r.address, ε, f) := by
    cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;> rfl
  have hε : 0 < ε := P1311.Positive.asks hl.positive (List.mem_of_getElem? hr) ha
  have hs : ∀ᶠ j in atTop, ((jumpIndices (x.primary.finite j ω) a (x.primary.scale j) ε f)[u.2[i]?.getD 0]?).isSome := by
    filter_upwards [hV, h1] with j h3 h4
    have h5 := P1311.jump_piece ha h3
    unfold mosaicJump at h5
    rw [jumps_same h4] at h5
    by_contra h6
    rw [Option.not_isSome_iff_eq_none.1 h6] at h5
    exact absurd h5 (by simp)
  obtain ⟨I, τ, k, hI, hsel, hk, hp, hP⟩ := select S a hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) hs.frequently
  refine ⟨a, k, h1, h2, hP, fun ρ hρ => ?_⟩
  filter_upwards [h1, hsel, hk, hI.size g hv (show (0:ℝ) < ρ by exact_mod_cast hρ)] with j h3 h4 ⟨e, c, h5, _, _⟩ h6
  have h7 : mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (u.2[i]?.getD 0) = some (I j, e) := by
    unfold mosaicJump
    rw [jumps_same h3, trace_same h3, h4]
    simp [h5]
  rw [sizeAt_jump hr hj h7, hp]
  exact h6 e h5

/-- **Every good chart has a bound.** -/
theorem bound_exists (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h) : ∃ m, Bound x h m (ω, u) := by
  have key : ∀ i r, (mosaicRequests h)[i]? = some r → ∃ m : ℕ,
      (∀ n ≤ r.address.length, ∃ b : S12.Address, Encodable.encode b < m ∧ Coded x ω (r.address.take n) (Encodable.encode b)) ∧
      (jumpOf r ≠ none → ∃ (b : S12.Address) (k : ℕ), Encodable.encode (P873.child b k) < m ∧ Coded x ω r.address (Encodable.encode b) ∧
        Sized x h i (ω, u) (P873.child b k)) := fun i r hr => by
    obtain ⟨h1, h2⟩ := request_names S hl hr
    choose A hA _ using h1
    have code : ∀ {n a}, P873.Follows x.primary ω n a → Coded x ω n (Encodable.encode a) := fun hf => P1866.code_ev S.sam.fine.full hf
    let m₁ := (Finset.range (r.address.length + 1)).sup fun n => Encodable.encode (A n)
    have hm : ∀ n ≤ r.address.length, Encodable.encode (A n) ≤ m₁ := fun n hn =>
      Finset.le_sup (f := fun n => Encodable.encode (A n)) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    cases hj : jumpOf r with
    | none => exact ⟨m₁ + 1, fun n hn => ⟨A n, Nat.lt_succ_of_le (hm n hn), code (hA n)⟩, fun h => absurd rfl h⟩
    | some q =>
      obtain ⟨a, k, h3, -, -, h4⟩ := h2 q.1 q.2 hj
      exact ⟨m₁ + Encodable.encode (P873.child a k) + 1, fun n hn => ⟨A n, by have := hm n hn; omega, code (hA n)⟩, fun _ => ⟨a, k, by omega, code h3, h4⟩⟩
  choose! M hM using key
  refine ⟨(Finset.range (mosaicRequests h).length).sup fun i => M i ((mosaicRequests h)[i]?.getD (.fresh [])), fun i r hr => ?_⟩
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have h1 : M i r ≤ (Finset.range (mosaicRequests h).length).sup fun i => M i ((mosaicRequests h)[i]?.getD (.fresh [])) := by
    have := Finset.le_sup (f := fun i => M i ((mosaicRequests h)[i]?.getD (.fresh []))) (Finset.mem_range.2 hi)
    simpa only [hr, Option.getD_some] using this
  obtain ⟨h2, h3⟩ := hM i r hr
  exact ⟨fun n hn => (h2 n hn).imp fun b hb => ⟨hb.1.trans_le h1, hb.2⟩, fun hj => by
    obtain ⟨b, k, h4, h5⟩ := h3 hj; exact ⟨b, k, h4.trans_le h1, h5⟩⟩

/-- **The bound is right.** -/
theorem below_of (S : P1860.Fit x ω) {h m : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h) (hB : Bound x h m (ω, u)) :
    Below m (surfaceInput x ω) (mosaicRequests h) u := by
  have code : ∀ {n a b}, P873.Follows x.primary ω n a → Coded x ω n (Encodable.encode b) → a = b := fun {n a b} hf hb => by
    obtain ⟨j, h1, h2⟩ := ((P1866.code_ev S.sam.fine.full hf).and hb).exists
    exact Encodable.encode_injective (h1.symm.trans h2)
  intro i r hr
  obtain ⟨h1, h2⟩ := request_names S hl hr
  obtain ⟨h3, h4⟩ := hB i r hr
  refine ⟨fun n hn => ?_, fun f ε hj => ?_⟩
  · obtain ⟨a, h5, h6⟩ := h1 n
    obtain ⟨b, h7, h8⟩ := h3 n hn
    exact ⟨a, h6, code h5 h8 ▸ h7⟩
  · obtain ⟨a, k, h5, h6, h7, h8⟩ := h2 f ε hj
    obtain ⟨b, k', h9, h10, h11⟩ := h4 (by rw [hj]; simp)
    obtain rfl := code h5 h10
    have e : perimOf ((x.primary.limit ω).tree (P873.child a k)) = perimOf ((x.primary.limit ω).tree (P873.child a k')) := by
      refine eq_of_forall_dist_le fun ρ hρ => ?_
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (half_pos hρ)
      have q3 : 0 < q := by exact_mod_cast q1
      obtain ⟨j, w1, w2⟩ := ((h8 q q3).and (h11 q q3)).exists
      dsimp only at w1 w2
      rw [Real.dist_eq]
      rw [abs_sub_comm] at w1
      exact (abs_sub_le _ _ _).trans (by linarith)
    have hanti : StrictAnti fun k => perimOf ((x.primary.limit ω).tree (P873.child a k)) :=
      strictAnti_nat_of_succ_lt ((facts_of S).tree.anti a)
    obtain rfl := hanti.injective e
    exact ⟨a, k, h6, h7, by rw [kid_child]; exact h9⟩

end sample

/-- **Names in the tree.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1995.Gap1 := by
  intro κ Ω _ _ x T F L hb _ c G hG hg
  have hx := hb.1
  have sf := P599.marks_sfinite
  have fit : ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, P1860.Fit x p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((P1860.fit_ae h1 h3 hx).mono fun _ h => h.1)
  have legal : ∀ p ∈ G, P1311.Legal x.primary p.1 p.2 c.key.requests := fun p hp => by
    obtain ⟨bound, h⟩ := hg p hp
    exact Eventually.mono h fun j hj => hj.2.1.2.1
  refine ⟨fun m => G ∩ {p | Bound x c.key.requests m p}, fun m => ⟨hG.inter (bound_measurable hx c m), inter_subset_left⟩, ?_, fun m => ?_⟩
  · filter_upwards [fit] with p S hp
    obtain ⟨m, hm⟩ := bound_exists S (legal p hp)
    exact ⟨m, hp, hm⟩
  · filter_upwards [fit] with p S hp
    exact below_of S (legal p hp.1) hp.2

end CriticalFK.P2066
#print axioms CriticalFK.P2066.Gap1_of
