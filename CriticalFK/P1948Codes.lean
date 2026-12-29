import CriticalFK.P1948Defs
import CriticalFK.P1948Rule
import CriticalFK.P705Moved

/-! P1948: the rule which reads the codes. What the content says about places: `Roomy` (a set lies well inside the disk) and `Held` (the true cell
of a caller lies in a union of balls). `ruleOf q` lists for the spatial test q the codes with sound places and the right loop ends, and for each of
them the 0/1 coordinates of the payload which must vanish. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open I01 P1768 P1586

/-! ### Places read from the content -/

/-- A neighbourhood of the closure of A lies in the true cell of the caller a. -/
def Room (v : SurfaceInput) (a : S12.Address) (A : Set ST1.Sphere) : Prop := closure A ⊆ interior (P598.core .marks v a)

/-- `Room`, read from the content. -/
def Roomy (c : Content) (A : Set ST1.Sphere) : Prop :=
  ∃ i, closure A ⊆ ballUnion i ∧ ∀ n, (ballUnion n).Nonempty → ballUnion n ⊆ ballUnion i → c.2 [] n = true

/-- The true cell at address e below the disk lies in the closed place u, read from the content. -/
def Held (c : Content) (e : S12.Address) (u : ℕ) : Prop := ∀ n, Disjoint (ballUnion n) (closure (ballUnion u)) → c.2 e n = false

theorem room_iff (v : SurfaceInput) (a : S12.Address) (A : Set ST1.Sphere) : Roomy (turned (content v a)) A ↔ Room v a A := by
  have e n : (turned (content v a)).2 [] n = decide (P598.core .marks v a ∩ ballUnion n).Nonempty := by
    change coreCode v (P598.below' a []) n = _
    rw [P1587.below_nil]; rfl
  constructor
  · rintro ⟨i, h1, h2⟩
    refine h1.trans (interior_maximal (fun z hz => ?_) (P591.ballUnion_open i))
    refine (mem_of_code (core_closed .marks v a) z).2 fun j hj => ?_
    obtain ⟨n, h3, h4⟩ := P591.exists_ballUnion (isCompact_singleton (x := z))
      ((P591.ballUnion_open i).inter (P591.ballUnion_open j)) (singleton_subset_iff.2 ⟨hz, hj⟩)
    have h5 := h2 n ⟨z, h3 rfl⟩ (h4.trans inter_subset_left)
    rw [e, decide_eq_true_eq] at h5
    exact h5.mono (inter_subset_inter_right _ (h4.trans inter_subset_right))
  · intro h
    obtain ⟨i, h1, h2⟩ := P591.exists_ballUnion isClosed_closure.isCompact isOpen_interior h
    refine ⟨i, h1, fun n hn hi => ?_⟩
    rw [e, decide_eq_true_eq]
    obtain ⟨z, hz⟩ := hn
    exact ⟨z, interior_subset (h2 (hi hz)), hz⟩

theorem held_iff (v : SurfaceInput) (a e : S12.Address) (u : ℕ) :
    Held (turned (content v a)) e u ↔ P598.core .marks v (P598.below' a e) ⊆ closure (ballUnion u) := by
  have h0 n : (turned (content v a)).2 e n = decide (P598.core .marks v (P598.below' a e) ∩ ballUnion n).Nonempty := rfl
  constructor
  · intro h z hz
    by_contra hn
    obtain ⟨n, h3, h4⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) isClosed_closure.isOpen_compl (singleton_subset_iff.2 hn)
    have h5 := h n (disjoint_left.2 fun w hw => h4 hw)
    rw [h0, decide_eq_false_iff_not] at h5
    exact h5 ⟨z, hz, h3 rfl⟩
  · intro h n hn
    rw [h0, decide_eq_false_iff_not]
    rintro ⟨z, hz, hz'⟩
    exact disjoint_left.1 hn hz' (h hz)

theorem place_measurable (e : S12.Address) (n : ℕ) : Measurable fun c : Content => c.2 e n :=
  (measurable_pi_apply n).comp ((measurable_pi_apply e).comp measurable_snd)

theorem roomy_measurable (A : Set ST1.Sphere) : MeasurableSet {c : Content | Roomy c A} := by
  have : {c : Content | Roomy c A} = ⋃ i, ⋃ (_ : closure A ⊆ ballUnion i), ⋂ n, ⋂ (_ : (ballUnion n).Nonempty),
      ⋂ (_ : ballUnion n ⊆ ballUnion i), {c : Content | c.2 [] n = true} := by
    ext c; simp [Roomy]
  rw [this]
  exact .iUnion fun i => .iUnion fun _ => .iInter fun n => .iInter fun _ => .iInter fun _ =>
    place_measurable [] n (measurableSet_singleton true)

theorem held_measurable (e : S12.Address) (u : ℕ) : MeasurableSet {c : Content | Held c e u} := by
  have : {c : Content | Held c e u} = ⋂ n, ⋂ (_ : Disjoint (ballUnion n) (closure (ballUnion u))), {c : Content | c.2 e n = false} := by
    ext c; simp [Held]
  rw [this]
  exact .iInter fun n => .iInter fun _ => place_measurable e n (measurableSet_singleton false)

/-! ### The rule -/

/-- The inner place lies in the outer one, and the outer place has diameter less than 1/(k+1). -/
def Sound (C : Code) (k : ℕ) : Prop :=
  ∀ w ∈ C.1, closure (ballUnion w.2.1) ⊆ ballUnion w.2.2 ∧ ∀ y ∈ ballUnion w.2.2, ∀ y' ∈ ballUnion w.2.2, dist y y' < P705.slack k

/-- The code allows an end outside of the disk exactly where the region of the end does not lie well inside. -/
def EndsRight (R : Set ST1.Sphere → Prop) (q k : ℕ) (C : Code) : Prop :=
  ∀ m A, (tests q k).loops[m]? = some A → (2*m ∈ C.2 ↔ ¬ R A.1) ∧ (2*m+1 ∈ C.2 ↔ ¬ R A.2)

/-- Code, buffer and colour number m. -/
def named (m : ℕ) : Code × ℕ × Bool := (Encodable.decode (α := Code × ℕ × Bool) m).getD (([],[]),0,false)

theorem named_encode (p : Code × ℕ × Bool) : named (Encodable.encode p) = p := by simp [named]

/-- What the content must say about code m for the buffer k. -/
def Fit (q m k : ℕ) (c : Bool × Content) : Prop :=
  (named m).2.1 = k ∧ (named m).2.2 = c.1 ∧ Sound (named m).1 k ∧ Roomy c.2 (tests q k).confinement ∧ EndsRight (Roomy c.2) q k (named m).1

/-- Coordinate of the payload which tells whether the code leaves a flag uncovered. -/
def coverBit (C : Code) : ℕ := Encodable.encode (α := Query) (.inr (.inl C))

/-- Coordinate which tells whether n is a member of the piece w. -/
def memberBit (w : Piece) (n : ℕ) : ℕ := Encodable.encode (α := Query) (.inl (w,n))

/-- Coordinate of the cost with label l of code m, the extremal length if e. -/
def costBit (q l : ℕ) (e : Bool) (m : ℕ) : ℕ :=
  Encodable.encode (α := Query) (.inr (.inr (((named m).1,q,(named m).2.1),(named m).2.2,l,e)))

/-- The coordinates of code m which are asked for, by number: 0 is the covering, n+1 speaks about child s of piece i, n = (i,s). -/
def bitOf (m : ℕ) : ℕ → ℕ
  | 0 => coverBit (named m).1
  | n+1 => match (named m).1.1[n.unpair.1]? with
    | none => coverBit (named m).1
    | some w => memberBit w.1 n.unpair.2

/-- If the coordinate is 1, the content must lie here. -/
def okOf (m : ℕ) : ℕ → Set (Bool × Content)
  | 0 => ∅
  | n+1 => match (named m).1.1[n.unpair.1]? with
    | none => univ
    | some w => {c | Held c.2 (memberAddress w.1 n.unpair.2) w.2.1}

theorem fit_measurable (q m k : ℕ) : MeasurableSet {c | Fit q m k c} := by
  have hr (A : Set ST1.Sphere) : MeasurableSet {c : Bool × Content | Roomy c.2 A} := measurable_snd (roomy_measurable A)
  have h1 : MeasurableSet {c : Bool × Content | EndsRight (Roomy c.2) q k (named m).1} := by
    have : {c : Bool × Content | EndsRight (Roomy c.2) q k (named m).1} = ⋂ n, ⋂ A ∈ {A | (tests q k).loops[n]? = some A},
        ({c | 2*n ∈ (named m).1.2 ↔ ¬ Roomy c.2 A.1} ∩ {c | 2*n+1 ∈ (named m).1.2 ↔ ¬ Roomy c.2 A.2}) := by
      ext c
      simp only [EndsRight, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    rw [this]
    refine .iInter fun n => .biInter (Set.Subsingleton.countable fun A hA B hB => Option.some.inj (hA.symm.trans hB)) fun A _ => ?_
    exact ((MeasurableSet.const _).iff (hr _).compl).inter ((MeasurableSet.const _).iff (hr _).compl)
  have h2 : MeasurableSet {c : Bool × Content | (named m).2.2 = c.1} := measurable_fst (measurableSet_eq_fun measurable_const measurable_id)
  exact (MeasurableSet.const _).inter (h2.inter ((MeasurableSet.const _).inter ((hr _).inter h1)))

/-- **The rule for the spatial test q.** -/
def ruleOf (q : ℕ) : Rule (Bool × Content) where
  base m k := {c | Fit q m k c}
  bit := bitOf
  ok := okOf
  base_meas m k := fit_measurable q m k
  ok_meas m n := by
    cases n with
    | zero => exact .empty
    | succ n =>
      unfold okOf
      cases h : (named m).1.1[n.unpair.1]? with
      | none => simp only [h]; exact .univ
      | some w => simp only [h]; exact measurable_snd (held_measurable _ _)

/-! ### Supports -/

/-- The buffered confinement of a test lies in every neighbourhood of its support, if this is compact. -/
theorem confinement_shrinks {q : ℕ} {K : Set ℂ} (hK : IsCompact K) (hq : testSupport q ⊆ K) {O : Set ST1.Sphere} (hO : IsOpen O)
    (h : pt '' K ⊆ O) : ∃ k₀, ∀ k ≥ k₀, closure (tests q k).confinement ⊆ O := by
  set c := (testCode q).2.1 with hc
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨k₁, hk₁⟩ := (P705.buffers_bounded (c := c) (hq.trans hρ)).exists
  have hanti : Antitone fun k => P705.closedRegion c (P705.slack k) := fun k l hkl =>
    iUnion₂_mono fun v _ => Metric.closedBall_subset_closedBall (by linarith [P705.slack_anti hkl])
  have hcl (k : ℕ) : closure (tests q k).confinement ⊆ P705.closedRegion c (P705.slack k) :=
    closure_minimal (iUnion₂_mono fun v _ => Metric.ball_subset_closedBall) (P705.closedRegion_compact _ _).isClosed
  have hcap : ⋂ k, P705.closedRegion c (P705.slack k) ⊆ O := by
    intro y hy
    obtain ⟨w, -, rfl⟩ := hk₁ (mem_iInter.1 hy k₁)
    refine h ⟨w, hq (mem_iInter.2 fun k => subset_closure ?_), rfl⟩
    obtain ⟨v, hv, hw⟩ := mem_iUnion₂.1 (mem_iInter.1 hy (k+1))
    exact mem_iUnion₂.2 ⟨v, hv, Metric.closedBall_subset_ball (add_lt_add_right (P705.slack_lt k) _) hw⟩
  obtain ⟨k₀, h0⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le hanti) (fun k => P705.closedRegion_compact c _)
    (hO.mem_nhdsSet.2 hcap)
  exact ⟨k₀, fun k hk => (hcl k).trans ((hanti hk).trans h0)⟩

/-- **A test with support in K has room in a disk around K, from some buffer on.** -/
theorem room_eventually {q : ℕ} {K : Set ℂ} (hK : IsCompact K) (hq : testSupport q ⊆ K) {U : Window} {v : SurfaceInput} {a : S12.Address}
    (h : P1432.DiskAround K U v a) : ∃ k₀, ∀ k ≥ k₀, Room v a (tests q k).confinement := by
  obtain ⟨-, -, p, -, -, -, -, -, δ, hδ, hz⟩ := h
  refine confinement_shrinks hK hq isOpen_interior ?_
  rintro _ ⟨z, hzK, rfl⟩
  exact interior_maximal ((image_mono Metric.ball_subset_closedBall).trans (hz z hzK)) (OnePoint.isOpenMap_coe _ Metric.isOpen_ball)
    ⟨z, Metric.mem_ball_self hδ, rfl⟩

end CriticalFK.P1948
#print axioms CriticalFK.P1948.room_eventually
#print axioms CriticalFK.P1948.ruleOf
