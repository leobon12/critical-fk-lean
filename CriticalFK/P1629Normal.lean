import CriticalFK.P866Installed
import CriticalFK.P865Shape
import CriticalFK.P865Source
import CriticalFK.P1629Rows

/-! P1629: the schedules of the plan. `Grown`: a block for every caller, with the blocks of its children below it. `NormalQ`: what
the finite pieces use of such a schedule; it speaks about the requests only, so it holds for EVERY realization: no holes (`chains`),
no ring without all its slices (`rings`), one name for every caller (`cut`). `Links` (P865) follows from one good sample
(`links_of`), because the free slots of a slice lie on a leaf below it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1629
open I01 P873 P865
open P872 (Cut InteriorSeeds ringBlock)

/-! ### Schedules -/

/-- Slices which follow each other literally, from the start of the ring up to the time `t`. -/
inductive Slices (q : MosaicRequests) (mk : MosaicTime → MosaicTime → MosaicRequest) : MosaicTime → List ℕ → Prop
  | nil : Slices q mk .start []
  | slice {t u : MosaicTime} {C : List ℕ} {i : ℕ} : Slices q mk t C → q[i]? = some (mk t u) → Slices q mk u (i :: C)

/-- Normal form of a list of requests. -/
structure NormalQ (q : MosaicRequests) : Prop where
  /-- Every caller has a chain without gaps, it contains all sweeps and bridges of the caller, and one slice of each ring. -/
  chains : ∀ n, Occurs q n → ∃ S J, Served q n S J ∧ (∀ i t u, q[i]? = some (.sweep n t u) → i ∈ S) ∧
    (∀ i κ, q[i]? = some (.bridge n κ) → i ∈ J) ∧
    ∀ i κ t u, q[i]? = some (.chunk n κ t u) → ∃ C, i ∈ C ∧ Slices q (.chunk n κ) .stop C ∧ ∃ i' ∈ C, i' ∈ J
  /-- The central ring is cut once. -/
  central : ∃ C, Slices q .central .stop C ∧ ∀ i t u, q[i]? = some (MosaicRequest.central t u) → i ∈ C
  plain : ∀ r ∈ q, ∀ a, r ≠ .fresh a ∧ ∀ κ, r ≠ .face a κ
  /-- One cutoff in the names of all children of one caller. -/
  cut : ∃ κ : S12.Address → ℚ, (∀ n, 0 < κ n) ∧ ∀ n s, Occurs q (child n s) → ∃ f ρ, s = kid f (κ n) ρ

theorem NormalQ.chainsQ {q : MosaicRequests} (h : NormalQ q) : ChainsQ q := fun n hn =>
  let ⟨S, J, h, _⟩ := h.chains n hn; ⟨S, J, h⟩

/-- A caller with its block, and below it the callers of its children. `Q n κ κ'` is a condition on the two cutoffs: `κ` in units of
the scale for the jumps of the block, `κ'` in units of the blue perimeter for the names. -/
inductive Grown (Q : S12.Address → ℚ → ℚ → Prop) : S12.Address → List Named → Prop
  | node {n : S12.Address} {κ κ' : ℚ} {D : ℕ} {cuts : List Cut} {B : ℕ → List Named} (h : 0 < κ) (h' : 0 < κ') (hD : 0 < D)
      (hd : (cuts.filterMap (cutLabel κ')).Nodup) (hQ : Q n κ κ')
      (hB : ∀ s ∈ kidLabels κ' cuts, Grown Q (child n s) (B s)) :
      Grown Q n (graft n (keyedBlock (ownKeys n) n κ D cuts) (kidLabels κ' cuts) B)

theorem Grown.mono {Q Q' : S12.Address → ℚ → ℚ → Prop} (hQ : ∀ n κ κ', Q n κ κ' → Q' n κ κ') {n L} (h : Grown Q n L) : Grown Q' n L := by
  induction h with
  | node h h' hD hd h1 _ ih => exact .node h h' hD hd (hQ _ _ _ h1) ih

theorem Grown.eventually {Q : ℕ → S12.Address → ℚ → ℚ → Prop} {n L} (h : Grown (fun n κ κ' => ∀ᶠ j in atTop, Q j n κ κ') n L) :
    ∀ᶠ j in atTop, Grown (Q j) n L := by
  induction h with
  | node h h' hD hd h1 _ ih =>
    filter_upwards [h1, (Finset.eventually_all _).2 ih] with j a b
    exact .node h h' hD hd a b

/-- The two cutoffs select the same jumps at this sample. -/
def SameCut (x : PalmSample) (P : ℝ) (n : S12.Address) (κ κ' : ℚ) : Prop :=
  ∀ f, mosaicJumpIndices x n (palmBlue x) κ' f = mosaicJumpIndices x n P κ f

/-- The whole schedule: the central ring in `N` slices, the blue tree, the red tree. -/
def blocks (N : ℕ) (L L' : List Named) : List Block := allBlocks (ringBlock N) L L'

/-! ### Codes -/

/-- Everything syntactic which the finite pieces need. -/
structure Normal (c : FiniteChartCode) : Prop where
  form : NormalQ (P865.reqs c)
  names : Names c
  links : Links c

theorem Normal.chains {c : FiniteChartCode} (h : Normal c) : Chains c := h.form.chainsQ

theorem names_normal {c : FiniteChartCode} (h : NormalQ (P865.reqs c)) (hF : Filled c) : Names c := by
  obtain ⟨κ, -, hκ⟩ := h.cut
  refine names_of (c := c) h.chainsQ (κ := κ) (fun n s hs hk => ?_) hF
  obtain ⟨f, ρ, rfl⟩ := hκ n s hs
  obtain ⟨κ', ρ', hk⟩ := hk
  rw [kid, Encodable.encodek] at hk
  cases hk
  exact ⟨ρ, rfl⟩

/-! ### Links from one sample -/

theorem flat_inj {α β γ : Type*} {f g : α → β → γ} {B : List β} : ∀ {A : List α},
    A.flatMap (fun s => B.map (f s)) = A.flatMap (fun s => B.map (g s)) → ∀ s ∈ A, ∀ t ∈ B, f s t = g s t
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | a :: A, h, s, hs, t, ht => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rcases List.mem_cons.1 hs with rfl | hs
    · exact List.map_inj_left.1 h1 t ht
    · exact flat_inj h2 s hs t ht

theorem port_range {h i : ℕ} (hi : i < (mosaicRequests h).length) (o : Bool) {y : ℕ} (hy : y = 0 ∨ y = 1) : (i, o, y) ∈ chartPorts h o := by
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
  rcases hy with rfl | rfl <;> simp [piecePorts]

/-- A common occurrence of two interfaces at one realization gives one at every realization. -/
theorem common_all {c : FiniteChartCode} {x P m} (hx : c.Realized x P m) {i i' y y' : ℕ} (hi : i < (P865.reqs c).length)
    (hi' : i' < (P865.reqs c).length) (hy : y = 0 ∨ y = 1) (hy' : y' = 0 ∨ y' = 1)
    (h : ∃ a b l, (l, a) ∈ chartInterface x P c.key.requests m (i, true, y) ∧ (l, b) ∈ chartInterface x P c.key.requests m (i', false, y'))
    {x' P' m'} (hx' : c.Realized x' P' m') :
    ∃ a b l, (l, a) ∈ chartInterface x' P' c.key.requests m' (i, true, y) ∧ (l, b) ∈ chartInterface x' P' c.key.requests m' (i', false, y') := by
  have key : ∀ (s t : List (ℕ × ℕ)) rev, (∃ a b l, (l, a) ∈ s ∧ (l, b) ∈ t) ↔ transportSignature s t rev ≠ [] := by
    intro s t rev
    rw [transportSignature, Ne, List.map_eq_nil_iff, transportValues, List.dedup_eq_nil, List.flatMap_eq_nil_iff]
    push Not
    constructor
    · rintro ⟨a, b, l, h1, h2⟩
      exact ⟨(l, a), h1, fun h0 => by
        have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h0) (l, b) h2
        simp at this⟩
    · rintro ⟨⟨l, a⟩, h1, h2⟩
      obtain ⟨⟨l', b⟩, h3⟩ := List.exists_mem_of_ne_nil _ fun h0 => h2 (List.map_eq_nil_iff.2 h0)
      obtain ⟨h4, h5⟩ := List.mem_filter.1 h3
      obtain rfl : l' = l := of_decide_eq_true h5
      exact ⟨a, b, l', h1, h4⟩
  have e := (congrArg FiniteChartCode.transports hx.2).trans (congrArg FiniteChartCode.transports hx'.2).symm
  have h1 := flat_inj e (i, true, y) (port_range hi true hy) (i', false, y') (port_range hi' false hy')
  rw [key _ _ (transportReversed (chartInterface x P c.key.requests m (i, true, y)) (chartInterface x P c.key.requests m (i', false, y')))] at h
  rw [key _ _ (transportReversed (chartInterface x' P' c.key.requests m' (i, true, y)) (chartInterface x' P' c.key.requests m' (i', false, y')))]
  rwa [← h1]

/-- The boundary of a disk which is retained at its birth is in its input interfaces. -/
theorem leaf_input {c : FiniteChartCode} {x P m} (hx : c.Realized x P m) {t : ℕ} {n : S12.Address} (ht : (P865.reqs c)[t]? = some (.terminal n .start))
    {d} (hd : mosaicCaller x n = some d) (hl : 0 < (mosaicTrace x n).length) {v : ℕ} (hv : v ∈ d.disk.boundary) :
    ∃ y b, (y = 0 ∨ y = 1) ∧ (v, b) ∈ chartInterface x P c.key.requests m (t, false, y) := by
  have A := adm_of hx.1
  obtain ⟨z, hz, h0⟩ := A.alive t n .start ht
  have hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m t (.terminal n .start)) := by
    rw [pieces_get, pieceAt, ht]; rfl
  have hz' : mosaicState x n 0 = some z := hz
  have hb : z.disk = d.disk := by
    simp only [mosaicState, hd, Bind.bind, Option.bind_some, ite_true, Option.some.injEq] at hz'
    rw [← hz']
  rw [← hb] at hv
  have hin : ∀ y, chartInterface x P c.key.requests m (t, false, y) = ((readMosaicPiece x P (mosaicRequests c.key.requests) m t (.terminal n .start)).inputs[y]?).getD [] := fun y => by
    rw [chartInterface, hp]; rfl
  simp only [hin, MosaicPiece.inputs, show (readMosaicPiece x P (mosaicRequests c.key.requests) m t (.terminal n .start)).request = .terminal n .start from rfl, hz]
  split_ifs
  · obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hv
    exact ⟨0, b, .inl rfl, by simpa using List.mk_mem_zipIdx_iff_getElem?.2 hb⟩
  · have idx : ∀ {l : List ℕ}, v ∈ l → ∃ b, (v, b) ∈ l.zipIdx := fun h => by
      obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 h
      exact ⟨b, List.mk_mem_zipIdx_iff_getElem?.2 hb⟩
    have hval : z.Valid := P1649.valid_state hd hl hz'
    rcases (P1649.mem_boundary hval).1 hv with h | h | ⟨s, k, h⟩
    · obtain ⟨b, hb⟩ := idx (l := z.frame.active :: z.frame.left.reverse ++ [z.frame.target]) (by simp [h])
      exact ⟨0, b, .inl rfl, by simpa using hb⟩
    · obtain ⟨b, hb⟩ := idx (l := z.frame.active :: z.frame.left.reverse ++ [z.frame.target]) (by simp [h])
      exact ⟨0, b, .inl rfl, by simpa using hb⟩
    · cases s with
      | left =>
        obtain ⟨b, hb⟩ := idx (l := z.frame.active :: z.frame.left.reverse ++ [z.frame.target]) (by
          have := List.mem_of_getElem? h
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse]
          exact .inr (.inl this))
        exact ⟨0, b, .inl rfl, by simpa using hb⟩
      | right =>
        have hk := (List.getElem?_eq_some_iff.1 h).1
        obtain ⟨b, hb⟩ : ∃ b, (v, b) ∈ sideLabels z.frame .right :=
          ⟨_ - k, P1649.mem_sideLabels.2 (.inr ⟨k, Nat.add_sub_cancel' hk.le, h⟩)⟩
        exact ⟨1, b, .inr rfl, by simpa using hb⟩

/-- **Links**: at one realization every ring slice has an inner slot on a leaf below a child of its caller. -/
theorem links_of {c : FiniteChartCode} {x P m} (hx : c.Realized x P m) (hq : NormalQ (P865.reqs c))
    (h : ∀ (i : ℕ) (r : MosaicRequest) (p : MosaicPiece x), (P865.reqs c)[i]? = some r → isRing r = true → (finiteMosaicPieces x P c.key.requests m)[i]? = some p →
      ∃ (t : ℕ) (n : S12.Address) (s : ℕ) (d : _), (P865.reqs c)[t]? = some (MosaicRequest.terminal n .start) ∧ Under (child r.address s) n ∧ mosaicCaller x n = some d ∧
        0 < (mosaicTrace x n).length ∧ ∃ v ∈ P875.sliceLabels p false, v ∈ d.disk.boundary) : Links c := by
  intro i r hr hring
  left
  have hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) := by
    rw [pieces_get, pieceAt, hr]; rfl
  obtain ⟨t, n, s, d, ht, hu, hd, hl, v, hv, hvd⟩ := h i r _ hr hring hp
  obtain ⟨y, b, hy, hb⟩ := leaf_input hx ht hd hl hvd
  have hnc : ¬ IsCentral (.terminal n .start) := by intro h; obtain ⟨_, _, h⟩ := h; cases h
  refine ⟨s, t, .terminal n .start, y, ht, hnc, hu, ?_⟩
  obtain ⟨⟨w, a⟩, ha, rfl⟩ := List.mem_map.1 hv
  obtain ⟨n', κ, t', u, rfl⟩ : ∃ n κ t u, r = .chunk n κ t u := by
    cases r with
    | chunk n κ t u => exact ⟨n, κ, t, u, rfl⟩
    | face a κ => exact absurd rfl ((hq.plain _ (List.mem_of_getElem? hr) a).2 κ)
    | _ => simp [isRing] at hring
  have hV := (adm_of hx.1).valid i _ hr
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  refine fun x' P' m' hx' => common_all hx (List.getElem?_eq_some_iff.1 hr).1 (List.getElem?_eq_some_iff.1 ht).1 (.inr rfl) hy ⟨a, b, w, ?_, hb⟩ hx'
  rw [chartInterface, hp]
  simpa [MosaicPiece.outputs, P564.readMosaicPiece_request, hz] using ha

end CriticalFK.P1629
#print axioms CriticalFK.P1629.links_of
