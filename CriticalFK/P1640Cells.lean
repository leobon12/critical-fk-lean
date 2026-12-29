import CriticalFK.P1640Shift
import CriticalFK.P1375Selection
import CriticalFK.P1374Main
import CriticalFK.P1160Small

/-! P1640: the cells of the primary callers. Their convergence is a case of the convergence of the primitive observations
(the terminal at the start), and it does not see the unit. Their limits give the net of cells which the convergence of sweeps
asks for, for every extraction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open S08 I01 P1375

variable {Ω : Type} [MeasurableSpace Ω] {p q : PrimaryData Ω} {ω : Ω}

/-- One sample as data over one point. The cells of the limit may be replaced. -/
def one (p : PrimaryData Ω) (ω : Ω) (K : S12.Address → Set ST1.Sphere) : PrimaryData Unit where
  law := Measure.dirac ()
  scale := p.scale
  finite j _ := p.finite j ω
  limit _ := { p.limit ω with cell := K }
  placement _ := p.placement ω

theorem cell_one (K : S12.Address → Set ST1.Sphere) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (one p ω K) () j a = finitePrimaryCell p ω j a := by
  cases h : finiteCaller (p.finite j ω) a <;> (simp only [finitePrimaryCell, one, h]; try rfl)

/-- A chronological name of a child. -/
theorem name_child {x : PalmSample} {n a : S12.Address} (hn : mosaicCaller x n = finiteCaller x a) {f : Bool} {κ : ℚ} {r : ℕ}
    (hκ : 0 < κ) {s e c} (h1 : requestJump x a (palmBlue x) κ f r = some (s, e)) (h2 : finiteCaller x a = some c) :
    mosaicCaller x (P873.child n (Encodable.encode (f, κ, r))) = some (detachedCaller x.2.1 c e) := by
  have ht : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, h2]
  rw [P873.mosaicCaller_child, hn, h2, Option.bind_some]
  obtain ⟨i, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨e', h5, h6⟩ := Option.bind_eq_some_iff.1 h4
  cases Option.some.inj h6
  unfold jumpIndices at h3
  rw [ht] at h3 h5
  simp only [descendMosaicCaller, Encodable.encodek, Bind.bind, Option.bind_some, ite_eq_right (not_le.2 hκ)]
  exact Option.bind_eq_some_iff.2 ⟨s, h3, Option.bind_eq_some_iff.2 ⟨e, h5, rfl⟩⟩

/-- **Every primary address has a chronological name.** -/
theorem name_exists (hv : ∀ a, ∃ v, (p.limit ω).tree a = .inr v) (hr : RequestsAt p ω) (a : S12.Address) :
    ∃ n, P873.Follows p ω n a := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨[], (P873.follows_root p ω).1⟩
  | append_singleton a i ih =>
    by_cases h0 : a ++ [i] = [0]
    · rw [h0]; exact ⟨[0], (P873.follows_root p ω).2⟩
    · obtain ⟨n, hn⟩ := ih
      obtain ⟨f, κ, κ', r, r', t, η, h1, h2, h3, -, h⟩ := hr a i h0 (hv _)
      refine ⟨P873.child n (Encodable.encode (f, κ', r')), ?_⟩
      filter_upwards [hn, h] with j hn ⟨_, s, e, c, _, b2, _, _, b5, b6⟩
      rw [name_child hn h2 b2 b5, b6]

/-- The convergence of the observations at one sample, for all requests. -/
def CauchyAt (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop := ∀ h i, P1179.EventuallyValid (one p ω (p.limit ω).cell) h m →
  i < (mosaicRequests h).length → P1179.CellCauchy (one p ω (p.limit ω).cell) h m i

/-- The request for one observation on its own. -/
def single (r : MosaicRequest) : ℕ := Encodable.encode ([r] : MosaicRequests)

theorem single_requests (r : MosaicRequest) : mosaicRequests (single r) = [r] := by simp [single, mosaicRequests]

attribute [irreducible] single

theorem single_get (r : MosaicRequest) : (mosaicRequests (single r))[0]? = some r := by rw [single_requests]; rfl

theorem single_pieces (r : MosaicRequest) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    finiteMosaicPieces x P (single r) m = [readMosaicPiece x P [r] m 0 r] := by
  simp only [finiteMosaicPieces, single_requests, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil]

theorem start_valid {x : PalmSample} {P : ℝ} (hP : 0 < P) {n : S12.Address} {c} (h : mosaicCaller x n = some c) (m : MosaicMarks) :
    (readMosaicPiece x P [.terminal n .start] m 0 (.terminal n .start)).Valid P [.terminal n .start] m := by
  have hs : (mosaicState x n 0).isSome := by simp [mosaicState, h]
  exact ⟨hP, hs, hs, ⟨trivial, by simp, fun i h => by rcases h with h | h <;> cases h⟩, fun h => absurd rfl h⟩

theorem start_ev (K : S12.Address → Set ST1.Sphere) (hP : Tendsto p.scale atTop atTop) {n a : S12.Address} (hn : P873.Follows p ω n a)
    (hcall : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c) (m : MosaicMarks) :
    P1179.EventuallyValid (one p ω K) (single (.terminal n .start)) m := by
  have h : ∀ᶠ j in atTop, ∀ r ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) (single (.terminal n .start)) m,
      r.Valid (p.scale j) (mosaicRequests (single (.terminal n .start))) m := by
    filter_upwards [hn, hcall, hP.eventually_gt_atTop 0] with j h1 ⟨c, h2⟩ h3 r hr
    rw [single_pieces, List.mem_singleton] at hr
    rw [hr, single_requests]
    exact start_valid h3 (h1.trans h2) m
  exact h

theorem start_eq (K : S12.Address → Set ST1.Sphere) {n a : S12.Address} (m : MosaicMarks) {j : ℕ}
    (hn : mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) a) :
    P1179.observationCell (one p ω K) (single (.terminal n .start)) m 0 j = finitePrimaryCell p ω j a :=
  (start_cell_eq (one p ω K) (single_get (.terminal n .start)) j hn).trans (cell_one K j a)

/-- **The cells of the primary callers are Cauchy.** -/
theorem cells_cauchy (hP : Tendsto p.scale atTop atTop) (hv : ∀ a, ∃ v, (p.limit ω).tree a = .inr v) (hr : RequestsAt p ω)
    (hcall : ∀ a, ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c)
    {m : MosaicMarks} (h : CauchyAt p ω m) (a : S12.Address) : SetCauchy (fun j => finitePrimaryCell p ω j a) := by
  obtain ⟨n, hn⟩ := name_exists hv hr a
  have h0 := start_ev (p.limit ω).cell hP hn (hcall a) m
  have h1 : SetCauchy (P1179.observationCell (one p ω (p.limit ω).cell) (single (.terminal n .start)) m 0) :=
    (cellCauchy_iff _ _ _ _).1 (h _ 0 h0 (by rw [single_requests]; exact one_pos))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hn
  intro ε hε
  obtain ⟨N, hN⟩ := h1 ε hε
  refine ⟨max N N₀, fun j hj l hl => ?_⟩
  have h2 := hN j (le_of_max_le_left hj) l (le_of_max_le_left hl)
  rwa [start_eq _ m (hN₀ j (le_of_max_le_right hj)), start_eq _ m (hN₀ l (le_of_max_le_right hl))] at h2

/-- All limits of points of the sets. -/
def setLim (A : ℕ → Set ST1.Sphere) : Set ST1.Sphere := {w | ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ z ∈ A j, dist z w < ε}

theorem setLim_compact (A : ℕ → Set ST1.Sphere) : IsCompact (setLim A) := by
  refine IsClosed.isCompact (isClosed_of_closure_subset fun w hw ε hε => ?_)
  obtain ⟨w', h1, h2⟩ := Metric.mem_closure_iff.1 hw (ε / 2) (half_pos hε)
  filter_upwards [h1 (ε / 2) (half_pos hε)] with j ⟨z, h3, h4⟩
  exact ⟨z, h3, by rw [dist_comm] at h2; linarith [dist_triangle z w' w]⟩

theorem near_setLim {A : ℕ → Set ST1.Sphere} (h : SetCauchy A) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ z ∈ A j, ∃ w ∈ setLim A, dist z w < ε := by
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with j hj z hz
  have h1 : ∀ k, ∃ y, N ≤ k → y ∈ A k ∧ dist z y < ε / 2 := fun k => by
    by_cases hk : N ≤ k
    · obtain ⟨y, h1, h2⟩ := hN j hj k hk z hz; exact ⟨y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨z, fun h => absurd h hk⟩
  choose y hy using h1
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨w, -, hw⟩ := isCompact_univ.ultrafilter_le_nhds (V.map y) (by simp)
  have hw : Tendsto y V (𝓝 w) := hw
  refine ⟨w, fun δ hδ => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := h (δ / 2) (half_pos hδ)
    obtain ⟨k, k1, k2, k3⟩ := ((Metric.tendsto_nhds.1 hw _ (half_pos hδ)).and (((eventually_ge_atTop M).filter_mono hV).and ((eventually_ge_atTop N).filter_mono hV))).exists
    filter_upwards [eventually_ge_atTop M] with l hl
    obtain ⟨z', h1, h2⟩ := hM k k2 l hl _ (hy k k3).1
    exact ⟨z', h1, by rw [dist_comm] at h2; linarith [dist_triangle z' (y k) w]⟩
  · have h2 : dist z w ≤ ε / 2 := le_of_tendsto (tendsto_const_nhds.dist hw) (hV ((eventually_ge_atTop N).mono fun k hk => (hy k hk).2.le))
    linarith

/-- **The net of the limits of the cells.** -/
theorem net (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t u v, dist (p.placement ω j (ST1.flagInclusion _ t u))
    (p.placement ω j (ST1.flagInclusion _ t v)) < ε) (h : ∀ a, SetCauchy (fun j => finitePrimaryCell p ω j a)) :
    P1374.Net (one p ω fun a => setLim (fun j => finitePrimaryCell p ω j a)) () :=
  ⟨fun A _ hε => by simp only [cell_one]; exact near_setLim (h A) hε, fun A w hw => by simp only [cell_one]; exact hw,
    fun _ => setLim_compact _, hf⟩

end CriticalFK.P1640
