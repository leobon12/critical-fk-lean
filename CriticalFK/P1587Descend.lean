import CriticalFK.P1587Glue
import CriticalFK.P1484
import CriticalFK.P1483
import CriticalFK.P1692Parts
import CriticalFK.P1640Cells
import CriticalFK.P966Fine

/-! P1587: `LimitCells`. Points of the finite cells of a caller are near one child (`P1484.survivor_hit` at the start), hence near
one descendant of any given length, along every ultrafilter. So limit points lie in the closure of the late descendants. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1587
open S08 I01 P1153 P1374 P1484 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- What is used of one sample. -/
structure Fine (p : PrimaryData Ω) (ω : Ω) : Prop where
  base : Base p ω
  good : ∀ A, Good (val (p.limit ω) A)
  flags : Flags p ω
  sweep : SweepMesh p ω
  stop : EndMesh p ω
  requests : P1640.RequestsAt p ω

theorem Fine.full (H : Fine p ω) : P1483.Full p ω := by
  intro a
  obtain ⟨v, hv⟩ := present_all H.good a
  filter_upwards [(P872.present_ae (H.base.node a)).2 v hv (node_good H.good hv).life_pos] with j ⟨c, hc, hl⟩
  refine ⟨c, hc, ?_⟩
  have hz : requestState (p.finite j ω) a 0 = some (P873.birth _ c) := by
    simp [requestState, hc, P873.birth]
  have he : (requestTrace (p.finite j ω) a)[0]? = some ((callerTrace (p.finite j ω).2.1 c)[0]) := by
    simp [requestTrace, hc, hl]
  exact P874.valid_pos (P872.request_step hz he).1.1

/-- **One step down.** -/
theorem Fine.step (H : Fine p ω) (a : S12.Address) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {z : ℕ → ST1.Sphere} (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ finitePrimaryCell p ω (J N) a) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ᶠ N in (V : Filter ℕ), ∃ w ∈ finitePrimaryCell p ω (J N) (P873.child a i), dist (z N) w < ε := by
  obtain ⟨v, hv⟩ := present_all H.good a
  have hG := node_good H.good hv
  obtain ⟨n, hn⟩ := P1640.name_exists (present_all H.good) H.requests a
  have hf : End p ω a v (fun _ => 0) 0 := Or.inl ⟨P966.G_zero _, fun j => by simp⟩
  have hz' : ∀ᶠ N in (V : Filter ℕ), ∃ y, requestState (p.finite (J N) ω) a 0 = some y ∧
      z N ∈ p.placement ω (J N) '' y.disk.cell := by
    filter_upwards [hz] with N hN
    unfold finitePrimaryCell at hN
    cases hc : finiteCaller (p.finite (J N) ω) a with
    | none => rw [hc] at hN; exact absurd hN (notMem_empty _)
    | some c =>
      rw [hc] at hN
      exact ⟨P873.birth _ c, by simp [requestState, hc, P873.birth], hN⟩
  obtain ⟨A, hA⟩ := survivor_hit H.base H.flags H.sweep H.stop hv hn (fun u τ h1 h2 => hG.jumps h1 h2) hf
    (by rw [NNReal.coe_zero]; exact ENNReal.toReal_pos hG.life_pos.ne' hG.life_top) hε hJ hz'
  -- the address is one of a child
  have hkid : ∀ᶠ N in (V : Filter ℕ), ∃ i, A = P873.child a i := by
    filter_upwards [hA, hJ.eventually (P1483.names_ev H.full A)] with N ⟨l, e, c, _, h1, h2, h3, _⟩ h4
    obtain ⟨i, hi⟩ := P1483.kid_name h2 h1
    exact ⟨i, (h4 _ _ h3 hi).symm⟩
  obtain ⟨_, i, rfl⟩ := hkid.exists
  refine ⟨i, ?_⟩
  filter_upwards [hA] with N ⟨l, e, c, _, h1, h2, h3, y, hy, hd⟩
  exact ⟨_, by rw [kid_cell h3]; exact mem_image_of_mem _ hy, hd⟩

theorem below_child (a : S12.Address) (i : ℕ) (e : S12.Address) :
    P598.below' (P873.child a i) e = P598.below' a (i :: e) := by
  unfold P598.below' P873.child
  by_cases h : a = [] <;> simp [h]

/-- **Down to any length.** -/
theorem Fine.deep (H : Fine p ω) {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) (k : ℕ) :
    ∀ (a : S12.Address) (z : ℕ → ST1.Sphere), (∀ᶠ N in (V : Filter ℕ), z N ∈ finitePrimaryCell p ω (J N) a) →
      ∀ ε : ℝ, 0 < ε → ∃ e : S12.Address, e.length = k ∧
        ∀ᶠ N in (V : Filter ℕ), ∃ w ∈ finitePrimaryCell p ω (J N) (P598.below' a e), dist (z N) w < ε := by
  induction k with
  | zero =>
    intro a z hz ε hε
    refine ⟨[], rfl, hz.mono fun N hN => ⟨z N, ?_, by rwa [dist_self]⟩⟩
    rwa [below_nil]
  | succ k ih =>
    intro a z hz ε hε
    obtain ⟨i, hi⟩ := H.step a hJ hz (half_pos hε)
    have hch : ∀ N, ∃ w, (∃ w ∈ finitePrimaryCell p ω (J N) (P873.child a i), dist (z N) w < ε / 2) →
        w ∈ finitePrimaryCell p ω (J N) (P873.child a i) ∧ dist (z N) w < ε / 2 := fun N => by
      by_cases h : ∃ w ∈ finitePrimaryCell p ω (J N) (P873.child a i), dist (z N) w < ε / 2
      · obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw⟩
      · exact ⟨z N, fun h' => absurd h' h⟩
    choose w hw using hch
    obtain ⟨e, he, hd⟩ := ih (P873.child a i) w (hi.mono fun N hN => (hw N hN).1) (ε / 2) (half_pos hε)
    refine ⟨i :: e, by simp [he], ?_⟩
    filter_upwards [hi, hd] with N h1 ⟨u, hu, hdu⟩
    rw [below_child] at hu
    exact ⟨u, hu, by linarith [dist_triangle (z N) (w N) u, (hw N h1).2]⟩

/-- **The limit of the finite cells at one sample.** -/
theorem Fine.limit_subset {x : RawSurfaceData Ω} (H : Fine x.primary ω)
    (hc : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a,
      ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε) (a : S12.Address) :
    spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) ⊆ rawCore (surfaceInput x ω) a := by
  intro z hz
  refine mem_iInter.2 fun n => Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ y ∈ finitePrimaryCell x.primary ω j a, dist z y < 1 / ((N : ℝ) + 1) := fun N => by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz N) _ (Nat.one_div_pos_of_nat (n := N))
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨j, hj, y, hy, hd⟩
  choose J hJ y hy hd using h1
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hJ' : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hV
  -- a length which only late addresses have
  have hfin : {e : S12.Address | Encodable.encode e < n}.Finite :=
    (finite_lt_nat n).preimage Encodable.encode_injective.injOn
  obtain ⟨K, hK⟩ := (hfin.image List.length).bddAbove
  obtain ⟨e, he, hw⟩ := H.deep hJ' (K+1) a y (.of_forall hy) (ε/4) (by positivity)
  have hen : n ≤ Encodable.encode e := by
    by_contra h
    have := hK (mem_image_of_mem _ (show e ∈ {e : S12.Address | Encodable.encode e < n} from not_le.1 h))
    omega
  obtain ⟨N, ⟨w, hw1, hw2⟩, h3, h4⟩ := (hw.and ((hJ'.eventually (hc (P598.below' a e) (ε/4) (by positivity))).and
    (hV ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (show (0:ℝ) < ε/4 by positivity))))).exists
  obtain ⟨u, hu, hwu⟩ := h3 w hw1
  refine ⟨u, mem_iUnion₂.2 ⟨e, ⟨hen, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := present_all H.good (P598.below' a e)
    unfold P598.nodeAt
    rw [show (surfaceInput x ω).1 (P598.below' a e) = .inr v from hv]; rfl
  · rw [placed_closure]; exact subset_closure hu
  · linarith [dist_triangle4 z (y N) w u, hd N]

theorem fine_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, Fine p ω := by
  obtain ⟨-, -, -, -, -, -, hc, -, hm, -, hr, -⟩ := hp.1
  filter_upwards [P1692.base_ae (.inl hp) h1 h3, hc, hm, hr] with ω hb hc hm hr
  exact ⟨hb.1, hb.2, fun ε hε => hc.2 ε hε, hm.1, hm.2.1, hr⟩

theorem limitCells (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : LimitCells := by
  intro Ω _ x hx
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [fine_ae h1 h3 hp, hp.1.2.2.2.2.2.2.1] with ω H hc a
  exact H.limit_subset hc.1 a

end CriticalFK.P1587
#print axioms CriticalFK.P1587.limitCells
