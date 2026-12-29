import CriticalFK.P1374Good
import CriticalFK.P1311Coords
import CriticalFK.P873Small
import CriticalFK.P1179Plan

/-! P1374: `P1179.Gap1`. A sweep between two requested times converges, for almost every pair of fans and
almost all marks. The one named premise is `S48.FanMesh`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1374
open S48 S07 S08 I01 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- **A requested time is an end of a window.** -/
theorem end_of (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {n : S12.Address} (hf : P873.Follows p ω n a)
    {q : MosaicRequests} (hq : Positive q) {m : MosaicMarks} {t : MosaicTime}
    (h : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t)
    (hm : ∀ lo hi k, t = .mark lo hi k → G (path v) (mosaicTime m t).toNNReal = 0) :
    ∃ f s, End p ω a v f s ∧ ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j := by
  cases t with
  | start => exact ⟨fun _ => 0, 0, Or.inl ⟨G_zero _, fun j => by simp⟩, Eventually.of_forall fun j => rfl⟩
  | stop => obtain ⟨j, hj⟩ := h.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := h.exists
    obtain ⟨h1, -, h2, -⟩ := hj.1
    refine ⟨_, _, Or.inl ⟨hm lo hi k rfl, fun j => rfl⟩, Eventually.of_forall fun j => ?_⟩
    rw [Real.coe_toNNReal _ (h1.trans h2.le)]
    rfl
  | beforeJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inl rfl))
    refine ⟨I, τ, Or.inr ⟨h1, I, 0, zero_le_one, h2, Eventually.of_forall fun j => rfl⟩, h3.mono fun j hj => ?_⟩
    simp only [requestStep, hj, Option.getD_some]
  | afterJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inr rfl))
    refine ⟨fun j => I j + 1, τ, Or.inr ⟨h1, I, 1, le_rfl, h2, Eventually.of_forall fun j => rfl⟩, h3.mono fun j hj => ?_⟩
    simp only [requestStep, hj, Option.map_some, Option.getD_some]

/-- **The cell of a sweep is the explored cell.** -/
theorem sweep_eq {x : PalmSample} {P : ℝ} {r : MosaicRequests} {m : MosaicMarks} {i : ℕ} {n a : S12.Address} {t u : MosaicTime}
    (hs : mosaicCaller x n = finiteCaller x a) :
    (readMosaicPiece x P r m i (.sweep n t u)).cell = exploredCell x a (requestStep x P r m n t) (requestStep x P r m n u) := by
  set l := requestStep x P r m n t with hl
  set k := requestStep x P r m n u with hk
  have hev : (readMosaicPiece x P r m i (.sweep n t u)).events = ((requestTrace x a).drop l).take (k - l) := by
    rw [← trace_same hs]; rfl
  have hbe : ∀ y, (readMosaicPiece x P r m i (.sweep n t u)).eventBefore y =
      if y = 0 then requestState x a l else ((readMosaicPiece x P r m i (.sweep n t u)).events[y-1]?).map (·.after) := by
    intro y
    rw [← P873.state_same hs]; rfl
  have hget : ∀ y, y < k - l → (readMosaicPiece x P r m i (.sweep n t u)).events[y]? = (requestTrace x a)[l + y]? := by
    intro y hy
    rw [hev, List.getElem?_take, ite_eq_left hy, List.getElem?_drop]
  have hbe' : ∀ y e, y < k - l → (requestTrace x a)[l + y]? = some e →
      (readMosaicPiece x P r m i (.sweep n t u)).eventBefore y = requestState x a (l + y) := by
    intro y e hy he
    rw [hbe]
    split_ifs with h0
    · rw [h0, Nat.add_zero]
    · rw [hget _ (by omega)]
      cases hc : finiteCaller x a with
      | none => simp [requestTrace, hc] at he
      | some c =>
        simp only [requestTrace, requestState, hc, Option.map_some, Option.getD_some, Option.bind_some, Bind.bind,
          show l + y ≠ 0 by omega, ite_false, show l + y - 1 = l + (y - 1) by omega]
  ext z
  constructor
  · intro hz
    change z ∈ ⋃ i' : Fin (readMosaicPiece x P r m i (.sweep n t u)).events.length, _ at hz
    obtain ⟨⟨y, hy⟩, hz⟩ := mem_iUnion.1 hz
    have hy' : y < k - l := by
      have h1 := hy; rw [hev] at h1; exact (List.length_take_le _ _ |>.trans_lt' h1)
    have he := (hget y hy').symm.trans (List.getElem?_eq_getElem hy)
    refine ⟨l + y, _, Nat.le_add_right _ _, by omega, he, hz.imp id fun hz => ?_⟩
    change z ∈ (((readMosaicPiece x P r m i (.sweep n t u)).eventBefore y).map _).getD ∅ at hz
    rw [hbe' y _ hy' he] at hz
    cases hb : requestState x a (l + y) with
    | none => simp [hb] at hz
    | some w => exact ⟨w, rfl, by simpa [hb] using hz⟩
  · rintro ⟨i', e, h1, h2, he, hz⟩
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hy' : y < k - l := by omega
    have he' := (hget y hy').trans he
    obtain ⟨hy, hye⟩ := List.getElem?_eq_some_iff.1 he'
    change z ∈ ⋃ i' : Fin (readMosaicPiece x P r m i (.sweep n t u)).events.length, _
    refine mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩
    change z ∈ ((readMosaicPiece x P r m i (.sweep n t u)).events[y]).child.cell ∪
      (((readMosaicPiece x P r m i (.sweep n t u)).eventBefore y).map (fun z =>
        exposedOperation x.2.1 z (readMosaicPiece x P r m i (.sweep n t u)).events[y])).getD ∅
    rw [hye, hbe' y _ hy' he]
    refine hz.imp id ?_
    rintro ⟨w, hw, hz⟩
    simpa [hw] using hz

/-- A state after `l` steps needs `l` steps. -/
theorem state_length {x : PalmSample} {n : S12.Address} {l : ℕ} (h : (mosaicState x n l).isSome) : l ≤ (mosaicTrace x n).length := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact Nat.zero_le _
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨c, hc, hz⟩ := Option.bind_eq_some_iff.1 hz
  rw [ite_eq_right hl.ne'] at hz
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.1 he
  simp only [mosaicTrace, hc, Option.map_some, Option.getD_some]
  omega

/-- **Sweeps at one sample.** -/
theorem sweep_cauchy {p : PrimaryData Unit} (g : Base p ()) (net : Net p ()) (hM : SweepMesh p ())
    (hD : ∀ a v, (p.limit ()).tree a = .inr v → ∀ u τ : ℝ≥0, u < τ → (τ : ℝ) ≤ (life v).toReal →
      ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) {h : ℕ} {m : MosaicMarks}
    (hm : ∀ a v, (p.limit ()).tree a = .inr v → ∀ lo hi k, 0 ≤ ((lo:ℚ):ℝ) → lo < hi →
      G (path v) (mosaicTime m (.mark lo hi k)).toNNReal = 0)
    (hv : P1179.EventuallyValid p h m) {i : ℕ} {n : S12.Address} {t u : MosaicTime}
    (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) : P1179.CellCauchy p h m i := by
  have hq : Positive (mosaicRequests h) := P1311.Legal.positive (p := p) (ω := ()) (m := m) hv
  have hV := P1311.Legal.at (p := p) (ω := ()) (m := m) hv hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have good : ∀ {w : MosaicTime}, (∀ᶠ j in atTop, ValidTime (p.finite j ()) (p.scale j) (mosaicRequests h) m n w) →
      ∀ lo hi k, w = .mark lo hi k → G (path v) (mosaicTime m w).toNNReal = 0 := by
    rintro w hw lo hi k rfl
    obtain ⟨j, hj⟩ := hw.exists
    exact hm a v ha lo hi k hj.1.1 hj.1.2.1
  have ht : ∀ᶠ j in atTop, ValidTime (p.finite j ()) (p.scale j) (mosaicRequests h) m n t := hV.mono fun j hj => hj.2.2.2.1
  have hu : ∀ᶠ j in atTop, ValidTime (p.finite j ()) (p.scale j) (mosaicRequests h) m n u := hV.mono fun j hj => hj.2.2.2.2.1
  obtain ⟨f, s, hf1, hf2⟩ := end_of g ha hf hq ht (good ht)
  obtain ⟨k, τ, hk1, hk2⟩ := end_of g ha hf hq hu (good hu)
  have hlife : (τ : ℝ) ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (hk1.tendsto g ha) (node_parts g.scale ha (g.node a) (g.life a v ha)).2.1 ?_
    filter_upwards [hk2, hV, hf, (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2 h3 h4
    have h5 := state_length (x := p.finite j ()) (n := n) (l := requestStep (p.finite j ()) (p.scale j) (mosaicRequests h) m n u) h2.2.2.1
    rw [h1, trace_same h3] at h5
    exact (div_le_div_iff_of_pos_right h4).2 (by exact_mod_cast h5)
  have htop : τ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  have hcell : ∀ᶠ j in atTop, P1179.observationCell p h m i j =
      p.placement () j '' exploredCell (p.finite j ()) a (f j) (k j) := by
    filter_upwards [hf2, hk2, hf] with j h1 h2 h3
    unfold P1179.observationCell
    rw [P1179.pieces_get hr, Option.map_some, Option.getD_some, sweep_eq h3, h1, h2]
  intro ε hε
  obtain ⟨N, hN⟩ := window_cauchy g net hM ha hf1 hk1 htop
    (fun u σ h1 h2 => hD a v ha u σ h1 ((NNReal.coe_le_coe.2 h2).trans hlife)) ε hε
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hcell
  refine ⟨max N N', fun j hj k hk => ?_⟩
  rw [hN' j (le_of_max_le_right hj), hN' k (le_of_max_le_right hk)]
  exact hN j (le_of_max_le_left hj) k (le_of_max_le_left hk)

/-- **Sweeps, with cuts next to a designated jump.** The premise is the open statement `S48.FanMesh`. -/
theorem Gap1_of (hM : CriticalFK.S48.FanMesh) : CriticalFK.P1179.Gap1 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [tame_ae hM hΦ] with q hq
  intro P x e H L hS hE hR h
  filter_upwards [P1179.marks_avoid_nodes Φ q] with m hm hv i r hr hk
  cases r with
  | sweep n t u =>
    refine sweep_cauchy (base_of h0 hq.typ hS hE hR) (net_of hq hS) (P1179.one_mesh_iff.1 hE).1
      (fun a v ha u τ h1 h2 => dense_jumps h0 hq.typ hS ha h1 h2) (fun a v ha lo hi k hlo hlt => ?_) hv hr
    refine quiet h0 hq.typ hS ha ?_
    obtain ⟨h1, -, h2⟩ := hm lo hi k hlt
    rwa [Real.coe_toNNReal _ (hlo.trans h1.le)]
  | _ => simp [P1179.observationKind] at hk

end CriticalFK.P1374
#print axioms CriticalFK.P1374.Gap1_of
