import CriticalFK.P1764Cell
import CriticalFK.P1378Ring
import CriticalFK.P872Root

/-! P1764: two placements of the same finite maps with the same limit cells are uniformly close. A point is in a root cell or
in the central ring; a point of a cell is near a child cell in both placements, again and again, until the limit cell is small. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open S08 I01 P1153 P1374 ST1 P1484

/-- Placements of all finite maps. -/
abbrev Places (x : ℕ → PalmSample) := ∀ j, FlagSphere (representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere

/-- A limit of which only the tree is read. -/
def lim (T : S12.PrimaryInput) : PrimaryLimit := ⟨T, fun _ _ _ => GMCTilings.stepPath 1 fun _ => 0, fun _ => ∅, fun _ => none, fun _ => ∅, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

/-- Extraction data at one sample. -/
def dat (P : ℕ → ℝ) (x : ℕ → PalmSample) (T : S12.PrimaryInput) (K : Places x) : PrimaryData Unit :=
  ⟨Measure.dirac (), P, fun j _ => x j, fun _ => lim T, fun _ => K⟩

/-- What is read of maps and tree, without the placement. -/
structure Comb (P : ℕ → ℝ) (x : ℕ → PalmSample) (T : S12.PrimaryInput) : Prop where
  base : ∀ K, Base (dat P x T K) ()
  good : ∀ A, P1160.Good (P1160.val (lim T) A)
  name : ∀ a, ∃ n, ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a
  cut : ∀ᶠ j in atTop, (∃ pair, embeddedCut (markedLoop (x j)) = some pair) ∧ 0 < palmBlue (x j)

/-- What is read of a placement and the limit cells C. -/
structure Geo (P : ℕ → ℝ) (x : ℕ → PalmSample) (T : S12.PrimaryInput) (K : Places x) (C : S12.Address → Set ST1.Sphere) : Prop where
  sweep : SweepMesh (dat P x T K) ()
  ending : EndMesh (dat P x T K) ()
  ring : RingMesh (dat P x T K) ()
  flags : Flags (dat P x T K) ()
  near : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ c, finiteCaller (x j) a = some c → ∀ y ∈ c.disk.cell, ∃ w ∈ C a, dist (K j y) w < ε
  small : ∀ ε, 0 < ε → ∃ A : Finset S12.Address, ∀ a, a ∉ A → Small ε (C a)

variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {T : S12.PrimaryInput} {K H : Places x} {C C' : S12.Address → Set ST1.Sphere}

theorem child_length (a : S12.Address) (m : ℕ) : (P873.child a m).length = a.length + 1 := by
  unfold P873.child; split_ifs with h <;> simp [h]

/-- A point of a cell is near a cell with a long address. -/
theorem chain (F : Comb P x T) (gK : Geo P x T K C) (gH : Geo P x T H C') {V : Ultrafilter ℕ} {J : ℕ → ℕ}
    (hJ : Tendsto J V atTop) (n : ℕ) : ∀ {ε : ℝ}, 0 < ε → ∀ {a : S12.Address}
    {z : ∀ N, FlagSphere (representative (x (J N)).2.1.1.1).1.val},
    (∀ᶠ N in (V : Filter ℕ), ∃ d, finiteCaller (x (J N)) a = some d ∧ z N ∈ d.disk.cell) →
    ∃ A : S12.Address, n ≤ A.length ∧ ∀ᶠ N in (V : Filter ℕ), Hit (dat P x T K) H A ε (J N) (z N) := by
  induction n with
  | zero =>
    intro ε hε a z hz
    refine ⟨a, Nat.zero_le _, hz.mono fun N ⟨d, h1, h2⟩ => ⟨d, h1, z N, h2, ?_, ?_⟩⟩ <;> rw [dist_self] <;> exact hε
  | succ n ih =>
    intro ε hε a z hz
    obtain ⟨A, hA, h⟩ := ih (half_pos hε) hz
    let y : ∀ N, FlagSphere (representative (x (J N)).2.1.1.1).1.val := fun N =>
      if h : Hit (dat P x T K) H A (ε / 2) (J N) (z N) then h.choose_spec.2.choose else z N
    have hy : ∀ᶠ N in (V : Filter ℕ), (∃ d, finiteCaller (x (J N)) A = some d ∧ y N ∈ d.disk.cell) ∧
        dist (K (J N) (z N)) (K (J N) (y N)) < ε / 2 ∧ dist (H (J N) (z N)) (H (J N) (y N)) < ε / 2 := by
      filter_upwards [h] with N hN
      have e : y N = hN.choose_spec.2.choose := dite_eq_left hN
      rw [e]
      have q := hN.choose_spec.2.choose_spec
      exact ⟨⟨_, hN.choose_spec.1, q.1⟩, q.2⟩
    have g := F.base K
    obtain ⟨v, hv⟩ := P1160.present_all (p := dat P x T K) (ω := ()) F.good A
    have G0 := P1160.node_good (p := dat P x T K) (ω := ()) F.good hv
    obtain ⟨n', hn'⟩ := F.name A
    obtain ⟨m, hm⟩ := cell_hit (p := dat P x T K) (H := H) g gK.flags gH.flags gK.sweep gH.sweep gK.ending gH.ending hv
      (n := n') hn' (ENNReal.toReal_pos G0.life_pos.ne' G0.life_top) (fun u τ h1 h2 => G0.jumps h1 h2) (half_pos hε) hJ
      (z := y) (hy.mono fun N h => h.1)
    refine ⟨P873.child A m, by rw [child_length]; omega, ?_⟩
    filter_upwards [hy, hm] with N ⟨_, h1, h2⟩ ⟨d, h3, w, h4, h5, h6⟩
    refine ⟨d, h3, w, h4, ?_, ?_⟩
    · exact (dist_triangle _ (K (J N) (y N)) _).trans_lt (by have := add_lt_add h1 h5; rwa [add_halves] at this)
    · exact (dist_triangle _ (H (J N) (y N)) _).trans_lt (by have := add_lt_add h2 h6; rwa [add_halves] at this)

/-- **Points of a fixed cell are close in both placements.** -/
theorem cell_close (F : Comb P x T) (gK : Geo P x T K C) (gH : Geo P x T H C') (hC : ∀ a, closure (C a) = closure (C' a))
    (a : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) a = some d → ∀ y ∈ d.disk.cell,
      dist (K j y) (H j y) < ε := by
  by_contra hc
  have hc' : ∀ N : ℕ, ∃ j ≥ N, ∃ z, (∃ d, finiteCaller (x j) a = some d ∧ z ∈ d.disk.cell) ∧ ε ≤ dist (K j z) (H j z) := fun N => by
    obtain ⟨j, hj, h1⟩ := frequently_atTop.1 (not_eventually.1 hc) N
    push Not at h1
    obtain ⟨d, h2, y, h3, h4⟩ := h1
    exact ⟨j, hj, y, ⟨d, h2, h3⟩, h4⟩
  choose J hJ z hz hfar using hc'
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left (Ultrafilter.of_le _)
  have e0 : 0 < ε / 7 := by positivity
  obtain ⟨S, hS⟩ := gK.small (ε / 7) e0
  obtain ⟨A, hA, h⟩ := chain F gK gH hV (S.sup List.length + 1) e0 (Eventually.of_forall hz)
  have hAS : A ∉ S := fun h => by have := Finset.le_sup (f := List.length) h; omega
  obtain ⟨N, ⟨d, h1, y, h2, h3, h4⟩, h5, h6⟩ :=
    (h.and ((hV.eventually (gK.near A _ e0)).and (hV.eventually (gH.near A _ e0)))).exists
  obtain ⟨w, hw, h7⟩ := h5 d h1 y h2
  obtain ⟨w', hw', h8⟩ := h6 d h1 y h2
  obtain ⟨u, hu, h9⟩ := Metric.mem_closure_iff.1 ((hC A).symm ▸ subset_closure hw' : w' ∈ closure (C A)) _ e0
  have h10 := hS A hAS w hw u hu
  change dist (K (J N) (z N)) (K (J N) y) < _ at h3
  change dist (H (J N) (z N)) (H (J N) y) < _ at h4
  have k1 := dist_triangle4 (K (J N) (z N)) (K (J N) y) w u
  have k2 := dist_triangle4 u w' (H (J N) y) (H (J N) (z N))
  have k3 := dist_triangle (K (J N) (z N)) u (H (J N) (z N))
  rw [dist_comm u w', dist_comm w' (H (J N) y), dist_comm (H (J N) y) (H (J N) (z N))] at k2
  linarith [hfar N]

/-- A point of the central ring is in one short slice with a point of the blue root cell. -/
theorem ring_point {x : PalmSample} {c} (hc : finiteCaller x [] = some c) {y} (hy : y ∈ (centralPanel x).slice 0 (palmBlue x)) :
    ∃ b, y ∈ (centralPanel x).slice b (b + 1) ∧ ∃ p ∈ (centralPanel x).slice b (b + 1), p ∈ c.disk.cell := by
  obtain ⟨t, ⟨i, -, h1, h2⟩, h3⟩ := mem_iUnion₂.1 hy
  refine ⟨(centralPanel x).baseIndex i, mem_iUnion₂.2 ⟨t, ⟨i, le_rfl, Nat.lt_succ_self _, h2⟩, h3⟩, ?_⟩
  have hl : (centralPanel x).baseIndex i < c.disk.boundary.length := by
    have hc' := hc
    unfold finiteCaller at hc'
    obtain ⟨pair, hp, hc'⟩ := Option.bind_eq_some_iff.mp hc'
    cases Option.some.inj hc'
    change _ < pair.1.boundary.length
    rw [P656.boundary_length]
    unfold embeddedCut at hp
    obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
    split_ifs at hp with hex
    cases Option.some.inj hp
    exact h1
  have hn := P656.boundary_nodup c.disk (P505.finiteCaller_injective _ _ hc)
  have hm := List.getElem_mem hl
  exact P1378.ring_touch hc c.disk hm hm (by rw [hn.idxOf_getElem]) (by rw [hn.idxOf_getElem]; exact Nat.lt_succ_self _)

/-- **Two placements with the same limit cells are uniformly close.** -/
theorem close (F : Comb P x T) (gK : Geo P x T K C) (gH : Geo P x T H C') (hC : ∀ a, closure (C a) = closure (C' a))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ y, dist (K j y) (H j y) < ε := by
  have e0 : 0 < ε / 3 := by positivity
  obtain ⟨s, hs, r1⟩ := (gK.ring _ e0).1
  obtain ⟨s', hs', r2⟩ := (gH.ring _ e0).1
  have hP : Tendsto P atTop atTop := (F.base K).scale
  filter_upwards [cell_close F gK gH hC [] e0, cell_close F gK gH hC [0] e0, F.cut, r1, r2,
    hP.eventually_ge_atTop (1 / s), hP.eventually_ge_atTop (1 / s')] with j h1 h2 ⟨h3, h4⟩ h5 h6 h7 h8 y
  have hu := (P872.roots_split h3 h4).2.2
  obtain ⟨pair, hp⟩ := h3
  have c1 : finiteCaller (x j) [] = some (freshCaller (x j).2.1 pair.1 true) := by simp [finiteCaller, hp]
  have m1 : mosaicCaller (x j) [] = _ := P874.root_names.1.trans c1
  have c2 : mosaicCaller (x j) [0] = some (freshCaller (x j).2.1 pair.2 true) := by simp [mosaicCaller, hp, descendMosaicCaller]
  have m2 : finiteCaller (x j) [0] = _ := P874.root_names.2.symm.trans c2
  have lt3 : ε / 3 < ε := by linarith
  rcases (hu ▸ mem_univ y : y ∈ P873.nameCell (x j) [] ∪ P873.nameCell (x j) [0] ∪ (centralPanel (x j)).slice 0 (palmBlue (x j)))
    with (h | h) | h
  · rw [P873.nameCell, m1] at h
    exact (h1 _ c1 y h).trans lt3
  · rw [P873.nameCell, c2] at h
    exact (h2 _ m2 y h).trans lt3
  · obtain ⟨b, h9, q, h10, h11⟩ := ring_point c1 h
    have k1 := h5 b (b + 1) (by push_cast; rw [div_le_iff₀ hs] at h7; change _ ≤ s * P j; linarith) _ (mem_image_of_mem _ h9) _ (mem_image_of_mem _ h10)
    have k2 := h6 b (b + 1) (by push_cast; rw [div_le_iff₀ hs'] at h8; change _ ≤ s' * P j; linarith) _ (mem_image_of_mem _ h10) _ (mem_image_of_mem _ h9)
    have k3 := h1 _ c1 q h11
    change dist (K j y) (K j q) < _ at k1
    change dist (H j q) (H j y) < _ at k2
    linarith [dist_triangle4 (K j y) (K j q) (H j q) (H j y)]

/-- Geometry after a fixed homeomorphism. -/
theorem Geo.gauge (g : Geo P x T K C) (A : ST1.Sphere ≃ₜ ST1.Sphere) :
    Geo P x T (fun j => (K j).trans A) (fun a => A '' C a) := by
  have uc := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous A.continuous)
  have key : ∀ ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ ∀ {j : ℕ} {S}, Small δ (K j '' S) → Small ε ((K j).trans A '' S) := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := uc ε hε
    refine ⟨δ, hδ, fun {j S} hS => ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact h (hS _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv))
  refine ⟨fun a ε hε => ?_, fun a ε hε v hv => ?_, fun ε hε => ?_, fun ε hε => ?_, fun a ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := key ε hε
    obtain ⟨s, hs, h1⟩ := g.sweep a δ hδ
    exact ⟨s, hs, h1.mono fun j hj l r k1 k2 => h (hj l r k1 k2)⟩
  · obtain ⟨δ, hδ, h⟩ := key ε hε
    obtain ⟨h0, t, h1, h2, h3⟩ := g.ending a δ hδ v hv
    exact ⟨h0, t, h1, h2, h3.mono fun j hj l z k1 k2 => h (hj l z k1 k2)⟩
  · obtain ⟨δ, hδ, h⟩ := key ε hε
    obtain ⟨⟨s, hs, h1⟩, h2⟩ := g.ring δ hδ
    refine ⟨⟨s, hs, h1.mono fun j hj lo hi k => h (hj lo hi k)⟩, fun a => ?_⟩
    obtain ⟨s, hs, h1⟩ := h2 a
    exact ⟨s, hs, h1.mono fun j hj l z e k1 k2 lo hi k3 => h (hj l z e k1 k2 lo hi k3)⟩
  · obtain ⟨δ, hδ, h⟩ := uc ε hε
    exact (g.flags δ hδ).mono fun j hj t q q' => h (hj t q q')
  · obtain ⟨δ, hδ, h⟩ := uc ε hε
    refine (g.near a δ hδ).mono fun j hj c hc y hy => ?_
    obtain ⟨w, hw, h1⟩ := hj c hc y hy
    exact ⟨A w, mem_image_of_mem _ hw, h h1⟩
  · obtain ⟨δ, hδ, h⟩ := uc ε hε
    obtain ⟨S, hS⟩ := g.small δ hδ
    refine ⟨S, fun a ha => ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact h (hS a ha u hu v hv)

end CriticalFK.P1764
