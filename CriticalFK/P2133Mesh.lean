import CriticalFK.P2133Measure

/-! P2133, first half of `P2051.Gap7`: `PortMesh` from one statement for each piece of the block and almost every sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2133
open I01 P1856 P2051

/-- On every rim of the piece number k, places at distance at most ρ P are drawn within κ. -/
def MeshAt (κ ρ : ℝ) (k : ℕ) (S : Scene) : Prop :=
  ∀ a a' y p p', a.1 = k → a'.1 = k → Rim S a y p → Rim S a' y p' → |(p : ℝ) - p'| ≤ ρ * S.real.scale →
    ∀ x ∈ S.spot a, ∀ x' ∈ S.spot a', dist x x' ≤ κ

/-- The request of the piece number k of the block; it depends on the code alone. -/
def asked (C : Case) (k : ℕ) : Option MosaicRequest := ((C.c.groups.getD C.b.val [])[k]?).bind fun i => (mosaicRequests C.c.key.requests)[i]?

theorem request_eq (C : Case) (j : ℕ) (s : C.Ω × MosaicMarks) (k : ℕ) : request (C.scene j s) k = asked C k := rfl

/-- The rim number y of a piece. -/
def rimOf {x : PalmSample} (p : MosaicPiece x) (y : ℕ) : List (ℕ × ℕ) := (match p.request with
  | .face _ _ | .chunk _ _ _ _ => [p.panel.interface p.outerStart p.outerStop true,p.panel.interface p.outerStart p.outerStop false]
  | _ => p.outputs)[y]?.getD []

theorem rim_eq (S : Scene) (k y : ℕ) : rim S k y = ((S.piece k).map (rimOf · y)).getD [] := rfl

theorem rimOf_toBase (x : PalmSample) (p : MosaicPiece x) (y : ℕ) : rimOf (P536.toBase x p) y = rimOf p y := by
  have ho := P536.outputs_toBase x p
  have hp := P536.panel_toBase x p (P536.freshBit x p)
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | face _ _ | chunk _ _ _ _ => exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) => [r.interface i j true,r.interface i j false][y]?.getD []) hp
  | _ => exact congrArg (fun l : List (List (ℕ × ℕ)) => l[y]?.getD []) ho

theorem piece_request {S : Scene} {k : ℕ} {p : MosaicPiece S.real.sample} (h : S.piece k = some p) : request S k = some p.request := by
  unfold request member
  unfold Scene.piece blockPiece at h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
  rw [hi]
  simp only [Option.bind_some]
  unfold finiteMosaicPieces at h
  rw [List.getElem?_map, List.getElem?_zipIdx] at h
  cases hr : (mosaicRequests S.code.key.requests)[i]? with
  | none => simp [hr] at h
  | some q =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    rw [← h]
    cases q <;> first | rfl | (simp only [readMosaicPiece]; split <;> rfl)

/-- A place with a rim belongs to a sweep or a ring. -/
theorem rim_kind {S : Scene} {a : Spot} {y p : ℕ} (h : Rim S a y p) :
    (∃ b t u, request S a.1 = some (.sweep b t u)) ∨ (∃ b ε, request S a.1 = some (.face b ε)) ∨ (∃ b ε t u, request S a.1 = some (.chunk b ε t u)) ∨
      ∃ t u, request S a.1 = some (.central t u) := by
  obtain ⟨t, -, h⟩ := h
  rw [rim_eq] at h
  cases hp : S.piece a.1 with
  | none => simp [hp] at h
  | some q =>
    simp only [hp, Option.map_some, Option.getD_some, rimOf] at h
    rw [piece_request hp]
    cases hr : q.request <;> simp [hr, MosaicPiece.outputs] at h ⊢

/-! Measurability. -/

/-- `Rim` for one piece. -/
def rimAt (f : ∀ x : PalmSample, MosaicPiece x → List (S03.TutteSide (ST1.representative x.2.1.1.1))) {x : PalmSample} (q : MosaicPiece x)
    (n : ℕ) (b : Bool) (y p : ℕ) : Prop :=
  ∃ t : ST1.Flag (ST4.size x.1), ((((f x q)[n]?).bind crossedFlag).map fun t => if b then S03.seam (ST1.representative x.2.1.1.1) t else t) = some t ∧
    (sideNumber (M := ST1.representative x.2.1.1.1) (.inr (S03.triangleOf (ST1.representative x.2.1.1.1) t)),p) ∈ rimOf q y

/-- The same for given sides and a given rim. -/
def rimBy {n : ℕ+} (M : ST1.Decorated n) (l : List (S03.TutteSide M)) (r : List (ℕ × ℕ)) (i : ℕ) (b : Bool) (p : ℕ) : Prop :=
  ∃ t : ST1.Flag n, (((l[i]?).bind crossedFlag).map fun t => if b then S03.seam M t else t) = some t ∧
    (sideNumber (M := M) (.inr (S03.triangleOf M t)),p) ∈ r

theorem rimAt_toBase {f : ∀ x : PalmSample, MosaicPiece x → List (S03.TutteSide (ST1.representative x.2.1.1.1))} (hf : P2046.Blind f)
    (x : PalmSample) (q : MosaicPiece x) (n : ℕ) (b : Bool) (y p : ℕ) : rimAt f (P536.toBase x q) n b y p = rimAt f q n b y p :=
  congrArg₂ (fun (l : List (S03.TutteSide (ST1.representative x.2.1.1.1))) r => rimBy (ST1.representative x.2.1.1.1) l r n b p) (hf x q) (rimOf_toBase x q y)

/-- `Rim`, read from the code of the pieces. -/
def codeRim (f : ∀ x : PalmSample, MosaicPiece x → List (S03.TutteSide (ST1.representative x.2.1.1.1))) (c : FiniteChartCode) (b : Fin c.blocks)
    (a : Spot) (y p : ℕ) (d : P536.Code) : Prop :=
  ((((c.groups.getD b.val [])[a.1]?).bind fun i => d.2.2.2[i]?).map fun q => rimAt f q a.2.1 a.2.2 y p).getD False

theorem rim_code {f : ∀ x : PalmSample, MosaicPiece x → List (S03.TutteSide (ST1.representative x.2.1.1.1))} (hf : P2046.Blind f)
    (h : ∀ (S : Scene) (a : Spot), S.flag a =
      (((S.piece a.1).bind fun p => (f S.real.sample p)[a.2.1]?).bind crossedFlag).map fun t => if a.2.2 then S03.seam S.map t else t)
    (S : Scene) (a : Spot) (y p : ℕ) :
    Rim S a y p = codeRim f S.code S.block a y p (P536.codeOf S.real.scale S.code.key.requests S.real.sample S.real.marks) := by
  have key : (((S.code.groups.getD S.block.val [])[a.1]?).bind fun i => (P536.codeOf S.real.scale S.code.key.requests S.real.sample S.real.marks).2.2.2[i]?) =
        (S.piece a.1).map (P536.toBase S.real.sample) := by
    refine (congrArg (Option.bind _) (funext fun i => List.getElem?_map)).trans ?_
    unfold Scene.piece blockPiece
    cases (S.code.groups.getD S.block.val [])[a.1]? <;> rfl
  refine Eq.trans ?_ (congrArg (fun o : Option (MosaicPiece (P536.base S.real.sample.2.1.1.1 S.real.sample.2.2)) =>
    (o.map fun q => rimAt f q a.2.1 a.2.2 y p).getD False) key).symm
  unfold Rim
  rw [h, rim_eq]
  cases S.piece a.1 with
  | none => simp
  | some q => exact (rimAt_toBase hf S.real.sample q a.2.1 a.2.2 y p).symm

theorem rim_measurable (C : Case) (j : ℕ) (a : Spot) (y p : ℕ) : MeasurableSet {s | Rim (C.scene j s) a y p} := by
  obtain ⟨f, hf, h⟩ := P2046.flag_reads
  have hm : Measurable fun s : C.Ω × MosaicMarks => P536.codeOf (C.x.primary.scale j) C.c.key.requests (C.x.primary.finite j s.1) s.2 :=
    (P536.codeOf_measurable _ _).comp ((((P886.surface_borel C.kind C.x C.blocks.1).1 j).comp measurable_fst).prodMk measurable_snd)
  have : {s | Rim (C.scene j s) a y p} = (fun s : C.Ω × MosaicMarks => P536.codeOf (C.x.primary.scale j) C.c.key.requests
      (C.x.primary.finite j s.1) s.2) ⁻¹' {d | codeRim f C.c C.b a y p d} := by
    ext s; exact Eq.to_iff (rim_code hf h (C.scene j s) a y p)
  rw [this]
  exact hm (.of_discrete)

/-- Two sets are within κ, tested with rational balls. -/
theorem far_iff {A B : Set ST1.Sphere} {κ : ℝ} : (∀ x ∈ A, ∀ y ∈ B, dist x y ≤ κ) ↔ ∀ u v : RationalBall,
    (∀ p ∈ Metric.ball (rationalCenter u) (u.2.2 : ℝ), ∀ q ∈ Metric.ball (rationalCenter v) (v.2.2 : ℝ), κ < dist p q) →
      ¬ ((A ∩ Metric.ball (rationalCenter u) (u.2.2 : ℝ)).Nonempty ∧ (B ∩ Metric.ball (rationalCenter v) (v.2.2 : ℝ)).Nonempty) := by
  constructor
  · rintro h u v huv ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩
    exact absurd (h x hx y hy) (not_le.2 (huv x hx' y hy'))
  · intro h x hx y hy
    by_contra hn
    have hr : 0 < (dist x y - κ) / 2 := by linarith [not_le.1 hn]
    obtain ⟨u, hu, hu'⟩ := P591.ball_basis Metric.isOpen_ball (Metric.mem_ball_self (x := x) hr)
    obtain ⟨v, hv, hv'⟩ := P591.ball_basis Metric.isOpen_ball (Metric.mem_ball_self (x := y) hr)
    refine h u v (fun p' hp' q' hq' => ?_) ⟨⟨x, hx, hu⟩, y, hy, hv⟩
    have h1 := Metric.mem_ball.1 (hu' hp')
    have h2 := Metric.mem_ball.1 (hv' hq')
    have h3 := dist_triangle4 x p' q' y
    rw [dist_comm x p'] at h3
    linarith

theorem mesh_measurable (C : Case) (j : ℕ) (κ ρ : ℝ) (k : ℕ) : MeasurableSet {s | MeshAt κ ρ k (C.scene j s)} := by
  obtain ⟨mf, ms, mc⟩ := P886.surface_borel C.kind C.x C.blocks.1
  have hit (a : Spot) (u : RationalBall) : MeasurableSet {s | ((C.scene j s).spot a ∩ Metric.ball (rationalCenter u) (u.2.2 : ℝ)).Nonempty} :=
    P2046.spot_hits C mf mc ms j a Metric.isOpen_ball
  have imp {A B : Set (C.Ω × MosaicMarks)} (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet {s | s ∈ A → s ∈ B} := by
    have : {s | s ∈ A → s ∈ B} = Aᶜ ∪ B := by ext s; simp [imp_iff_not_or]
    rw [this]; exact hA.compl.union hB
  simp only [MeshAt, far_iff, ofPred_forall]
  refine .iInter fun a => .iInter fun a' => .iInter fun y => .iInter fun p => .iInter fun p' => .iInter fun _ => .iInter fun _ => ?_
  refine imp (rim_measurable C j a y p) (imp (rim_measurable C j a' y p') ?_)
  by_cases h : |(p : ℝ) - p'| ≤ ρ * C.x.primary.scale j
  · have : {s | |(p : ℝ) - p'| ≤ ρ * (C.scene j s).real.scale → ∀ u v : RationalBall,
        (∀ p ∈ Metric.ball (rationalCenter u) (u.2.2 : ℝ), ∀ q ∈ Metric.ball (rationalCenter v) (v.2.2 : ℝ), κ < dist p q) →
        ¬ (((C.scene j s).spot a ∩ Metric.ball (rationalCenter u) (u.2.2 : ℝ)).Nonempty ∧
          ((C.scene j s).spot a' ∩ Metric.ball (rationalCenter v) (v.2.2 : ℝ)).Nonempty)} = ⋂ (u : RationalBall) (v : RationalBall)
        (_ : ∀ p ∈ Metric.ball (rationalCenter u) (u.2.2 : ℝ), ∀ q ∈ Metric.ball (rationalCenter v) (v.2.2 : ℝ), κ < dist p q),
        ({s | ((C.scene j s).spot a ∩ Metric.ball (rationalCenter u) (u.2.2 : ℝ)).Nonempty} ∩
          {s | ((C.scene j s).spot a' ∩ Metric.ball (rationalCenter v) (v.2.2 : ℝ)).Nonempty})ᶜ := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff]
      exact ⟨fun h1 => h1 h, fun h1 _ => h1⟩
    exact (MeasurableSet.iInter fun u => .iInter fun v => .iInter fun _ => ((hit a u).inter (hit a' v)).compl).congr this.symm
  · exact (MeasurableSet.univ).congr (eq_univ_of_forall fun s h1 => absurd h1 h).symm

theorem MeshAt.mono {κ ρ ρ' : ℝ} (h0 : 0 < ρ') (h : ρ' ≤ ρ) {k : ℕ} {S : Scene} (H : MeshAt κ ρ k S) : MeshAt κ ρ' k S :=
  fun a a' y p p' e e' r r' hp => H a a' y p p' e e' r r' (hp.trans (by
    have : 0 ≤ S.real.scale := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hp) h0
    exact mul_le_mul_of_nonneg_right h this))

/-- What is asked of one piece: at almost every sample its rims are fine. -/
def Fine (C : Case) (k : ℕ) : Prop := ∀ κ : ℝ, 0 < κ → ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, MeshAt κ ρ k (C.scene j s)

/-- **First half of `P2051.Gap7`** from sweeps and rings. -/
theorem portMesh_of (C : Case) (hs : ∀ k b t u, asked C k = some (.sweep b t u) → Fine C k) (hf : ∀ k b ε, asked C k = some (.face b ε) → Fine C k)
    (hc : ∀ k b ε t u, asked C k = some (.chunk b ε t u) → Fine C k) (hz : ∀ k t u, asked C k = some (.central t u) → Fine C k)
    (Z : Set ℂ) (bound : ℕ) {θ : ℝ≥0∞} (hθ : θ ≠ 0) {κ : ℝ} (hκ : 0 < κ) : ∃ ρ : ℝ, 0 < ρ ∧ Likely C Z bound θ (PortMesh Z κ ρ) := by
  let Kind : ℕ → Prop := fun k => (∃ b t u, asked C k = some (.sweep b t u)) ∨ (∃ b ε, asked C k = some (.face b ε)) ∨
    (∃ b ε t u, asked C k = some (.chunk b ε t u)) ∨ ∃ t u, asked C k = some (.central t u)
  have hK : ∀ k, Kind k → k < (C.c.groups.getD C.b.val []).length := by
    intro k h
    by_contra hk
    have : asked C k = none := by unfold asked; rw [List.getElem?_eq_none (not_lt.1 hk)]; rfl
    rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [this] at h <;> cases h
  have hF : ∀ k, Kind k → Fine C k := by
    rintro k (⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)
    exacts [hs _ _ _ _ h, hf _ _ _ h, hc _ _ _ _ _ h, hz _ _ _ h]
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have r0 (n) : 0 < r n := by positivity
  have rm {n m : ℕ} (h : n ≤ m) : r m ≤ r n := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  obtain ⟨n, hn⟩ := likely_rate C bound (Q := fun n S => ∀ k, Kind k → MeshAt κ (r n) k S)
    (fun n j => by
      simp only [ofPred_forall]
      exact .iInter fun k => .iInter fun _ => mesh_measurable C j κ (r n) k)
    (fun n m S h H k hk => (H k hk).mono (r0 m) (rm h))
    (by
      have h1 : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ k, Kind k → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, MeshAt κ ρ k (C.scene j s) :=
        ae_all_iff.2 fun k => by
          by_cases hk : Kind k
          · filter_upwards [hF k hk κ hκ] with s hs _ using hs
          · exact .of_forall fun s h => absurd h hk
      filter_upwards [h1] with s hs
      have h2 : ∀ k, ∃ n, Kind k → ∀ᶠ j in atTop, MeshAt κ (r n) k (C.scene j s) := fun k => by
        by_cases hk : Kind k
        · obtain ⟨ρ, h0, h3⟩ := hs k hk
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
          exact ⟨n, fun _ => h3.mono fun j hj => hj.mono (r0 n) hn.le⟩
        · exact ⟨0, fun h => absurd h hk⟩
      choose N hN using h2
      refine ⟨(Finset.range (C.c.groups.getD C.b.val []).length).sup N, ?_⟩
      have h3 : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (C.c.groups.getD C.b.val []).length, Kind k → MeshAt κ (r (N k)) k (C.scene j s) :=
        (Filter.eventually_all_finset _).2 fun k _ => by
          by_cases hk : Kind k
          · exact (hN k hk).mono fun j hj _ => hj
          · exact .of_forall fun j h => absurd h hk
      filter_upwards [h3] with j hj k hk
      have hk' := Finset.mem_range.2 (hK k hk)
      exact (hj k hk' hk).mono (r0 _) (rm (Finset.le_sup hk'))) hθ
  refine ⟨r n, r0 n, ?_⟩
  filter_upwards [hn] with j hj
  refine (measure_mono fun s hs => ?_).trans hj
  refine fun H => hs.2 fun a a' y p p' e h1 h2 hp _ => H a.1 ?_ a a' y p p' rfl e.symm h1 h2 hp
  exact rim_kind h1

end CriticalFK.P2133
