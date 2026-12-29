import CriticalFK.P1867Child
import CriticalFK.P532Discrete

/-! P1867: the shape of the part of a ring at ONE good sample is an explicit Borel function of the tree, the marks and the code of the
selected child. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1867
open I01 P1823 P1377 P1819 P1311
open P1481 (FaceLike)

/-- The code of the birth of the ring of a request: the selected child; the blue root for the central ring. -/
def codeOf (i : ℕ) : MosaicRequest → ℝ → PalmSample × MosaicMarks → ℕ
  | .face n κ | .chunk n κ _ _ => childCode κ n i
  | _ => fun _ _ => 0

theorem codeOf_measurable (i : ℕ) (r : MosaicRequest) (P : ℝ) : Measurable (codeOf i r P) := by
  cases r <;> first | exact childCode_measurable _ _ _ _ | exact measurable_const

/-- The shape as a function of the code of the birth, the tree and the marks. -/
def shapeOf (r : MosaicRequest) (s t : ℚ) (N : ℕ) (q : S12.PrimaryInput × MosaicMarks) : Shape :=
  match r with
  | .central T U => partShape [] false (mosaicTime q.2 T) (mosaicTime q.2 U) s t
  | .chunk _ _ T U => partShape ((Encodable.decode N).getD []) (leftBit q.1 ((Encodable.decode N).getD []))
      (mosaicTime q.2 T) (mosaicTime q.2 U) s t
  | .face _ _ => partShape ((Encodable.decode N).getD []) (leftBit q.1 ((Encodable.decode N).getD [])) 0 1 s t
  | _ => partShape ((Encodable.decode N).getD []) (leftBit q.1 ((Encodable.decode N).getD [])) 0 1 0 1

theorem partShape_measurable (b : S12.Address) (left : Bool) (s t : ℚ) : Measurable fun q : ℝ × ℝ => partShape b left q.1 q.2 s t := by
  have h : ∀ s : ℚ, Measurable fun q : ℝ × ℝ => cutAt q.1 q.2 s := fun s => by unfold cutAt; fun_prop
  have h1 : Measurable fun q : ℝ × ℝ => ends left (cutAt q.1 q.2 s) (min (cutAt q.1 q.2 t) 1) := by
    unfold ends
    cases left
    · exact (h s).prodMk ((h t).min measurable_const)
    · exact (measurable_const.sub ((h t).min measurable_const)).prodMk (measurable_const.sub (h s))
  unfold partShape
  refine Measurable.ite ((measurableSet_lt (h s) (h t)).inter (measurableSet_lt (h s) measurable_const)) ?_ measurable_const
  exact measurable_const.prodMk (measurable_const.prodMk (h1.fst.prodMk h1.snd))

theorem shapeOf_measurable (r : MosaicRequest) (s t : ℚ) (N : ℕ) : Measurable (shapeOf r s t N) := by
  have ht : ∀ T, Measurable fun q : S12.PrimaryInput × MosaicMarks => mosaicTime q.2 T := fun T =>
    (P532.mosaicTime_measurable T).comp measurable_snd
  have key : ∀ (b : S12.Address) (s t : ℚ) (f : S12.PrimaryInput × MosaicMarks → ℝ × ℝ), Measurable f →
      Measurable fun q : S12.PrimaryInput × MosaicMarks => partShape b (leftBit q.1 b) (f q).1 (f q).2 s t := fun b s t f hf =>
    P564.measurable_varying (f := fun (q : S12.PrimaryInput × MosaicMarks) (left : Bool) => partShape b left (f q).1 (f q).2 s t)
      (fun left => (partShape_measurable b left s t).comp hf) ((leftBit_measurable b).comp measurable_fst)
  cases r with
  | central T U => exact (partShape_measurable [] false s t).comp ((ht T).prodMk (ht U))
  | chunk n κ T U => exact key _ s t (fun q => (mosaicTime q.2 T, mosaicTime q.2 U)) ((ht T).prodMk (ht U))
  | face n κ => exact key _ s t (fun _ => (0, 1)) measurable_const
  | _ => exact key _ 0 1 (fun _ => (0, 1)) measurable_const

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

theorem ring_cases {r : MosaicRequest} (hr : isRing r = true) : (∃ n κ, FaceLike r n κ) ∨ ∃ T U, r = .central T U := by
  cases r <;> simp [isRing] at hr
  · exact .inl ⟨_, _, .inl rfl⟩
  · exact .inl ⟨_, _, .inr ⟨_, _, rfl⟩⟩
  · exact .inr ⟨_, _, rfl⟩

/-- **The code is constant from some size on**, for samples which are only `Fit`. -/
theorem code_ev (g : Fit p ω m) {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    ∃ N, Tendsto (fun j => codeOf i r (p.scale j) (p.finite j ω, m)) atTop (𝓝 N) := by
  rcases ring_cases hr with ⟨n, κ, hF⟩ | ⟨T, U, rfl⟩
  · obtain ⟨a, b, ρ, -, h1, -⟩ := child_ev g hl hi hF
    refine ⟨Encodable.encode b, tendsto_const_nhds.congr' (h1.mono fun j hj => ?_)⟩
    rcases hF with rfl | ⟨t, u, rfl⟩ <;> exact hj.symm
  · exact ⟨0, tendsto_const_nhds⟩

theorem cell_part {c : FiniteChartCode} {b : Fin c.blocks} {k i : ℕ} {r} (hk : (c.groups.getD b.val [])[k]? = some i)
    (hi : (mosaicRequests c.key.requests)[i]? = some r) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (s t : ℚ) :
    refinedCell c b x P m (.inr (k,s,t)) = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).part s (min t 1) := by
  have h1 : blockPiece c b x P m k = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) := by
    unfold blockPiece
    rw [hk]
    exact P1179.pieces_get hi
  simp [refinedCell, h1]

/-- Cuts of an admissible chunk or central slice. -/
theorem fair_cut {c : FiniteChartCode} (hf : Fair m) {i : ℕ} {r} (hi : (mosaicRequests c.key.requests)[i]? = some r) {T U : MosaicTime}
    (ht : r.times = [T, U]) {x : PalmSample} {P : ℝ} (hc : c.Realized x P m) (h1 : T.Interior m) (h2 : U.Interior m) (h3 : T.isJumpCut = false)
    (h4 : U.isJumpCut = false) (h5 : 0 ≤ mosaicTime m T) (h6 : mosaicTime m U ≤ 1) (h7 : mosaicTime m T < mosaicTime m U) {s : ℚ}
    (h : cutAt (mosaicTime m T) (mosaicTime m U) s = 1) : mosaicTime m U = 1 ∧ s = 1 := by
  refine hf.cut h1 h2 h3 h4 h5 h6 h7 (fun lo hi' lo' hi'' k e1 e2 => ?_) h
  have := hc.1.1.2.2 i i r r hi hi lo hi' lo' hi'' k (by simp [ht, e1]) (by simp [ht, e2])
  exact ⟨this.1, this.2.1⟩

theorem lt_of_floor {O u v : ℝ} (hO : 0 ≤ O) (h : ⌊O * u⌋₊ < ⌊O * v⌋₊) : u < v := by
  by_contra hn
  exact absurd (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (not_lt.1 hn) hO)) (not_le.2 h)

/-- **The shape at one good sample**, for the piece number i of the chart. -/
theorem one_piece (S : Seen p ω) (g : Fit p ω m) (hf : Fair m) {c : FiniteChartCode} (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    {i : ℕ} {r} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (hr : isRing r = true) {N : ℕ} (hN : Tendsto (fun j => codeOf i r (p.scale j) (p.finite j ω, m)) atTop (𝓝 N)) (s t : ℚ) :
    Follows p ω (fun j => (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i r).part s t)
      (shapeOf r s t N ((p.limit ω).tree, m)) := by
  have hl : Legal p ω m c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hv := hl.at hi
  rcases ring_cases hr with ⟨n, κ, hF⟩ | ⟨T, U, rfl⟩
  · obtain ⟨a, d, ρ, h1, h2, h3, h4⟩ := child_ev g hl hi hF
    have hrun := S.face_run h1 h4 h3
    have hout := outer_ends hl hi hF
    have hd : N = Encodable.encode d := by
      refine tendsto_nhds_unique hN (tendsto_const_nhds.congr' (h2.mono fun j hj => ?_))
      rcases hF with rfl | ⟨t, u, rfl⟩ <;> exact hj.symm
    subst hd
    rcases hF with rfl | ⟨T, U, rfl⟩
    · simp only [shapeOf, Encodable.encodek, Option.getD_some]
      refine hrun.part (start := fun _ => 0) (stop := fun j => (panelAt p ω m c.key.requests i (.face n κ) j).outer) le_rfl one_pos
        (fun h => ⟨rfl, by
          have h' : max (s : ℝ) 0 = 1 := by simpa [cutAt] using h
          rcases max_choice (s : ℝ) 0 with h0 | h0
          · rw [h0] at h'; exact_mod_cast h'
          · rw [h0] at h'; exact absurd h' zero_ne_one⟩) (.of_forall fun j => by simp) (.of_forall fun j => by simp) (.of_forall fun j => ?_)
      have e : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.face n κ)).request = .face n κ := P562.readMosaicPiece_request ..
      simp only [MosaicPiece.part, e, Nat.zero_add, Nat.sub_zero]
    · simp only [shapeOf, Encodable.encodek, Option.getD_some]
      obtain ⟨j, hj, hcj, ho⟩ := (hv.and (hc.and hout)).exists
      have hj' := hj.2.2.2
      rw [P562.readMosaicPiece_request] at hj'
      obtain ⟨-, i1, i2, i3, i4, i5, i6, i7, -⟩ := hj'
      rw [ho.1, ho.2] at i7
      have i8 := lt_of_floor (Nat.cast_nonneg _) i7
      refine hrun.part (start := fun j => (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.chunk n κ T U)).outerStart)
        (stop := fun j => (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.chunk n κ T U)).outerStop) i5 i8
        (fair_cut hf hi rfl hcj i1 i2 i3 i4 i5 i6 i8) (hout.mono fun j hj => hj.1) (hout.mono fun j hj => hj.2) (.of_forall fun j => ?_)
      have e : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.chunk n κ T U)).request = .chunk n κ T U := P562.readMosaicPiece_request ..
      simp [MosaicPiece.part, e]
  · have hrun := S.central_run
    have hblue : ∀ᶠ j in atTop, (centralPanel (p.finite j ω)).outer = palmBlue (p.finite j ω) := by
      filter_upwards [S.typ.conv.caller []] with j ⟨c, hc, _⟩
      unfold finiteCaller at hc
      obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
      exact outer_blue h1
    obtain ⟨j, hj, hcj⟩ := (hv.and hc).exists
    obtain ⟨-, -, -, i1, i2, i3, i4, i5, i6, i7, -⟩ := hj
    have i8 : mosaicTime m T < mosaicTime m U := lt_of_floor (Nat.cast_nonneg (palmBlue (p.finite j ω))) i7
    exact hrun.part (start := fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m T⌋₊) (stop := fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m U⌋₊)
      i5 i8 (fair_cut hf hi rfl hcj i1 i2 i3 i4 i5 i6 i8) (hblue.mono fun j hj => by rw [hj]) (hblue.mono fun j hj => by rw [hj]) (.of_forall fun j => rfl)

/-- The same for the piece number k of block b. -/
theorem one_sample (S : Seen p ω) (g : Fit p ω m) (hf : Fair m) {c : FiniteChartCode} (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    {b : Fin c.blocks} {k i : ℕ} {r} (hk : (c.groups.getD b.val [])[k]? = some i) (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (hr : isRing r = true) {N : ℕ} (hN : Tendsto (fun j => codeOf i r (p.scale j) (p.finite j ω, m)) atTop (𝓝 N)) (s t : ℚ) :
    Follows p ω (fun j => refinedCell c b (p.finite j ω) (p.scale j) m (.inr (k,s,t))) (shapeOf r s (min t 1) N ((p.limit ω).tree, m)) := by
  simp only [cell_part hk hi]
  exact one_piece S g hf hc hi hr hN s (min t 1)

end CriticalFK.P1867
#print axioms CriticalFK.P1867.one_sample
#print axioms CriticalFK.P1867.shapeOf_measurable
