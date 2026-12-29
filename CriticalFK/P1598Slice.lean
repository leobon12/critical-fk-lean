import CriticalFK.P1598Class

/-! P1598: the slices of one ring: a retained slice has its recorded weight, a free slice of n bases with given
sum costs 1/√n. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

abbrev geo (r : List ℕ) : ℝ≥0∞ := (r.map S13.geometricRunMass).prod

/-- Cost of a slice. -/
def cv (c : FiniteChartCode) (x : PalmSample) (K P : ℝ) (m : MosaicMarks) (j : Fin c.key.schema.chunks) : ℝ≥0∞ :=
  chunkVal c x P m j * if c.chunkRetained j then 1 else ENNReal.ofReal (Real.sqrt K / Real.sqrt P)

/-- Possible words of a slice. -/
def Sli (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (S : Set PalmSample) (j : Fin c.key.schema.chunks) : Set (List ℕ) :=
  {l | ∃ y ∈ S, actualChunkRuns y P c.key.requests m j = l}

theorem outer_large (G : Good c K P m x) (j : Fin c.key.schema.chunks) : P / K ≤ ((sl c x P m j).outerCount : ℝ) := by
  have h := G.tube.2.2.2.1 j
  have e : mosaicOuter x P c.key.requests m j = ((sl c x P m j).outerCount : ℤ) := by
    simp only [mosaicOuter]
    rw [show pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j = some _ from sl_get j]
    simp
  rw [e] at h
  exact_mod_cast h

theorem slice_cost (hK : 1 ≤ K) (hP : 0 < P) (hx : x ∈ Cls c K P m k s κ) (j : Fin c.key.schema.chunks) :
    ∑' l, (Sli c P m (Cls c K P m k s κ) j).indicator geo l ≤ cv c x K P m j := by
  unfold cv chunkVal
  by_cases hr : c.chunkRetained j
  · rw [ite_eq_left hr, ite_eq_left hr, mul_one]
    refine (tsum_indicator_mono (B := {actualChunkRuns x P c.key.requests m j}) ?_ geo).trans (le_of_eq ?_)
    · rintro z ⟨y, hy, rfl⟩
      exact ((share_discrepancy (cls_key hx hy) hx.1.real hy.1.real j).2.2 hr).symm
    · rw [← tsum_subtype, tsum_singleton]
  · rw [ite_eq_right hr, ite_eq_right hr, one_mul]
    have hn := outer_large hx.1 j
    have hPK : 0 < P / K := by positivity
    have hn0 : 0 < (sl c x P m j).outerCount := by
      have : (0:ℝ) < (sl c x P m j).outerCount := hPK.trans_le hn
      exact_mod_cast this
    have h1 : ∀ l, (Sli c P m (Cls c K P m k s κ) j).indicator geo l ≤ if l.length = (sl c x P m j).outerCount ∧
        l.sum = (actualChunkRuns x P c.key.requests m j).sum then geo l else 0 := by
      intro l
      by_cases hl : l ∈ Sli c P m (Cls c K P m k s κ) j
      · rw [indicator_of_mem hl, ite_eq_left]
        obtain ⟨y, hy, rfl⟩ := hl
        have hk := cls_key hx hy
        refine ⟨?_, (share_sum hk hx.1.real hy.1.real j).symm⟩
        rw [chunk_count, sl_get, (share_discrepancy hk hx.1.real hy.1.real j).2.1]; rfl
      · rw [indicator_of_notMem hl]; exact zero_le
    refine (ENNReal.tsum_le_tsum h1).trans ((free_slice hn0 _).trans (ENNReal.ofReal_le_ofReal ?_))
    have hs : 0 < Real.sqrt (P / K) := Real.sqrt_pos.2 hPK
    calc 1 / Real.sqrt ((sl c x P m j).outerCount) ≤ 1 / Real.sqrt (P / K) :=
          one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt hn)
      _ = _ := by rw [Real.sqrt_div hP.le, one_div_div]

/-- **One ring**: the slices J cover the ring of length R. -/
theorem ring_cost (hK : 1 ≤ K) (hP : 0 < P) (hx : x ∈ Cls c K P m k s κ) (J : Finset (Fin c.key.schema.chunks)) (R : ℕ)
    (hle : ∀ j ∈ J, (sl c x P m j).outerStop ≤ R)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (sl c x P m i).outerStop ≤ (sl c x P m j).outerStart ∨
      (sl c x P m j).outerStop ≤ (sl c x P m i).outerStart)
    (hcov : ∀ n < R, ∃ j ∈ J, (sl c x P m j).outerStart ≤ n ∧ n < (sl c x P m j).outerStop) :
    ∑' r : List ℕ, (if r.length = R ∧ ∀ j ∈ J, cut r (sl c x P m j).outerStart (sl c x P m j).outerStop ∈
      Sli c P m (Cls c K P m k s κ) j then geo r else 0) ≤ ∏ j ∈ J, cv c x K P m j := by
  have h := ring_sum (ι := J) R (fun j => (sl c x P m j).outerStart) (fun j => (sl c x P m j).outerStop)
    (fun j => (slice_runs hx.1.real.1 j).2.1) (fun j => hle j j.2)
    (fun i j hij => hsep i i.2 j j.2 fun h => hij (Subtype.ext h))
    (fun n hn => by obtain ⟨j, hj, h⟩ := hcov n hn; exact ⟨⟨j, hj⟩, h⟩)
    (fun j => Sli c P m (Cls c K P m k s κ) j)
  rw [Finset.prod_coe_sort J fun j => ∑' l, (Sli c P m (Cls c K P m k s κ) j).indicator geo l] at h
  refine le_trans (le_of_eq (tsum_congr fun r => ?_)) (h.trans (Finset.prod_le_prod fun j _ => slice_cost hK hP hx j))
  simp only [Subtype.forall]

/-- Slices of the ring at the step t of a. -/
def ringAt (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (t : ℕ) : Finset (Fin c.key.schema.chunks) :=
  Finset.univ.filter fun j => (cR c j).isJump = true ∧ (cR c j).address = a ∧ (sl c x P m j).first = t

def ringCentral (c : FiniteChartCode) : Finset (Fin c.key.schema.chunks) :=
  Finset.univ.filter fun j => ∃ t u, cR c j = .central t u

theorem sl_separate (G : Good c K P m x) {i j : Fin c.key.schema.chunks} (hij : i ≠ j) :
    (sl c x P m i).Separate (sl c x P m j) :=
  G.adm.separate _ _ _ _ (c_spec i).1 (c_spec j).1 fun h =>
    hij (Fin.ext ((c_spec i).2.2.1.symm.trans (h ▸ (c_spec j).2.2.1)))

theorem chunk_of_piece {i r} (hi : (rq c)[i]? = some r) (hr : r.isChunk = true) :
    ∃ j, sl c x P m j = pc c x P m i r ∧ cR c j = r := by
  have h1 := P865.outer_value (x := x) (P := P) (m := m) hi hr
  have hj : chunkRank (rq c) i < c.key.schema.chunks := by
    have h4 := (List.getElem?_eq_some_iff.1 h1).1
    have e := congrArg (fun l => (l.filter MosaicRequest.isChunk).length) (P562.finiteMosaicPieces_requests x P c.key.requests m)
    simp only [List.filter_map, List.length_map, Function.comp_def] at e
    rw [e] at h4
    exact h4
  refine ⟨⟨_, hj⟩, ?_, ?_⟩
  · exact Option.some.inj ((sl_get (x := x) (P := P) (m := m) ⟨_, hj⟩).symm.trans h1)
  · have h2 : sl c x P m ⟨_, hj⟩ = pc c x P m i r := Option.some.inj ((sl_get (x := x) (P := P) (m := m) ⟨_, hj⟩).symm.trans h1)
    rw [← sl_request (x := x) (P := P) (m := m), h2, pc_request]

theorem central_ring (G : Good c K P m x) :
    (∀ j ∈ ringCentral c, (sl c x P m j).outerStop ≤ palmBlue x) ∧
    (∀ i ∈ ringCentral c, ∀ j ∈ ringCentral c, i ≠ j → (sl c x P m i).outerStop ≤ (sl c x P m j).outerStart ∨
      (sl c x P m j).outerStop ≤ (sl c x P m i).outerStart) ∧
    (∀ n < palmBlue x, ∃ j ∈ ringCentral c, (sl c x P m j).outerStart ≤ n ∧ n < (sl c x P m j).outerStop) := by
  refine ⟨fun j hj => ?_, fun i hi j hj hij => ?_, fun n hn => ?_⟩
  · obtain ⟨t, u, h⟩ := (Finset.mem_filter.1 hj).2
    have := (slice_runs G.real.1 j).2.2
    rwa [ring_central ⟨t, u, by rw [sl_request, h]⟩, central_length] at this
  · obtain ⟨t, u, h⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨t', u', h'⟩ := (Finset.mem_filter.1 hj).2
    exact centrals_apart ⟨t, u, by rw [sl_request, h]⟩ ⟨t', u', by rw [sl_request, h']⟩ (sl_separate G hij)
  · obtain ⟨p, hp, ⟨t, u, hr⟩, h1, h2⟩ := G.filled.2.1 n hn
    obtain ⟨i, r, hi, rfl, h3⟩ := mem_pc hp
    rw [h3] at hr
    obtain ⟨j, hj, hj'⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi (by rw [hr]; rfl)
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, t, u, hj'.trans hr⟩, by rw [hj]; exact ⟨h1, h2⟩⟩

theorem face_ring (G : Good c K P m x) {a : S12.Address} {t : ℕ} {j₀} (h₀ : j₀ ∈ ringAt c x P m a t) :
    ∃ e s runs, (mosaicTrace x a)[t]? = some e ∧ e.step = .face s runs ∧
    (∀ j ∈ ringAt c x P m a t, ringRuns (sl c x P m j) = runs ∧ (sl c x P m j).outerStop ≤ runs.length) ∧
    (∀ i ∈ ringAt c x P m a t, ∀ j ∈ ringAt c x P m a t, i ≠ j → (sl c x P m i).outerStop ≤ (sl c x P m j).outerStart ∨
      (sl c x P m j).outerStop ≤ (sl c x P m i).outerStart) ∧
    (∀ n < runs.length, ∃ j ∈ ringAt c x P m a t, (sl c x P m j).outerStart ≤ n ∧ n < (sl c x P m j).outerStop) := by
  obtain ⟨-, hj, ha, ht⟩ := Finset.mem_filter.1 h₀
  obtain ⟨e, sd, runs, h1, h2, h3, h4, -⟩ := chunk_face G.real.1 (c_spec j₀).1 (c_spec j₀).2.1 hj
  change (mosaicTrace x (cR c j₀).address)[(sl c x P m j₀).first]? = some e at h3
  rw [ha, ht] at h3
  refine ⟨e, sd, runs, h3, h2, fun j hj' => ?_, fun i hi j hj' hij => ?_, fun n hn => ?_⟩
  · obtain ⟨-, hj1, ha1, ht1⟩ := Finset.mem_filter.1 hj'
    obtain ⟨e', s', runs', -, h2', h3', h4', -⟩ := chunk_face G.real.1 (c_spec j).1 (c_spec j).2.1 hj1
    change (mosaicTrace x (cR c j).address)[(sl c x P m j).first]? = some e' at h3'
    rw [ha1, ht1, h3] at h3'
    cases h3'
    rw [h2] at h2'
    cases h2'
    have h5 : ringRuns (sl c x P m j) = runs := h4'
    exact ⟨h5, h5 ▸ (slice_runs G.real.1 j).2.2⟩
  · obtain ⟨-, hj1, ha1, ht1⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, hj2, ha2, ht2⟩ := Finset.mem_filter.1 hj'
    obtain ⟨-, -, hl1, -⟩ := jump_facts G.real.1 (sl_mem i) (by rw [sl_request]; exact hj1)
    obtain ⟨-, -, hl2, -⟩ := jump_facts G.real.1 (sl_mem j) (by rw [sl_request]; exact hj2)
    exact jumps_apart (by rw [sl_request]; exact hj1) (by rw [sl_request]; exact hj2) (sl_separate G hij)
      (by rw [sl_request, sl_request, ha1, ha2]) (ht1.trans ht2.symm) hl1 hl2
  · obtain ⟨p, hp, hpa, hpj, hpf, h5, h6⟩ := G.filled.2.2.1 _ (sl_mem j₀) (by rw [sl_request]; exact hj) e
      (by rw [show (sl c x P m j₀).events = [e] from h1]; simp) sd runs h2 n hn
    obtain ⟨i, r, hi, rfl, hr⟩ := mem_pc hp
    rw [hr] at hpa hpj
    have hch : r.isChunk = true := by
      by_contra hb
      obtain ⟨e', -, -, -, h7, -, h8⟩ := jump_facts G.real.1 hp (by rw [hr]; exact hpj)
      rw [hr] at h8
      have := h8 (by simpa using hb)
      omega
    obtain ⟨j, hj1, hj2⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi hch
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by rw [hj1]; exact ⟨h5, h6⟩⟩
    · rw [hj2]; exact hpj
    · rw [hj2, hpa, sl_request, ha]
    · rw [hj1, hpf, ht]

end CriticalFK.P1598
