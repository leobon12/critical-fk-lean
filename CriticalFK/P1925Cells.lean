import CriticalFK.P1925Defs
import CriticalFK.P1921Index

/-! P1925: cells of the rims. Each cell gets one place θ off the countable set of `PlacesFixed`; between a slot well inside of the cell and the place θ nothing is
rough, so the slot behaves like θ. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1925
open I01 P1402
open P1302 (callers readsTarget)
open P1751 (requests rimLen)
open P1893 (Generic Draft Loose SameKind codeAt)

variable {c : FiniteChartCode} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales}

theorem NearAt.mono {ok' : ℕ → RawChartKey c → Prop} {S S' : ℕ → RawChartKey c → Prop} (h : NearAt c P ok s S)
    (ho : ∀ j k, ok' j k → ok j k) (hS : ∀ j k, S j k → S' j k) : NearAt c P ok' s S' := by
  obtain ⟨V, a, b, n, h⟩ := h
  exact ⟨V, a, b, n, fun j hj k f o v => hS _ _ (h j hj k f (ho _ _ o) v)⟩

theorem NearAt.all {ι : Type} [Finite ι] {S : ι → ℕ → RawChartKey c → Prop} (h : ∀ i, NearAt c P ok s (S i)) :
    NearAt c P ok s fun j k => ∀ i, S i j k := by
  choose V a b n h using h
  have := Fintype.ofFinite ι
  exact ⟨⋂ i, V i, isOpen_iInter_of_finite a, mem_iInter.2 b, Finset.univ.sup n, fun j hj k f o v i =>
    h i j ((Finset.le_sup (Finset.mem_univ i)).trans hj) k f o (mem_iInter.1 v i)⟩

/-- The birth of a caller is a caller, and its own birth. -/
theorem birth_facts {P : ℝ} {m : MosaicMarks} {x : PalmSample} (h : Draft c P m x) (hc : codeAt c P m x = c) {a : S12.Address} (ha : a ∈ callers c) :
    poolBirth x a ∈ callers c ∧ poolBirth x (poolBirth x a) = poolBirth x a := by
  have G := P1921.st_of (h.whole hc)
  obtain ⟨d, hd⟩ := G.caller ha
  obtain ⟨h1, D, e, h2, -⟩ := P1598.birth_data G.real ha hd
  exact ⟨h1, P1921.birth_self G h1 h2⟩

theorem may_lt {x : PalmSample} {b a : S12.Address} {v : ℕ} (h : May x b a v) : v < rimLen x b := by
  obtain ⟨d, e, t, h1, -, h3, -⟩ := h
  unfold rimLen
  rw [h1]
  exact (List.getElem?_eq_some_iff.1 h3).1

/-- Over smooth places a caller may take all slots or none. -/
theorem may_smooth {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address} (ha : a ∈ callers c) {v v' : ℕ} (hv : v ≤ v')
    (h : ∀ w, v ≤ w → w < v' → ¬ Rough c P m x (poolBirth x a) w) : May x (poolBirth x a) a v ↔ May x (poolBirth x a) a v' := by
  induction v', hv using Nat.le_induction with
  | base => rfl
  | succ w hw ih =>
    rw [ih fun u h1 h2 => h u h1 (by omega)]
    by_contra hno
    exact h w hw (by omega) (.inr (.inl ⟨a, ha, rfl, hno⟩))

/-- Few slots lie near one place. -/
theorem near_count {P y t : ℝ} (hP : 0 < P) (ht : 0 ≤ t) : ({v : ℕ | |(v : ℝ) / P - y| ≤ t} : Set ℕ).Finite ∧
    (({v : ℕ | |(v : ℝ) / P - y| ≤ t} : Set ℕ).ncard : ℝ) ≤ 2 * t * P + 1 := by
  by_cases hne : ({v : ℕ | |(v : ℝ) / P - y| ≤ t} : Set ℕ).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp; positivity
  have hv₀ := Nat.sInf_mem hne
  set v₀ := sInf {v : ℕ | |(v : ℝ) / P - y| ≤ t}
  have hsub : {v : ℕ | |(v : ℝ) / P - y| ≤ t} ⊆ (Finset.Icc v₀ (v₀ + ⌊2 * t * P⌋₊) : Finset ℕ) := by
    intro v hv
    rw [Finset.coe_Icc]
    have h1 : v₀ ≤ v := Nat.sInf_le hv
    refine ⟨h1, ?_⟩
    have h2 := abs_le.1 (show |(v : ℝ) / P - y| ≤ t from hv)
    have h3 := abs_le.1 (show |(v₀ : ℝ) / P - y| ≤ t from hv₀)
    have h4 : ((v - v₀ : ℕ) : ℝ) ≤ 2 * t * P := by
      rw [Nat.cast_sub h1, ← div_le_iff₀ hP, sub_div]; linarith [h2.2, h3.1]
    have := Nat.le_floor h4
    omega
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have h5 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h5
  have h6 : (⌊2 * t * P⌋₊ : ℝ) ≤ 2 * t * P := Nat.floor_le (by positivity)
  have h7 : (({v : ℕ | |(v : ℝ) / P - y| ≤ t} : Set ℕ).ncard : ℝ) ≤ ((⌊2 * t * P⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h5.trans (by omega)
  push_cast at h7
  linarith

/-- The ends of the cells are ordered. -/
theorem ends_mono {n : ℕ} {e : ℕ → ℝ} (h : ∀ i < n, e i < e (i + 1)) {i l : ℕ} (hil : i ≤ l) (hl : l ≤ n) : e i ≤ e l := by
  induction l, hil using Nat.le_induction with
  | base => rfl
  | succ l hl' ih => exact (ih (by omega)).trans (h l (by omega)).le

/-- A place below the last end is near an end or well inside of a cell. -/
theorem find_cell {n : ℕ} {e : ℕ → ℝ} {t y : ℝ} (h0 : e 0 = 0) (hy : 0 ≤ y) (hyn : y ≤ e n + t) (ht : 0 ≤ t) (hno : ∀ l ≤ n, ¬ |y - e l| ≤ t) :
    ∃ i < n, e i + t < y ∧ y < e (i + 1) - t := by
  have hn : y < e n - t := by
    have := hno n le_rfl
    rw [abs_le, not_and_or] at this
    rcases this with h | h <;> linarith
  have hex : ∃ l, y < e l - t := ⟨n, hn⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := fun h => by rw [h, h0] at h1; linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 : i < n := by have := Nat.find_min' hex hn; omega
  refine ⟨i, h3, ?_, by rw [hi] at h1; exact h1⟩
  have h4 := Nat.find_min hex (m := i) (by omega)
  have h5 := hno i h3.le
  rw [abs_le, not_and_or] at h5
  rcases h5 with h | h <;> linarith

/-- Between two slots well inside of one cell nothing is rough. -/
theorem no_rough {P : ℝ} (hP : 0 < P) {m : MosaicMarks} {x : PalmSample} {b : S12.Address} {n : ℕ} {e : ℕ → ℝ} {d : ℝ} {C : ℕ}
    (hmono : ∀ i < n, e i < e (i + 1)) (hC : (C : ℝ) / P ≤ d / 2) (hd : 0 < d) (hrim : |(rimLen x b : ℝ) / P - e n| ≤ d)
    (hR : ∀ w < rimLen x b, Rough c P m x b w → ∃ i ≤ n, |(w : ℝ) / P - e i| ≤ d) {i : ℕ} (hi : i < n) {v v' : ℕ}
    (h1 : e i + (3/2) * d < (min v v' : ℕ) / P) (h2 : ((max v v' : ℕ) : ℝ) / P < e (i + 1) - (3/2) * d) {w : ℕ} (hw : min v v' ≤ w + C) (hw' : w ≤ max v v' + C) :
    ¬ Rough c P m x b w := by
  intro h
  have a1 : ((min v v' : ℕ) : ℝ) / P ≤ (w : ℝ) / P + C / P := by rw [← add_div]; gcongr; exact_mod_cast hw
  have a2 : (w : ℝ) / P ≤ ((max v v' : ℕ) : ℝ) / P + C / P := by rw [← add_div]; gcongr; exact_mod_cast hw'
  have a3 := ends_mono hmono (show i + 1 ≤ n from hi) le_rfl
  have a4 := (abs_le.1 hrim).1
  have hlt : w < rimLen x b := by
    have : (w : ℝ) / P < rimLen x b / P := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hP).1 this
  obtain ⟨l, hl, h3⟩ := hR w hlt h
  have h3 := abs_le.1 h3
  rcases Nat.lt_or_ge i l with h4 | h4
  · have := ends_mono hmono (show i + 1 ≤ l from h4) hl
    linarith [h3.1]
  · have := ends_mono hmono h4 hi.le
    linarith [h3.2]

/-- `CriticalFK.P1925` CELLS. -/
theorem cells (hK : OneKind) (hR : RoughNear) (hA : ArcsBounded) (hS : Smooth) (hF : PlacesFixed) : CellsFixed := by
  intro c hc bound P hP hlim
  obtain ⟨okK, uK, hK⟩ := hK c hc bound P hP hlim
  obtain ⟨okR, uR, hR⟩ := hR c hc bound P hP hlim
  obtain ⟨okF, uF, hF⟩ := hF c hc bound P hP hlim
  obtain ⟨C, hA⟩ := hA c hc
  obtain ⟨C', hS⟩ := hS c hc C
  refine ⟨fun j k => okK j k ∧ okR j k ∧ okF j k, uK.and (uR.and uF), fun s hs σ => ?_⟩
  obtain ⟨V₁, o₁, m₁, n₁, h₁⟩ := hK s hs
  obtain ⟨V, n, e, η, oV, sV, hη, ce, he, hV⟩ := hR s hs σ
  by_cases hex : ∃ j ≥ n₁, ∃ k, KeyFine c (P j) k ∧ okK j k ∧ keyScales c (P j) k ∈ V₁ ∧ ∃ m x, Good c bound (P j) k m σ x
  swap
  · refine ⟨V ∩ V₁, n, e, fun _ => ∅, fun _ => True, oV.inter o₁, ⟨sV, m₁⟩, fun b i => (ce b i).mono inter_subset_left,
      fun b => ⟨(he b).1, fun s' hs' => (he b).2 s' hs'.1⟩, fun s' hs' δ hδ => ⟨V₁, o₁, hs'.2, n₁, fun j hj k f o v m x hx => ?_⟩⟩
    exact (hex ⟨j, hj, k, f, o.1, v, m, x, hx⟩).elim
  obtain ⟨j₁, hj₁, k₁, f₁, ok₁, v₁, mm₁, x₁, hx₁⟩ := hex
  let B := poolBirth x₁
  obtain ⟨N, hN, p1, p2⟩ := hF s hs σ
  -- one place for each cell
  have hθ : ∀ b i, ∃ θ : ℝ, 0 < θ ∧ θ ∉ N ∧ (i < n b → e b i s < θ ∧ θ < e b (i + 1) s) := by
    intro b i
    by_cases h : i < n b
    · obtain ⟨θ, h1, h2, h3⟩ := (hN.dense_compl ℝ).exists_between (((he b).2 s sV).2 i h)
      have h4 := ends_mono (e := fun i => e b i s) ((he b).2 s sV).2 (Nat.zero_le i) h.le
      simp only [((he b).2 s sV).1] at h4
      exact ⟨θ, by linarith, h1, fun _ => ⟨h2, h3⟩⟩
    · obtain ⟨θ, h1, h2, h3⟩ := (hN.dense_compl ℝ).exists_between (zero_lt_one' ℝ)
      exact ⟨θ, h2, h1, fun h' => (h h').elim⟩
  choose θ θ0 θN θe using hθ
  let I := (a : {a // a ∈ callers c}) × Fin (n (B a))
  let Λ := (a : {a // a ∈ callers c}) → Fin (n (B a))
  have p1' : ∀ q : I, ∃ r : Prop, NearAt c P okF s fun j k => ∀ m x, Good c bound (P j) k m σ x →
      ⌊θ (B q.1) q.2 * P j⌋₊ < rimLen x (poolBirth x q.1) → (May x (poolBirth x q.1) q.1 ⌊θ (B q.1) q.2 * P j⌋₊ ↔ r) :=
    fun q => p1 _ (θ0 _ _) (θN _ _) q.1 q.1.2
  choose r hr using p1'
  let Θ : Λ → S12.Address → ℝ := fun ζ a => if h : a ∈ callers c then θ (B a) (ζ ⟨a, h⟩) else θ [] 0
  have p2' : ∀ ζ : Λ, ∃ r : Prop, NearAt c P okF s fun j k => ∀ m x, Good c bound (P j) k m σ x →
      Fits c x (fun a => ⌊Θ ζ a * P j⌋₊) → (codeWith c (P j) m x (fun a => ⌊Θ ζ a * P j⌋₊) = c ↔ r) := by
    refine fun ζ => p2 _ fun a => ?_
    simp only [Θ]
    split_ifs
    · exact ⟨θ0 _ _, θN _ _⟩
    · exact ⟨θ0 _ _, θN _ _⟩
  choose r' hr' using p2'
  obtain ⟨V₂, o₂, m₂, n₂, h₂⟩ := NearAt.all hr
  obtain ⟨V₃, o₃, m₃, n₃, h₃⟩ := NearAt.all hr'
  -- the places stay in their cells
  have hU : ∀ᶠ s' in 𝓝 s, ∀ q : I, e (B q.1) q.2 s' < θ (B q.1) q.2 ∧ θ (B q.1) q.2 < e (B q.1) (q.2 + 1) s' := by
    refine eventually_all.2 fun q => ?_
    have h1 := (ce (B q.1) q.2).continuousAt (oV.mem_nhds sV)
    have h2 := (ce (B q.1) (q.2 + 1)).continuousAt (oV.mem_nhds sV)
    have h3 := θe _ _ q.2.2
    exact (h1.eventually (gt_mem_nhds h3.1)).and (h2.eventually (lt_mem_nhds h3.2))
  obtain ⟨V₄, h₄, o₄, m₄⟩ := mem_nhds_iff.1 hU
  let cut : (S12.Address → ℕ) → Λ := fun ζ a => if h : ζ a < n (B a) then ⟨ζ a, h⟩ else ⟨0, (he _).1⟩
  let E : S12.Address → Set ℕ := fun a => {i | ∃ (h : a ∈ callers c) (h' : i < n (B a)), r ⟨⟨a, h⟩, ⟨i, h'⟩⟩}
  refine ⟨V ∩ (V₁ ∩ (V₂ ∩ (V₃ ∩ V₄))), n, e, E, fun ζ => r' (cut ζ), oV.inter (o₁.inter (o₂.inter (o₃.inter o₄))), ⟨sV, m₁, m₂, m₃, m₄⟩,
    fun b i => (ce b i).mono inter_subset_left, fun b => ⟨(he b).1, fun s' hs' => (he b).2 s' hs'.1⟩, ?_⟩
  rintro s' ⟨q0, q1, q2, q3, q4⟩ δ hδ
  -- the tolerance
  have hd : ∃ d : ℝ, 0 < d ∧ 2 * d ≤ δ ∧ (∀ q : I, e (B q.1) q.2 s' + 3 * d ≤ θ (B q.1) q.2 ∧ θ (B q.1) q.2 + 3 * d ≤ e (B q.1) (q.2 + 1) s') ∧
      ∀ a : {a // a ∈ callers c}, (n (B a) + 1 : ℝ) * (4 * d + d) < η := by
    have t1 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have ev : ∀ {f : ℝ → ℝ}, Continuous f → ∀ {y}, f 0 < y → ∀ᶠ d in 𝓝[>] (0:ℝ), f d < y := fun hf _ hy =>
      ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hy)
    have a1 : ∀ᶠ d in 𝓝[>] (0:ℝ), 2 * d < δ := ev (by fun_prop) (by simpa using hδ)
    have a2 : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ q : I, e (B q.1) q.2 s' + 3 * d < θ (B q.1) q.2 ∧ θ (B q.1) q.2 + 3 * d < e (B q.1) (q.2 + 1) s' :=
      eventually_all.2 fun q => (ev (by fun_prop) (by simpa using (h₄ q4 q).1)).and (ev (by fun_prop) (by simpa using (h₄ q4 q).2))
    have a3 : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ a : {a // a ∈ callers c}, (n (B a) + 1 : ℝ) * (4 * d + d) < η :=
      eventually_all.2 fun a => ev (by fun_prop) (by simpa using hη)
    obtain ⟨d, b1, b2, b3, b4⟩ := ((eventually_mem_nhdsWithin).and (a1.and (a2.and a3))).exists
    exact ⟨d, b1, b2.le, fun q => ⟨(b3 q).1.le, (b3 q).2.le⟩, b4⟩
  obtain ⟨d, hd0, hdδ, hdθ, hdη⟩ := hd
  obtain ⟨V₅, o₅, m₅, n₅, h₅⟩ := hV s' q0 d hd0
  obtain ⟨n₆, h₆⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (2 * (C' + 1) / d))
  refine ⟨V₅ ∩ (V₁ ∩ (V₂ ∩ V₃)), o₅.inter (o₁.inter (o₂.inter o₃)), ⟨m₅, q1, q2, q3⟩, max n₅ (max n₁ (max n₂ (max n₃ n₆))), ?_⟩
  intro j hj k f o v m x hx
  simp only [ge_iff_le, max_le_iff] at hj
  obtain ⟨j5, j1, j2, j3, j6⟩ := hj
  obtain ⟨v5, v1, v2, v3⟩ := v
  have hP0 : 0 < P j := by linarith [hP j]
  have hPd : ((C' + 1 : ℕ) : ℝ) / P j ≤ d / 2 := by
    have := h₆ j j6
    rw [div_le_iff₀ hd0] at this
    rw [div_le_iff₀ hP0]; push_cast; linarith
  have hC : (C' : ℝ) / P j ≤ d / 2 := le_trans (by gcongr; simp) hPd
  have h1P : 1 / P j ≤ d / 2 := le_trans (by gcongr; simp) hPd
  have hB : ∀ a ∈ callers c, poolBirth x a = B a := (h₁ j₁ hj₁ j j1 k₁ k f₁ ok₁ v₁ f o.1 v1 σ mm₁ x₁ m x hx₁ hx).birth
  obtain ⟨g1, g2⟩ := h₅ j j5 k f o.2.1 v5 m x hx
  have g3 := fun q => h₂ j j2 k f o.2.2 v2 q m x hx
  have g4 := fun ζ => h₃ j j3 k f o.2.2 v3 ζ m x hx
  have order : ∀ b, ∀ i < n b, e b i s' < e b (i + 1) s' := fun b => ((he b).2 s' q0).2
  have rough : ∀ a ∈ callers c, |(rimLen x (B a) : ℝ) / P j - e (B a) (n (B a)) s'| ≤ d ∧
      ∀ w < rimLen x (B a), Rough c (P j) m x (B a) w → ∃ i ≤ n (B a), |(w : ℝ) / P j - e (B a) i s'| ≤ d := fun a ha => by
    have := birth_facts hx.draft hx.code ha
    rw [hB a ha] at this
    exact g1 _ this.1 this.2
  -- the slot of the place θ
  have place : ∀ q : I, e (B q.1) q.2 s' + (3/2) * d < (⌊θ (B q.1) q.2 * P j⌋₊ : ℝ) / P j ∧ (⌊θ (B q.1) q.2 * P j⌋₊ : ℝ) / P j < e (B q.1) (q.2 + 1) s' - (3/2) * d := by
    intro q
    have a1 := Nat.floor_le (mul_nonneg (θ0 (B q.1) q.2).le hP0.le)
    have a2 := Nat.lt_floor_add_one (θ (B q.1) q.2 * P j)
    have a3 : (⌊θ (B q.1) q.2 * P j⌋₊ : ℝ) / P j ≤ θ (B q.1) q.2 := (div_le_iff₀ hP0).2 a1
    have a4 : θ (B q.1) q.2 < (⌊θ (B q.1) q.2 * P j⌋₊ : ℝ) / P j + 1 / P j := by rw [← add_div]; exact (lt_div_iff₀ hP0).2 a2
    have a5 := hdθ q
    constructor <;> linarith [a5.1, a5.2]
  -- nothing rough between a slot of the cell and the place
  have clear : ∀ q : I, ∀ v : ℕ, e (B q.1) q.2 s' + 2 * d < (v : ℝ) / P j → (v : ℝ) / P j < e (B q.1) (q.2 + 1) s' - 2 * d → ∀ w,
      min v ⌊θ (B q.1) q.2 * P j⌋₊ ≤ w + C' → w ≤ max v ⌊θ (B q.1) q.2 * P j⌋₊ + C' → ¬ Rough c (P j) m x (B q.1) w := by
    intro q v h1 h2 w h3 h4
    have a1 := place q
    refine no_rough (e := fun i => e (B q.1) i s') hP0 (order _) hC hd0 (rough _ q.1.2).1 (rough _ q.1.2).2 q.2.2 ?_ ?_ h3 h4
    · rcases min_choice v ⌊θ (B q.1) q.2 * P j⌋₊ with h | h <;> rw [h]
      · linarith
      · exact a1.1
    · rcases max_choice v ⌊θ (B q.1) q.2 * P j⌋₊ with h | h <;> rw [h]
      · linarith
      · exact a1.2
  have inside : ∀ q : I, ∀ v : ℕ, (v : ℝ) / P j < e (B q.1) (q.2 + 1) s' - (3/2) * d → v < rimLen x (B q.1) := by
    intro q v h
    have a3 := ends_mono (e := fun i => e (B q.1) i s') (order _) (show q.2.val + 1 ≤ n (B q.1) from q.2.2) le_rfl
    have a4 := (abs_le.1 (rough _ q.1.2).1).1
    have : (v : ℝ) / P j < rimLen x (B q.1) / P j := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hP0).1 this
  -- who may take a slot
  have may : ∀ q : I, ∀ v : ℕ, e (B q.1) q.2 s' + 2 * d < (v : ℝ) / P j → (v : ℝ) / P j < e (B q.1) (q.2 + 1) s' - 2 * d →
      (May x (B q.1) q.1 v ↔ q.2.val ∈ E q.1) := by
    intro q v h1 h2
    have a1 := g3 q
    have a2 := clear q v h1 h2
    have a3 := may_smooth (c := c) (P := P j) (m := m) (x := x) q.1.2 (v := min v ⌊θ (B q.1) q.2 * P j⌋₊) (v' := max v ⌊θ (B q.1) q.2 * P j⌋₊) min_le_max
    rw [hB _ q.1.2] at a1 a3
    have a4 := a1 (inside q _ (place q).2)
    have a5 := a3 fun w h3 h4 => a2 w (by omega) (by omega)
    have a6 : May x (B q.1) q.1 v ↔ May x (B q.1) q.1 ⌊θ (B q.1) q.2 * P j⌋₊ := by
      rcases le_total v ⌊θ (B q.1) q.2 * P j⌋₊ with h | h
      · rwa [min_eq_left h, max_eq_right h] at a5
      · rw [min_eq_right h, max_eq_left h] at a5; exact a5.symm
    rw [a6, a4]
    exact ⟨fun h => ⟨q.1.2, q.2.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  refine ⟨fun b hb hb' => ((g1 b hb hb').1).trans (by linarith), ?_, ?_, ?_⟩
  · intro a ha v _ i hi h1 h2
    rw [hB a ha] at hi h1 h2 ⊢
    exact may ⟨⟨a, ha⟩, ⟨i, hi⟩⟩ v (by dsimp only; linarith) (by dsimp only; linarith)
  · intro a hl
    have ha := hl.1
    have h1 := g2 a hl
    rw [hB a ha] at h1 ⊢
    by_contra hno
    push Not at hno
    have hsub : {v | May x (B a) a v} ⊆ ⋃ l ∈ Finset.range (n (B a) + 1), {v : ℕ | |(v : ℝ) / P j - e (B a) l s'| ≤ 2 * d} := by
      intro v hv
      by_contra h
      simp only [mem_iUnion, not_exists, Finset.mem_range, mem_ofPred_eq] at h
      have h2 := (abs_le.1 (rough a ha).1).2
      have h3 : (v : ℝ) / P j < rimLen x (B a) / P j := (div_lt_div_iff_of_pos_right hP0).2 (by exact_mod_cast may_lt hv)
      obtain ⟨i, hi, h4, h5⟩ := find_cell (e := fun i => e (B a) i s') (n := n (B a)) (t := 2 * d) (y := (v : ℝ) / P j) ((he _).2 s' q0).1 (by positivity)
        (by linarith) (by positivity) fun l hl => h l (by omega)
      exact hno i hi ((may ⟨⟨a, ha⟩, ⟨i, hi⟩⟩ v h4 h5).1 hv)
    have hfin : (⋃ l ∈ Finset.range (n (B a) + 1), {v : ℕ | |(v : ℝ) / P j - e (B a) l s'| ≤ 2 * d}).Finite :=
      (Finset.finite_toSet _).biUnion fun l _ => (near_count hP0 (by positivity)).1
    have h2 : (({v | May x (B a) a v} : Set ℕ).ncard : ℝ) ≤ (n (B a) + 1 : ℝ) * (2 * (2 * d) * P j + 1) := by
      have b1 := (Set.ncard_le_ncard hsub hfin).trans (Finset.set_ncard_biUnion_le _ _)
      calc _ ≤ ((∑ l ∈ Finset.range (n (B a) + 1), ({v : ℕ | |(v : ℝ) / P j - e (B a) l s'| ≤ 2 * d} : Set ℕ).ncard : ℕ) : ℝ) := by exact_mod_cast b1
        _ ≤ ∑ l ∈ Finset.range (n (B a) + 1), (2 * (2 * d) * P j + 1) := by
            push_cast
            exact Finset.sum_le_sum fun l _ => (near_count hP0 (by positivity)).2
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h3 : 2 * (2 * d) * P j + 1 ≤ (4 * d + d) * P j := by
      have := (div_le_iff₀ hP0).1 h1P
      nlinarith
    have h4 := hdη ⟨a, ha⟩
    have h5 : (n (B a) + 1 : ℝ) * (2 * (2 * d) * P j + 1) ≤ (n (B a) + 1 : ℝ) * (4 * d + d) * P j := by
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ n (B a) + 1 by positivity)
      linarith
    have h6 := mul_lt_mul_of_pos_right h4 hP0
    dsimp only at h6
    linarith
  · intro τ ζ hζ
    have hcut : ∀ a (hl : Loose c x a), ∃ h : ζ a < n (B a), cut ζ ⟨a, hl.1⟩ = ⟨ζ a, h⟩ := fun a hl => by
      have h := (hζ a hl).2.1
      rw [hB a hl.1] at h
      exact ⟨h, dite_eq_left h⟩
    have hΘ : ∀ a (hl : Loose c x a), Θ (cut ζ) a = θ (B a) (ζ a) := fun a hl => by
      obtain ⟨h, h'⟩ := hcut a hl
      simp only [Θ]
      rw [dite_eq_left hl.1, h']
    have F1 : Fits c x τ := by
      intro a hl
      obtain ⟨-, h2, h3, h4, h5⟩ := hζ a hl
      rw [hB a hl.1] at h2 h4 h5 ⊢
      exact (may ⟨⟨a, hl.1⟩, ⟨ζ a, h2⟩⟩ (τ a) (by dsimp only; linarith) (by dsimp only; linarith)).2 h3
    have F2 : Fits c x fun a => ⌊Θ (cut ζ) a * P j⌋₊ := by
      intro a hl
      obtain ⟨-, h2, h3, h4, h5⟩ := hζ a hl
      rw [hB a hl.1] at h2
      obtain ⟨_, h6, h7⟩ := h3
      have a1 := g3 ⟨⟨a, hl.1⟩, ⟨ζ a, h2⟩⟩
      dsimp only at a1 ⊢
      rw [hΘ a hl]
      refine (a1 ?_).2 h7
      rw [hB a hl.1]
      exact inside ⟨⟨a, hl.1⟩, ⟨ζ a, h2⟩⟩ _ (place ⟨⟨a, hl.1⟩, ⟨ζ a, h2⟩⟩).2
    rw [hS (P j) (hP j) m x hx.draft hx.code (hA (P j) (hP j) m x hx.draft hx.code) τ _ F1 F2 ?_]
    · exact g4 (cut ζ) F2
    · intro a hl w hw
      obtain ⟨-, h2, h3, h4, h5⟩ := hζ a hl
      rw [hB a hl.1] at h2 h4 h5 hw
      rw [hΘ a hl]
      by_contra hno
      rw [not_or, not_lt, not_lt] at hno
      exact clear ⟨⟨a, hl.1⟩, ⟨ζ a, h2⟩⟩ (τ a) (by dsimp only; linarith) (by dsimp only; linarith) w hno.1 hno.2 hw

end CriticalFK.P1925
#print axioms CriticalFK.P1925.cells
