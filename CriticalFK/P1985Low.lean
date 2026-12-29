import CriticalFK.P1985Walk
import CriticalFK.P1956Word

/-! P1985: a word with prescribed end point: a fixed nonzero combination of the least values of its two sides lies in a narrow window with small
probability, uniformly in the end point and in the place of the window. Cut off short words at both ends: the least values lie between them, so
they move with the end point of the first word; this end point is spread out. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P1985
open P33 P1956

theorem end_mass (n : ℕ) (z : ℤ × ℤ) : words n {v | S12.integerEndpoint v = z} = S12.endpointLaw n {z} := by
  rw [S12.endpointLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]; rfl

/-- The end point of a word of macroscopic length meets a narrow strip with small probability. -/
theorem strip (e : Fin 2 → ℝ) (he : e ≠ 0) {θ A ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) : ∃ η P₀ : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ,
    θ * F05.peelingTime P ≤ n → (n : ℝ) ≤ A * F05.peelingTime P → ∀ x : ℝ, words n {v | |∑ a, e a * (pos v a n / P) + x| < η} ≤ ENNReal.ofReal ε := by
  obtain ⟨B, P₁, hB, H1⟩ := P1406.walk_tail A (ε / 2) (by positivity)
  obtain ⟨C, hC, H2⟩ := P1427.endpointLaw_le hθ
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 he
  have ha₀ : 0 < |e a₀| := abs_pos.2 ha₀
  have hB0 : 0 < B := by linarith
  let η := ε * |e a₀| / (18 * B * C)
  have hη : 0 < η := by positivity
  refine ⟨η, max P₁ (|e a₀| / η), hη, fun P hP h1 n hn hn' x => ?_⟩
  have hP0 : 0 < P := by linarith
  have g2 : 1 ≤ η * P / |e a₀| := by
    have := (le_max_right _ _).trans hP
    rw [div_le_iff₀ hη] at this
    rw [le_div_iff₀ ha₀]; linarith
  let b₀ : Fin 2 := 1 - a₀
  let g : ℤ → ℤ → ℤ × ℤ := fun t y => if a₀ = 0 then (y, t) else (t, y)
  let I := Finset.Icc ⌈-(B * P)⌉ ⌊B * P⌋
  let q : ℤ → ℝ := fun t => -(x * P + e b₀ * t) / e a₀
  let J : ℤ → Finset ℤ := fun t => Finset.Icc ⌈q t - η * P / |e a₀|⌉ ⌊q t + η * P / |e a₀|⌋
  let S : Finset (ℤ × ℤ) := I.biUnion fun t => (J t).image (g t)
  have hcard : (S.card : ℝ) ≤ 9 * B * (η * P / |e a₀|) * P := by
    have c1 : ∀ t ∈ I, ((((J t).image (g t)).card : ℕ) : ℝ) ≤ 3 * (η * P / |e a₀|) := fun t _ => by
      refine le_trans (by exact_mod_cast Finset.card_image_le) ((window_card _ _ (by linarith)).trans (by linarith))
    have c2 : (I.card : ℝ) ≤ 3 * (B * P) := by
      have : 1 ≤ B * P := by nlinarith
      exact (window_card _ _ (by linarith)).trans (by linarith)
    calc (S.card : ℝ) ≤ ∑ t ∈ I, (((J t).image (g t)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ I, 3 * (η * P / |e a₀|) := Finset.sum_le_sum c1
      _ = I.card * (3 * (η * P / |e a₀|)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (B * P) * (3 * (η * P / |e a₀|)) := by gcongr
      _ = _ := by ring
  have hsub : {v : Fin n → S08.RawMove | |∑ a, e a * (pos v a n / P) + x| < η} ⊆
      {v | S12.integerEndpoint v ∈ P1406.farEnds (B * P)} ∪ ⋃ y ∈ S, {v | S12.integerEndpoint v = y} := by
    intro v hv
    by_cases hf : S12.integerEndpoint v ∈ P1406.farEnds (B * P)
    · exact Or.inl hf
    refine Or.inr (mem_iUnion₂.2 ⟨_, ?_, rfl⟩)
    have hv : |∑ a, e a * (pos v a n / P) + x| < η := hv
    set y := S12.integerEndpoint v
    simp only [P1406.farEnds, mem_ofPred_eq, not_or, not_lt] at hf
    simp only [pos_end] at hv
    let t : ℤ := if a₀ = 0 then y.2 else y.1
    let u : ℤ := if a₀ = 0 then y.1 else y.2
    have hy : g t u = y := by simp only [g, t, u]; split_ifs <;> rfl
    have ht : |(t:ℝ)| ≤ B * P := by simp only [t]; split_ifs; exacts [hf.2, hf.1]
    have hs : (∑ a, e a * (cor y a / P) + x) * P = e a₀ * (u - q t) := by
      have : e a₀ * (u - q t) = e a₀ * u + (x * P + e b₀ * t) := by
        simp only [q]; have := abs_pos.1 ha₀; field_simp; ring
      rw [this, Fin.sum_univ_two]
      have h2 : a₀ = 0 ∨ a₀ = 1 := by fin_cases a₀ <;> simp
      rcases h2 with h2 | h2 <;> simp [b₀, t, u, cor, h2] <;> field_simp <;> ring
    have hu : |(u:ℝ) - q t| < η * P / |e a₀| := by
      rw [lt_div_iff₀ ha₀, mul_comm, ← abs_mul, ← hs, abs_mul, abs_of_pos hP0]
      exact mul_lt_mul_of_pos_right hv hP0
    have hu := abs_lt.1 hu
    have ht := abs_le.1 ht
    refine Finset.mem_biUnion.2 ⟨t, Finset.mem_Icc.2 ⟨Int.ceil_le.2 ht.1, Int.le_floor.2 ht.2⟩, Finset.mem_image.2 ⟨u, ?_, hy⟩⟩
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h3 : words n {v | S12.integerEndpoint v ∈ P1406.farEnds (B * P)} ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans (le_of_eq ?_) (H1 P ((le_max_left _ _).trans hP) h1 n hn')
    rw [S12.endpointLaw, Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]; rfl
  have h4 : words n (⋃ y ∈ S, {v | S12.integerEndpoint v = y}) ≤ ENNReal.ofReal (ε / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y _ => (end_mass n y).le.trans (H2 P h1 n hn y)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (S.card : ℝ) * (C / P ^ 2) ≤ 9 * B * (η * P / |e a₀|) * P * (C / P ^ 2) := by gcongr
      _ = ε / 2 := by simp only [η]; field_simp; ring
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Side a after j steps of a list of moves. -/
def listPos (w : List S08.RawMove) (a : Fin 2) (j : ℕ) : ℝ := cor (I01.wordEndpoint (w.take j)) a

/-- m is the least value of side a. -/
def IsLow (w : List S08.RawMove) (a : Fin 2) (m : ℝ) : Prop := (∃ j ≤ w.length, listPos w a j = m) ∧ ∀ j ≤ w.length, m ≤ listPos w a j

/-- The combination of the least values lies in the window. -/
def Rel (e : Fin 2 → ℝ) (P η x : ℝ) (w : List S08.RawMove) : Prop :=
  ∃ m : Fin 2 → ℝ, (∀ a, IsLow w a (m a)) ∧ |∑ a, e a * (m a / P) + x| < η

theorem listPos_ofFn {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) {j : ℕ} (hj : j ≤ n) : listPos (List.ofFn v) a j = pos v a j := by
  have e : (List.ofFn v).take j = List.ofFn (takePrefix hj v) := by
    refine List.ext_getElem (by simp [hj]) fun i h1 h2 => ?_
    simp [takePrefix]
  rw [listPos, e, P1297.wordEndpoint_ofFn, ← pos_end]
  unfold pos; rw [wordVector_prefix hj v le_rfl]

theorem low_ofFn {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) (m : ℝ) :
    IsLow (List.ofFn v) a m ↔ (∃ j ≤ n, pos v a j = m) ∧ ∀ j ≤ n, m ≤ pos v a j := by
  unfold IsLow; rw [List.length_ofFn]
  refine and_congr (exists_congr fun j => and_congr_right fun hj => by rw [listPos_ofFn v a hj]) (forall₂_congr fun j hj => by rw [listPos_ofFn v a hj])

theorem rest_mass {δ C P : ℝ} (H : ∀ n : ℕ, δ * F05.peelingTime P ≤ n → ∀ z : ℤ × ℤ, S12.endpointLaw n {z} ≤ ENNReal.ofReal (C / P ^ 2))
    {r : ℕ} (hr : δ * F05.peelingTime P ≤ r) (z y : ℤ × ℤ) : words r {v | y + S12.integerEndpoint v = z} ≤ ENNReal.ofReal (C / P ^ 2) := by
  have e : {v : Fin r → S08.RawMove | y + S12.integerEndpoint v = z} = {v | S12.integerEndpoint v = z - y} := by
    ext v; exact ⟨fun h => eq_sub_of_add_eq' h, fun h => by change y + _ = z; rw [show S12.integerEndpoint v = z - y from h]; abel⟩
  rw [e, end_mass]; exact H r hr _

/-- The least value is taken near the beginning. -/
theorem low_early {N r k : ℕ} (a : Fin 2) (z : ℤ × ℤ) {q p : ℝ≥0∞} (hq : ∀ y, words r {v | y + S12.integerEndpoint v = z} ≤ q)
    (hp : words N (Early N k a 1) ≤ p) (hk : k ≤ N) :
    words (N + r) {v | S12.integerEndpoint v = z ∧ ∃ j ≤ k, ∀ i ≤ N + r, pos v a j ≤ pos v a i} ≤ q * p := by
  refine (split_first _ (Early N k a 1) (fun u v h => ?_) fun u _ => ?_).trans (mul_le_mul_right hp _)
  · obtain ⟨-, j, hj, h⟩ := h
    refine ⟨j, hj, fun i hi => ?_⟩
    have := h i (by omega)
    rw [pos_append_left u v a (hj.trans hk), pos_append_left u v a hi] at this
    simpa using this
  · refine (measure_mono fun v hv => ?_).trans (hq (S12.integerEndpoint u))
    have := hv.1; rw [endpoint_append] at this; exact this

/-- The least value is taken near the end. -/
theorem low_late {N r k : ℕ} (a : Fin 2) (z : ℤ × ℤ) {q p : ℝ≥0∞} (hq : ∀ y, words r {v | y + S12.integerEndpoint v = z} ≤ q)
    (hp : words N (Early N k a (-1)) ≤ p) (hk : k ≤ N) :
    words (r + N) {v | S12.integerEndpoint v = z ∧ ∃ j ≤ r + N, r + N - k ≤ j ∧ ∀ i ≤ r + N, pos v a j ≤ pos v a i} ≤ q * p := by
  have hrev : words N {v | v ∘ Fin.rev ∈ Early N k a (-1)} = words N (Early N k a (-1)) := by
    conv_rhs => rw [show words N = (words N).map (fun v => v ∘ Fin.rev) from (word_rev tail N).symm]
    rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]; rfl
  have prev : ∀ (v : Fin N → S08.RawMove) {j : ℕ}, j ≤ N → pos (v ∘ Fin.rev) a (N - j) = pos v a N - pos v a j := fun v j hj => by
    unfold pos; rw [wordVector_rev v hj]; split_ifs <;> rfl
  refine (split_second _ {v | v ∘ Fin.rev ∈ Early N k a (-1)} (fun u v h => ?_) fun v _ => ?_).trans (mul_le_mul_right (hrev.le.trans hp) _)
  · obtain ⟨-, j, hj, hj', h⟩ := h
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
    refine ⟨N - l, by omega, fun i hi => ?_⟩
    have h1 := h (r + (N - i)) (by omega)
    rw [pos_append_right, pos_append_right] at h1
    have h2 := prev v (show N - i ≤ N by omega)
    rw [show N - (N - i) = i by omega] at h2
    rw [prev v (by omega), h2]
    push_cast; linarith
  · refine (measure_mono fun u hu => ?_).trans (hq (S12.integerEndpoint v))
    have := hu.1; rw [endpoint_append, add_comm] at this; exact this

/-- The least values are taken in the middle. -/
theorem low_middle {k M : ℕ} (e : Fin 2 → ℝ) (P η x : ℝ) (z : ℤ × ℤ) {q p : ℝ≥0∞} (hq : ∀ y, words k {v | y + S12.integerEndpoint v = z} ≤ q)
    (hp : ∀ x, words k {v | |∑ a, (-e a) * (pos v a k / P) + x| < η} ≤ p) :
    words (k + (M + k)) {v | S12.integerEndpoint v = z ∧ ∃ m : Fin 2 → ℝ, (∀ a, (∃ j, k ≤ j ∧ j ≤ k + M ∧ pos v a j = m a) ∧
      ∀ i ≤ k + (M + k), m a ≤ pos v a i) ∧ |∑ a, e a * (m a / P) + x| < η} ≤ q * p := by
  let Lo (w : Fin M → S08.RawMove) (g : Fin 2 → ℝ) : Prop := ∀ a, (∃ i ≤ M, pos w a i = g a) ∧ ∀ i ≤ M, g a ≤ pos w a i
  let V : Set (Fin (M + k) → S08.RawMove) := {ρ | ∃ w b, ρ = Fin.append w b ∧ ∃ g, Lo w g ∧
    |∑ a, e a * ((cor z a - (pos w a M + pos b a k) + g a) / P) + x| < η}
  have hV : words (M + k) V ≤ p := by
    refine (split_first V univ (q := p) (fun _ _ _ => trivial) fun w _ => ?_).trans (by have := words_probability M; rw [measure_univ, mul_one])
    by_cases hw : ∃ g, Lo w g
    · obtain ⟨g, hg⟩ := hw
      refine (measure_mono fun b hb => ?_).trans (hp (∑ a, e a * ((cor z a - pos w a M + g a) / P) + x))
      obtain ⟨w', b', h1, g', hg', h2⟩ := hb
      have ew : w = w' := by funext i; simpa using congrFun h1 (Fin.castAdd k i)
      have eb : b = b' := by funext i; simpa using congrFun h1 (Fin.natAdd M i)
      subst ew eb
      have eg : g' = g := by
        funext a
        obtain ⟨⟨i, hi, h3⟩, h4⟩ := hg a
        obtain ⟨⟨i', hi', h3'⟩, h4'⟩ := hg' a
        exact le_antisymm (h3 ▸ h4' i hi) (h3' ▸ h4 i' hi')
      subst eg
      change |_| < η
      refine lt_of_eq_of_lt (congrArg _ ?_) h2
      rw [← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    · have : {b | Fin.append w b ∈ V} = ∅ := by
        ext b; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨w', b', h1, g, hg, -⟩
        have ew : w = w' := by funext i; simpa using congrFun h1 (Fin.castAdd k i)
        exact hw ⟨g, ew ▸ hg⟩
      rw [this, measure_empty]; exact zero_le
  refine (split_second _ V (fun u ρ h => ?_) fun ρ _ => ?_).trans (mul_le_mul_right hV _)
  · obtain ⟨h1, m, h2, h3⟩ := h
    obtain ⟨w, b, rfl⟩ : ∃ w b, ρ = Fin.append w b := ⟨fun i => ρ (Fin.castAdd k i), fun i => ρ (Fin.natAdd M i), Fin.append_castAdd_natAdd.symm⟩
    refine ⟨w, b, rfl, fun a => m a - pos u a k, fun a => ⟨?_, fun i hi => ?_⟩, ?_⟩
    · obtain ⟨⟨j, hj, hj', h4⟩, -⟩ := h2 a
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      refine ⟨i, by omega, ?_⟩
      rw [pos_append_right, pos_append_left w b a (by omega)] at h4
      linarith
    · have := (h2 a).2 (k + i) (by omega)
      rw [pos_append_right, pos_append_left w b a hi] at this
      linarith
    · refine lt_of_eq_of_lt (congrArg _ ?_) h3
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have h5 : cor z a = pos u a k + (pos w a M + pos b a k) := by
        rw [← pos_append_right w b a k, ← pos_append_right u (Fin.append w b) a (M + k), pos_end, h1]
      rw [h5]; congr 2; ring
  · refine (measure_mono fun u hu => ?_).trans (hq (S12.integerEndpoint ρ))
    have := hu.1; rw [endpoint_append, add_comm] at this; exact this

/-- One duration. -/
theorem low_event {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (e : Fin 2 → ℝ) (he : e ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ η P₀ : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P →
    ∀ n : ℕ, δ * F05.peelingTime P ≤ n → ∀ x z, event n (Rel e P η x) z ≤ ENNReal.ofReal (ε / P ^ 2) := by
  obtain ⟨C₁, hC₁, H1⟩ := P1427.endpointLaw_le (show 0 < δ / 4 by positivity)
  obtain ⟨θ, P₁, hθ, H2⟩ := early_small (ε := ε / (5 * C₁)) (s := δ / 4) (by positivity) (by positivity) (by linarith)
  let θ' := min (θ / 2) (δ / 8)
  have hθ' : 0 < θ' := by positivity
  have t1 : θ' ≤ θ / 2 := min_le_left _ _
  have t2 : θ' ≤ δ / 8 := min_le_right _ _
  obtain ⟨C₂, hC₂, H3⟩ := P1427.endpointLaw_le hθ'
  obtain ⟨η, P₂, hη, H4⟩ := strip (fun a => -e a) (fun h => he (by funext a; simpa using congrFun h a)) (A := 1) hθ' (show 0 < ε / (5 * C₂) by positivity)
  obtain ⟨P₃, H5⟩ := eventually_atTop.1 (P33.tendsto_peelingTime.eventually_ge_atTop (1 / θ'))
  refine ⟨η, max (max P₁ P₂) P₃, hη, fun P hP h1 n hn x z => ?_⟩
  have g1 := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have g2 := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have g3 := H5 P ((le_max_right _ _).trans hP)
  have hT := P1298.peelingTime_pos h1
  have hP0 : 0 < P := by linarith
  set T := F05.peelingTime P with hTd
  rw [div_le_iff₀ hθ'] at g3
  let k := ⌈θ' * T⌉₊
  have k1 : θ' * T ≤ k := Nat.le_ceil _
  have k2 : (k : ℝ) < θ' * T + 1 := Nat.ceil_lt_add_one (by positivity)
  let N := ⌈δ / 4 * T⌉₊
  have n1 : δ / 4 * T ≤ N := Nat.le_ceil _
  have n2 : (N : ℝ) < δ / 4 * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have t3 : θ' * T ≤ δ / 8 * T := by gcongr
  have t4 : θ' * T ≤ θ / 2 * T := by gcongr
  have hkN : k ≤ N := by
    have : (k:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNn : N ≤ n := by
    have : (N:ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h2k : k + k ≤ n := by
    have : (k:ℝ) + k ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hNn
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le h2k
  have hr1 : δ / 4 * T ≤ r := by
    have : (n:ℝ) = N + r := by rw [hr]; push_cast; ring
    linarith
  have hearly : ∀ (a : Fin 2) (σ : ℤ), (σ = 1 ∨ σ = -1) → words N (Early N k a σ) ≤ ENNReal.ofReal (ε / (5 * C₁)) := fun a σ hσ =>
    H2 P g1 h1 N k ((le_div_iff₀ hT).2 n1) ((div_le_iff₀ hT).2 (by linarith)) ((div_le_iff₀ hT).2 (by linarith)) a σ hσ
  have hq := rest_mass (H1 P h1) hr1 z
  have hq' := rest_mass (H3 P h1) k1 z
  have m1 : ENNReal.ofReal (C₁ / P ^ 2) * ENNReal.ofReal (ε / (5 * C₁)) = ENNReal.ofReal (ε / 5 / P ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have m2 : ENNReal.ofReal (C₂ / P ^ 2) * ENNReal.ofReal (ε / (5 * C₂)) = ENNReal.ofReal (ε / 5 / P ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  let E₁ (a : Fin 2) : Set (Fin n → S08.RawMove) := {v | S12.integerEndpoint v = z ∧ ∃ j ≤ k, ∀ i ≤ n, pos v a j ≤ pos v a i}
  let E₂ (a : Fin 2) : Set (Fin n → S08.RawMove) := {v | S12.integerEndpoint v = z ∧ ∃ j ≤ n, n - k ≤ j ∧ ∀ i ≤ n, pos v a j ≤ pos v a i}
  let E₃ : Set (Fin n → S08.RawMove) := {v | S12.integerEndpoint v = z ∧ ∃ m : Fin 2 → ℝ, (∀ a, (∃ j, k ≤ j ∧ j ≤ n - k ∧ pos v a j = m a) ∧
      ∀ i ≤ n, m a ≤ pos v a i) ∧ |∑ a, e a * (m a / P) + x| < η}
  have b1 : ∀ a, words n (E₁ a) ≤ ENNReal.ofReal (ε / 5 / P ^ 2) := by
    intro a
    have h := low_early a z hq (hearly a 1 (Or.inl rfl)) hkN
    rw [m1] at h
    simp only [E₁]; clear_value N; subst hr; exact h
  have b2 : ∀ a, words n (E₂ a) ≤ ENNReal.ofReal (ε / 5 / P ^ 2) := by
    intro a
    have h := low_late a z hq (hearly a (-1) (Or.inr rfl)) hkN
    rw [m1] at h
    have hr' : n = r + N := by omega
    simp only [E₂]; clear_value N; subst hr'; exact h
  have b3 : words n E₃ ≤ ENNReal.ofReal (ε / 5 / P ^ 2) := by
    have h := low_middle (M := M) e P η x z hq' (fun x' => H4 P g2 h1 k k1 (by nlinarith) x')
    rw [m2] at h
    have hM' : n = k + (M + k) := by omega
    have h6 : k + (M + k) - k = k + M := by omega
    simp only [E₃]; clear_value k; subst hM'; rw [h6]; exact h
  have hsub : {v : Fin n → S08.RawMove | S12.integerEndpoint v = z ∧ Rel e P η x (List.ofFn v)} ⊆ ((E₁ 0 ∪ E₁ 1) ∪ (E₂ 0 ∪ E₂ 1)) ∪ E₃ := by
    rintro v ⟨hz, m, h2, h3⟩
    simp only [low_ofFn] at h2
    by_cases c1 : ∃ a, v ∈ E₁ a
    · obtain ⟨a, ha⟩ := c1
      fin_cases a
      · exact Or.inl (Or.inl (Or.inl ha))
      · exact Or.inl (Or.inl (Or.inr ha))
    by_cases c2 : ∃ a, v ∈ E₂ a
    · obtain ⟨a, ha⟩ := c2
      fin_cases a
      · exact Or.inl (Or.inr (Or.inl ha))
      · exact Or.inl (Or.inr (Or.inr ha))
    push Not at c1 c2
    refine Or.inr ⟨hz, m, fun a => ⟨?_, (h2 a).2⟩, h3⟩
    obtain ⟨⟨j, hj, h4⟩, h5⟩ := h2 a
    refine ⟨j, ?_, ?_, h4⟩
    · by_contra h
      exact c1 a ⟨hz, j, by omega, fun i hi => by rw [h4]; exact h5 i hi⟩
    · by_contra h
      exact c2 a ⟨hz, j, hj, by omega, fun i hi => by rw [h4]; exact h5 i hi⟩
  unfold event
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (b1 0) (b1 1))) ((measure_union_le _ _).trans (add_le_add (b2 0) (b2 1))))) b3).trans (le_of_eq ?_)))
  have h7 : 0 ≤ ε / 5 / P ^ 2 := by positivity
  rw [← ENNReal.ofReal_add h7 h7, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) h7]
  congr 1; ring

/-- A bound for each duration gives a bound for the layer. -/
theorem layer_of_event {δ P b : ℝ} (hP : 1 < P) (_hb : 0 ≤ b) (Q : List S08.RawMove → Prop) (z : ℤ × ℤ)
    (h : ∀ n : ℕ, δ * F05.peelingTime P ≤ n → event n Q z ≤ ENNReal.ofReal (b / P ^ 2)) :
    layer P δ Q z ≤ ENNReal.ofReal (2 * Real.exp 2 * b * (F05.peelingTime P / P ^ 2)) := by
  have hT := P1431.one_lt_peeling hP
  have hP0 : 0 < P := by linarith
  calc layer P δ Q z ≤ ∑' n : ℕ, S13.positiveCountMass (F05.peelingTime P) n * ENNReal.ofReal (b / P ^ 2) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        split_ifs with h'
        · exact mul_le_mul_right (h n h') _
        · exact zero_le
    _ ≤ ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) * ENNReal.ofReal (b / P ^ 2) := by
        rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left (P1431.count_upper _ hT.le) _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **The least values of a sweep are spread out.** -/
theorem low_layer {δ : ℝ} (hδ : 0 < δ) (e : Fin 2 → ℝ) (he : e ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ η P₀ : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P →
    ∀ x z, layer P δ (Rel e P η x) z ≤ ENNReal.ofReal (ε * (F05.peelingTime P / P ^ 2)) := by
  obtain ⟨η, P₀, hη, H⟩ := low_event (lt_min hδ one_pos) (min_le_right _ _) e he (show 0 < ε / (2 * Real.exp 2) by positivity)
  refine ⟨η, P₀, hη, fun P hP h1 x z => ?_⟩
  have hT := P1298.peelingTime_pos h1
  refine (layer_of_event h1 (by positivity) _ z fun n hn => H P hP h1 n (le_trans (by gcongr; exact min_le_left _ _) hn) x z).trans (le_of_eq ?_)
  congr 1; field_simp

end CriticalFK.P1985
