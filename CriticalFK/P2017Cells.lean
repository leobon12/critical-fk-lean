import CriticalFK.P2017Near

/-! P2017. From finitely many combinations for the rough places near a typical scale to the ends of the cells. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2017
open I01 P1402 P1893 P1957 P1986
open P1302 (callers readsTarget)
open P1925 (Good NearAt OneKind Rough May)

variable {c : FiniteChartCode} {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {σ : List (List F14.Side)} {s : ChartScales}

theorem form_sub (v v' : Ix c → ℤ) (s : ChartScales) : form c (v - v') s = form c v s - form c v' s := by
  simp only [form, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem form_zero (s : ChartScales) : form c 0 s = 0 := by simp [form]

/-- **Two combinations are equal or differ at a typical scale.** -/
theorem form_inj (hs : Generic c s) {v v' : Ix c → ℤ} (h : form c v s = form c v' s) : v = v' := by
  by_contra hn
  have h0 : form c (v - v') s = 0 := by rw [form_sub, h, sub_self]
  set w := v - v' with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 hn
  refine hs.sizes (fun q => w (.inl q)) (fun i a => w (.inr (i, a))) ?_ 0 ?_
  · by_contra hn
    push Not at hn
    refine hw0 (funext ?_)
    rintro (q | ⟨i, a⟩)
    · exact congrFun hn.1 q
    · exact congrFun (congrFun hn.2 i) a
  · unfold form at h0
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
    simpa [lims] using h0

/-- The combinations between 0 and the rim, in their order at s. -/
theorem sorted (hs : Generic c s) (v0 : Ix c → ℤ) (h0 : 0 < form c v0 s) (D : Finset (Ix c → ℤ)) :
    ∃ (n : ℕ) (u : ℕ → Ix c → ℤ), 0 < n ∧ u 0 = 0 ∧ u n = v0 ∧ (∀ i < n, form c (u i) s < form c (u (i + 1)) s) ∧
      ∀ v ∈ D, form c v s < 0 ∨ form c v0 s < form c v s ∨ ∃ i ≤ n, u i = v := by
  set W : Finset (Ix c → ℤ) := (insert 0 (insert v0 D)).filter fun v => 0 ≤ form c v s ∧ form c v s ≤ form c v0 s with hW
  have w0 : (0 : Ix c → ℤ) ∈ W := Finset.mem_filter.2 ⟨by simp, by rw [form_zero]; exact ⟨le_rfl, h0.le⟩⟩
  have w1 : v0 ∈ W := Finset.mem_filter.2 ⟨by simp, h0.le, le_rfl⟩
  set S := W.image fun v => form c v s with hS
  have s0 : (0 : ℝ) ∈ S := Finset.mem_image.2 ⟨0, w0, form_zero s⟩
  have s1 : form c v0 s ∈ S := Finset.mem_image.2 ⟨v0, w1, rfl⟩
  have hcard : 1 < S.card := Finset.one_lt_card.2 ⟨_, s0, _, s1, h0.ne⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  let f := S.orderEmbOfFin hn
  have hf : ∀ i, ∃ v ∈ W, form c v s = f i := fun i => Finset.mem_image.1 (S.orderEmbOfFin_mem hn i)
  choose g g1 g2 using hf
  have gi : ∀ v ∈ W, ∃ i, g i = v := fun v hv => by
    have : form c v s ∈ range f := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨v, hv, rfl⟩)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, form_inj hs ((g2 i).trans hi)⟩
  refine ⟨n, fun i => if h : i < n + 1 then g ⟨i, h⟩ else 0, by omega, ?_, ?_, fun i hi => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi⟩ := gi 0 w0
    simp only [Nat.succ_pos, dite_true]
    refine form_inj hs (le_antisymm ?_ ?_)
    · rw [← hi, g2, g2]; exact f.monotone (Fin.zero_le i)
    · rw [form_zero]; exact (Finset.mem_filter.1 (g1 _)).2.1
  · obtain ⟨i, hi⟩ := gi v0 w1
    simp only [Nat.lt_succ_self, dite_true]
    refine form_inj hs (le_antisymm (Finset.mem_filter.1 (g1 _)).2.2 ?_)
    rw [← hi, g2, g2]; exact f.monotone (Fin.le_last i)
  · dsimp only
    rw [dite_eq_left (show i < n + 1 by omega), dite_eq_left (show i + 1 < n + 1 by omega), g2, g2]
    exact f.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  · rcases lt_or_ge (form c v s) 0 with h | h
    · exact .inl h
    rcases lt_or_ge (form c v0 s) (form c v s) with h' | h'
    · exact .inr (.inl h')
    obtain ⟨i, hi⟩ := gi v (Finset.mem_filter.2 ⟨by simp [hv], h, h'⟩)
    exact .inr (.inr ⟨i, by omega, by dsimp only; rw [dite_eq_left i.2]; exact hi⟩)

theorem ev_callers {α : Type*} {l : Filter α} {p : S12.Address → α → Prop} (h : ∀ b ∈ callers c, ∀ᶠ z in l, p b z) :
    ∀ᶠ z in l, ∀ b ∈ callers c, p b z := by
  have := (Filter.eventually_all_finset (callers c).toFinset).2 fun b hb => h b (List.mem_toFinset.1 hb)
  exact this.mono fun z hz b hb => hz b (List.mem_toFinset.2 hb)

/-- What `RoughNear` says of one chart, for given cells. -/
def Fine (c : FiniteChartCode) (P : ℕ → ℝ) (n : S12.Address → ℕ) (e : S12.Address → ℕ → ChartScales → ℝ) (η : ℝ) (s : ChartScales) (δ : ℝ) (z : Pt) : Prop :=
  (∀ b ∈ callers c, poolBirth z.2.2 b = b → |(P1751.rimLen z.2.2 b : ℝ) / P z.1 - e b (n b) s| ≤ δ ∧
    ∀ w < P1751.rimLen z.2.2 b, Rough c (P z.1) z.2.1 z.2.2 b w → ∃ i ≤ n b, |(w : ℝ) / P z.1 - e b i s| ≤ δ) ∧
  ∀ a, Loose c z.2.2 a → η * P z.1 ≤ ({v | May z.2.2 (poolBirth z.2.2 a) a v}.ncard : ℝ)

/-- **From combinations to cells.** -/
theorem cells_of (hc : c.Separable) (h1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) (hs : Generic c s) (h0 : ∀ᶠ s' in 𝓝 s, AllCalm c s')
    (rim : ∀ b ∈ callers c, ∃ d : Dat c, 0 < form c d.2.1 s ∧ ∀ᶠ z in L c bound P ok σ s, poolBirth z.2.2 b = b →
      (P1751.rimLen z.2.2 b : ℤ) = val c P d z)
    (rough : ∀ b ∈ callers c, ∃ D : Finset (Dat c), ∀ᶠ z in L c bound P ok σ s, poolBirth z.2.2 b = b → ∀ w < P1751.rimLen z.2.2 b,
      Rough c (P z.1) z.2.1 z.2.2 b w → ∃ d ∈ D, (w : ℤ) = val c P d z)
    {η : ℝ} (hη : 0 < η) (room : ∀ᶠ z in L c bound P ok σ s, ∀ a, Loose c z.2.2 a → η * P z.1 ≤ ({v | May z.2.2 (poolBirth z.2.2 a) a v}.ncard : ℝ)) :
    ∃ (V : Set ChartScales) (n : S12.Address → ℕ) (e : S12.Address → ℕ → ChartScales → ℝ) (η : ℝ), IsOpen V ∧ s ∈ V ∧ 0 < η ∧
    (∀ b i, ContinuousOn (e b i) V) ∧ (∀ b, 0 < n b ∧ ∀ s' ∈ V, e b 0 s' = 0 ∧ ∀ i < n b, e b i s' < e b (i + 1) s') ∧
    ∀ s' ∈ V, ∀ δ > 0, ∀ᶠ z in L c bound P ok σ s', Fine c P n e η s' δ z := by
  choose! d0 r1 r2 using rim
  choose! D r3 using rough
  have hsort := fun b (hb : b ∈ callers c) => sorted hs (d0 b).2.1 (r1 b hb) ((D b).image fun d => d.2.1)
  choose! n u u1 u2 u3 u4 u5 using hsort
  have cf : ∀ v, ContinuousAt (form c v) s := form_cont h0.self_of_nhds
  -- the order near s
  have o1 : ∀ᶠ s' in 𝓝 s, ∀ b ∈ callers c, (∀ i ∈ Finset.range (n b), form c (u b i) s' < form c (u b (i + 1)) s') ∧
      ∀ d ∈ D b, form c d.2.1 s' < 0 ∨ form c (d0 b).2.1 s' < form c d.2.1 s' ∨ ∃ i ≤ n b, u b i = d.2.1 := by
    refine ev_callers fun b hb => ((Filter.eventually_all_finset _).2 fun i hi => ?_).and ((Filter.eventually_all_finset _).2 fun d hd => ?_)
    · exact (cf _).eventually_lt (cf _) (u4 b hb i (Finset.mem_range.1 hi))
    · rcases u5 b hb _ (Finset.mem_image_of_mem _ hd) with h | h | h
      · exact ((cf _).eventually_lt continuousAt_const h).mono fun _ h => .inl h
      · exact ((cf _).eventually_lt (cf _) h).mono fun _ h => .inr (.inl h)
      · exact .of_forall fun _ => .inr (.inr h)
  obtain ⟨V1, v1, v2, v3⟩ := L_open ((ev_callers r2).and ((ev_callers r3).and room))
  obtain ⟨V, v4, v5, v6⟩ := mem_nhds_iff.1 (inter_mem (h0.and o1) (v1.mem_nhds v2))
  refine ⟨V, fun b => if b ∈ callers c then n b else 1, fun b i => if b ∈ callers c then form c (u b i) else fun _ => i, η, v5, v6, hη, fun b i => ?_, fun b => ?_, fun s' hs' δ hδ => ?_⟩
  · by_cases hb : b ∈ callers c <;> simp only [hb, ite_true, ite_false]
    · exact fun s' hs' => (form_cont (v4 hs').1.1 _).continuousWithinAt
    · exact continuousOn_const
  · by_cases hb : b ∈ callers c <;> simp only [hb, ite_true, ite_false]
    · refine ⟨u1 b hb, fun s' hs' => ⟨by rw [u2 b hb, form_zero], fun i hi => ((v4 hs').1.2 b hb).1 i (Finset.mem_range.2 hi)⟩⟩
    · exact ⟨one_pos, fun s' _ => ⟨by simp, fun i _ => by push_cast; linarith⟩⟩
  · obtain ⟨⟨k1, k2⟩, k3⟩ := v4 hs'
    have lm := fun d => val_lim (bound := bound) (ok := ok) (σ := σ) hc h1 hP k1 d
    have cl : ∀ d : Dat c, ∀ᶠ z in L c bound P ok σ s', |(val c P d z : ℝ) / P z.1 - form c d.2.1 s'| ≤ δ := fun d =>
      (Metric.tendsto_nhds.1 (lm d) δ hδ).mono fun z hz => by rw [Real.dist_eq] at hz; exact hz.le
    have e1 : ∀ᶠ z in L c bound P ok σ s', ∀ b ∈ callers c, |(val c P (d0 b) z : ℝ) / P z.1 - form c (d0 b).2.1 s'| ≤ δ ∧
        ∀ d ∈ D b, 0 ≤ val c P d z → val c P d z < val c P (d0 b) z → ∃ i ≤ n b, |(val c P d z : ℝ) / P z.1 - form c (u b i) s'| ≤ δ := by
      refine ev_callers fun b hb => (cl _).and ((Filter.eventually_all_finset _).2 fun d hd => ?_)
      rcases (k2 b hb).2 d hd with h | h | ⟨i, hi, h⟩
      · filter_upwards [(lm d).eventually (gt_mem_nhds h)] with z hz h2
        have hp : 0 < P z.1 := by linarith [h1 z.1]
        have : (0 : ℝ) ≤ val c P d z := by exact_mod_cast h2
        exact absurd hz (not_lt.2 (by positivity))
      · filter_upwards [(lm (d0 b)).eventually_lt (lm d) h] with z hz _ h3
        have hp : 0 < P z.1 := by linarith [h1 z.1]
        rw [div_lt_div_iff_of_pos_right hp] at hz
        have : val c P (d0 b) z < val c P d z := by exact_mod_cast hz
        omega
      · filter_upwards [cl d] with z hz _ _ using ⟨i, hi, by rw [h]; exact hz⟩
    filter_upwards [e1, v3 s' k3] with z e1 ⟨g1, g2, g3⟩
    refine ⟨fun b hb hf => ?_, g3⟩
    simp only [hb, ite_true]
    have g1 := g1 b hb hf
    have g4 : (P1751.rimLen z.2.2 b : ℝ) = val c P (d0 b) z := by exact_mod_cast g1
    refine ⟨by rw [u3 b hb, g4]; exact (e1 b hb).1, fun w hw hR => ?_⟩
    obtain ⟨d, hd, e⟩ := g2 b hb hf w hw hR
    have g5 : (w : ℝ) = val c P d z := by exact_mod_cast e
    rw [g5]
    exact (e1 b hb).2 d hd (by omega) (by omega)

end CriticalFK.P2017
