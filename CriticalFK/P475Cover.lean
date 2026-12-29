import CriticalFK.P475Tower

/-! P475, part 19: **the stations cover the tree.** At every node countably many stations with disjoint events cover the event that the node exists. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked Node freshTreeUniforms RecursiveInput LaunchState cutReadout)
open S44 (levelLaw critLaw signedSample cutConst cutField inheritedConstant initialLaunch childLaunch branchInField)

/-- The child with a given label is found by a Borel rule: for each number `n` there is an event on which it is the child number `n`. -/
def Choosy (pk : Pick) : Prop := ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ l ∂ρ, 0 < l) → ∀ (μ : Measure S05.D) [IsFiniteMeasure μ], Near ρ μ →
  ∀ k, ∃ B : ℕ → Set Cs, (∀ n, MeasurableSet (B n)) ∧ (Pairwise fun n n' => Disjoint (B n) (B n')) ∧ ∀ᵐ p ∂(mkd μ).prod critLaw,
    (∀ n, p ∈ B n → ∃ ch, pk (cutReadout 2 p) k = some ch ∧ (cutReadout 2 p).exploration.offspring n = some ch) ∧
    ((pk (cutReadout 2 p) k).isSome → ∃ n, p ∈ B n)

theorem num_choosy (he : S44.CritMap_exists) : Choosy byNum := by
  intro ρ _ hρ μ _ hn k
  obtain ⟨D⟩ := exists_data he (mkd_marks (hn.ok hρ)) k
  refine ⟨fun n => if n = k then D.V else ∅, fun n => ?_, fun n n' h => ?_, ?_⟩
  · by_cases e : n = k
    · simp only [e, ite_true]; exact D.mV
    · simp only [e, ite_false]; exact MeasurableSet.empty
  · by_cases e : n = k
    · have e' : n' ≠ k := fun e' => h (e.trans e'.symm)
      simp only [e', ite_false]; exact disjoint_bot_right
    · simp only [e, ite_false]; exact disjoint_bot_left
  · filter_upwards [D.spec] with p hp
    have e : byNum (cutReadout 2 p) k = (rawCut 2 p.1 p.2 k).map (pinchChild 2 p.1 p.2) := rfl
    refine ⟨fun n h => ?_, fun h => ⟨k, ?_⟩⟩
    · by_cases e' : n = k
      · subst e'
        simp only [ite_true] at h
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hp.1.2 h)
        exact ⟨pinchChild 2 p.1 p.2 x, by rw [e, hx]; rfl, by
          show byNum (cutReadout 2 p) n = _
          rw [e, hx]; rfl⟩
      · simp only [e', ite_false] at h; exact absurd h (notMem_empty _)
    · simp only [ite_true]
      rw [e, Option.isSome_map] at h
      exact hp.1.1 h

variable {pk : Pick} {μ : Measure S05.D} [IsFiniteMeasure μ] {c : ℝ} {v : Node}

/-- The three possible constants of a child. -/
def lev (b : ℝ) (j : Fin 3) : ℝ := ![b, b - 2 * S10.heightGap, b + 2 * S10.heightGap] j

theorem lev_ne (b : ℝ) {j j' : Fin 3} (h : j ≠ j') : lev b j ≠ lev b j' := by
  have hg := P201.gap_pos
  unfold lev
  fin_cases j <;> fin_cases j' <;> simp at h ⊢ <;> intro e <;> linarith

theorem lev_cut (b : ℝ) (ch : PinchDisk S05.D) : ∃ j, lev b j = cutConst b ch := by
  rcases cutConst_cases b ch with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

/-- **The stations cover the tree.** -/
theorem stations (I : Inp) (hpk : Choosy pk) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) (c : ℝ) (v : Node) :
    ∃ (ι : Type) (_ : Countable ι) (S : ι → Stn pk μ c v), (Pairwise fun i j => Disjoint (S i).E (S j).E) ∧
      ∀ᵐ w ∂Lw μ c, (nd pk c w v).isSome → ∃ i, w ∈ (S i).E := by
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => Stn.root pk c hρ hn, fun i j h => absurd (Subsingleton.elim i j) h, ae_of_all _ fun w _ => ⟨(), mem_univ _⟩⟩
  | append_singleton v k ih =>
    obtain ⟨ι, _, S, h1, h2⟩ := ih
    -- rule and data at each station
    have a1 : ∀ i, ∃ B : ℕ → Set Cs, (∀ n, MeasurableSet (B n)) ∧ (Pairwise fun n n' => Disjoint (B n) (B n')) ∧
        ∀ᵐ p ∂(mkd (S i).dk).prod critLaw, (∀ n, p ∈ B n → ∃ ch, pk (cutReadout 2 p) k = some ch ∧
          (cutReadout 2 p).exploration.offspring n = some ch) ∧ ((pk (cutReadout 2 p) k).isSome → ∃ n, p ∈ B n) := fun i => by
      obtain ⟨ρ', _, h, hn'⟩ := (S i).near
      exact hpk ρ' h _ hn' k
    choose B mB dB sB using a1
    have hm : ∀ i, ∀ᵐ d ∂mkd (S i).dk, P112.Marks d := fun i => by
      obtain ⟨ρ', _, h, hn'⟩ := (S i).near
      exact mkd_marks (hn'.ok h)
    have D : ∀ i n, Data n ((mkd (S i).dk).prod critLaw) := fun i n => (exists_data I.map (hm i) n).some
    let K : ι × ℕ × Fin 3 → Set Cs := fun q => (D q.1 q.2.1).E (S q.1).b (lev (S q.1).b q.2.2) ∩ B q.1 q.2.1
    have a2 : ∀ q : ι × ℕ × Fin 3, ∃ S' : Stn pk μ c (v ++ [k]), S'.E = (S q.1).E ∩ (S q.1).smpl ⁻¹' K q ∧ S'.b = lev (S q.1).b q.2.2 := fun q =>
      (S q.1).next I k q.2.1 (D q.1 q.2.1) _ (((D q.1 q.2.1).mE _ _).inter (mB q.1 q.2.1)) inter_subset_left
        ((sB q.1).mono fun p hp h => hp.1 _ h.2)
    choose S' e1 e2 using a2
    refine ⟨ι × ℕ × Fin 3, inferInstance, S', fun q q' h => ?_, ?_⟩
    · show Disjoint (S' q).E (S' q').E
      rw [e1, e1]
      refine disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨i, n, j⟩ := q
      obtain ⟨i', n', j'⟩ := q'
      have ei : i = i' := by_contra fun hi => disjoint_left.1 (h1 hi) hw.1 hw'.1
      subst ei
      have en : n = n' := by_contra fun hn => disjoint_left.1 (dB i hn) hw.2.2 hw'.2.2
      subst en
      have ej : j = j' := by_contra fun hj => lev_ne (S i).b hj (hw.2.1.2.symm.trans hw'.2.1.2)
      subst ej
      exact h rfl
    · have a3 : ∀ i, ∀ᵐ w ∂Lw μ c, w ∈ (S i).E → ((nd pk c w v = some ⟨branchInField (freshMarked ((S i).m ((S i).X w)) (w.2.2 v)) (S i).b ((S i).fld w),
          (S i).fld w, (S i).b, (S i).ψ ((S i).X w)⟩) ∧ ((∀ n, (S i).smpl w ∈ B i n → ∃ ch, pk (cutReadout 2 ((S i).smpl w)) k = some ch ∧
          (cutReadout 2 ((S i).smpl w)).exploration.offspring n = some ch) ∧ ((pk (cutReadout 2 ((S i).smpl w)) k).isSome → ∃ n, (S i).smpl w ∈ B i n)) ∧
          ∀ n, ((kidm (S i).b ((S i).inp w) n).isSome ↔ (S i).smpl w ∈ (D i n).V) ∧ ∀ ch, kidm (S i).b ((S i).inp w) n = some ch →
            cutConst (S i).b ch = (S i).b + (D i n).k ((S i).smpl w)) := fun i => by
        refine (ae_restrict_iff' (S i).mE).1 ?_
        filter_upwards [(S i).state, ((S i).smpl_law I).quasiMeasurePreserving.ae (sB i),
          ae_all_iff.2 fun n => (S i).inp_law.quasiMeasurePreserving.ae (data_spec I.transport (hm i) (D i n) (S i).b)] with w c1 c2 c3
        exact ⟨c1, c2, fun n => ⟨(c3 n).1, fun ch hc => ((c3 n).2 ch hc).1⟩⟩
      filter_upwards [h2, ae_all_iff.2 a3] with w hw c1 hs
      rw [nd_snoc] at hs
      have hs1 : (nd pk c w v).isSome := by
        cases hv : nd pk c w v with
        | none => rw [hv] at hs; exact hs
        | some st => rfl
      obtain ⟨i, hi⟩ := hw hs1
      obtain ⟨g1, g2, g3⟩ := c1 i hi
      rw [g1, Option.bind_some, Option.isSome_map] at hs
      obtain ⟨n, hn1⟩ := g2.2 hs
      obtain ⟨ch, -, k2⟩ := g2.1 n hn1
      have k3 : kidm (S i).b ((S i).inp w) n = some ch := k2
      obtain ⟨j, hj⟩ := lev_cut (S i).b ch
      refine ⟨(i, n, j), ?_⟩
      rw [e1]
      refine ⟨hi, ⟨(g3 n).1.1 (by rw [k3]; rfl), ?_⟩, hn1⟩
      show _ = lev (S i).b j
      rw [hj, (g3 n).2 ch k3]

/-- **What holds at every station holds at every node.** -/
theorem ae_station (I : Inp) (hpk : Choosy pk) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) (c : ℝ) (v : Node)
    {R : RecursiveInput → LaunchState → Prop} (h : ∀ S : Stn pk μ c v, ∀ᵐ w ∂(Lw μ c).restrict S.E,
      R w ⟨branchInField (freshMarked (S.m (S.X w)) (w.2.2 v)) S.b (S.fld w), S.fld w, S.b, S.ψ (S.X w)⟩) :
    ∀ᵐ w ∂Lw μ c, ∀ st, nd pk c w v = some st → R w st := by
  obtain ⟨ι, _, S, -, h2⟩ := stations I hpk hρ hn c v
  have h3 : ∀ i, ∀ᵐ w ∂Lw μ c, w ∈ (S i).E → ∀ st, nd pk c w v = some st → R w st := fun i => by
    refine (ae_restrict_iff' (S i).mE).1 ?_
    filter_upwards [h (S i), (S i).state] with w a b st hst
    rw [b] at hst
    obtain rfl := Option.some.inj hst
    exact a
  filter_upwards [h2, ae_all_iff.2 h3] with w a b st hst
  obtain ⟨i, hi⟩ := a (by rw [hst]; rfl)
  exact b i hi st hst

end CriticalFK.P475
