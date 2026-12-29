import CriticalFK.P1821Mix
import CriticalFK.P1821Keys
import CriticalFK.P1821Tape

/-! P1821: maps with the same limit tree, in which the unused seeds of the sources are set to the values of the sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1821
open I01 S08 P965 P1645 P1644 S48

/-- The clause of `SliceBalance` on the central ring. -/
def CenOk (x : PalmSample) (P ε : ℝ) : Prop := ∀ lo hi : ℕ, lo ≤ hi → hi ≤ palmBlue x →
  |((((List.finRange (centralPanel x).length).filter fun i =>
      lo ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < hi).length : ℕ) : ℝ) - 2 * ((hi : ℝ) - lo)| < ε * P

/-- The clause of `SliceBalance` on the rings of one caller. -/
def SliOk (x : PalmSample) (P : ℝ) (a : S12.Address) (ε : ℝ) : Prop := ∀ e ∈ requestTrace x a, ∀ side runs,
  e.step = .face side runs → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
    |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < ε * P

/-- The source coordinate of a node, 0 without a node. -/
def srcC (o : Unit ⊕ S12.PrimaryNode) : ℝ := (P661.nodePart o).2.2.2.1

theorem srcC_continuous : Continuous srcC := by
  have := P661.nodePart_continuous
  unfold srcC; fun_prop

/-- Maps with the limit tree `t`; nothing is asked of the unused sources. -/
structure Weak (Q : ℕ → ℝ) (y : ℕ → PalmSample) (t : S12.PrimaryInput) : Prop where
  node : ∀ a, Tendsto (fun j => finitePrimary (y j) (Q j) (pairAreaUnit (Q j)) a) atTop (𝓝 (t a))
  weight : ∀ j, palmWeight (Q j) (y j) ≠ 0
  seeds : ∀ j (q : SeedKey), (y j).2.1.2 q ∈ Ioo (0:ℝ) 1
  ring : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, P1159.Balanced (y j) (Q j) a ε
  cen : ∀ ε, 0 < ε → ∀ᶠ j in atTop, CenOk (y j) (Q j) ε
  sli : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, SliOk (y j) (Q j) a ε
  stale : ∀ a, srcC (t a) = 0 → ∀ᶠ j in atTop, srcC (finitePrimary (y j) (Q j) (pairAreaUnit (Q j)) a) = 0
  place : ∀ j, Nonempty (P1159.Placement (y j))

/-- The tape with the value `r A` as unused source seed at the key of the address `A`. -/
def newSeed (x : PalmSample) (r : S12.Address → ℝ) : Seeds := fun q =>
  if q.1 = 1 ∧ q.2.2 = 0 ∧ ¬ ∃ A c, finiteCaller x A = some c ∧ c.fresh = true ∧ c.disk.key = q.2.1 then
    if h : ∃ A c, finiteCaller x A = some c ∧ c.disk.key = q.2.1 then r h.choose else x.2.1.2 q
  else x.2.1.2 q

theorem new_same (x : PalmSample) (r : S12.Address → ℝ) : Same x (newSeed x r) where
  sign q := by simp [newSeed]
  target q := by simp [newSeed]
  source A c h1 h2 := by
    unfold sourceSeed newSeed
    rw [ite_eq_right]
    exact fun h => h.2.2 ⟨A, c, h1, h2, rfl⟩

theorem new_range {x : PalmSample} {r : S12.Address → ℝ} (hx : ∀ q, x.2.1.2 q ∈ Ioo (0:ℝ) 1) (hr : ∀ A, r A ∈ Ioo (0:ℝ) 1) (q : SeedKey) :
    newSeed x r q ∈ Ioo (0:ℝ) 1 := by
  unfold newSeed
  split_ifs
  exacts [hr _, hx _, hx _]

theorem new_value {x : PalmSample} {r : S12.Address → ℝ} {A : S12.Address} {c} (hc : finiteCaller x A = some c) (hf : c.fresh = false)
    (hu : ∀ B d, finiteCaller x B = some d → d.disk.key = c.disk.key → B = A) : sourceSeed (newSeed x r) c.disk.key = r A := by
  have h1 : ¬ ∃ B d, finiteCaller x B = some d ∧ d.fresh = true ∧ d.disk.key = c.disk.key := by
    rintro ⟨B, d, q1, q2, q3⟩
    obtain rfl := hu B d q1 q3
    cases hc.symm.trans q1
    rw [hf] at q2; cases q2
  have h2 : ∃ B d, finiteCaller x B = some d ∧ d.disk.key = c.disk.key := ⟨A, c, hc, rfl⟩
  unfold sourceSeed newSeed
  rw [ite_eq_left ⟨rfl, rfl, h1⟩, dite_eq_left h2]
  obtain ⟨d, q1, q2⟩ := h2.choose_spec
  rw [hu _ d q1 q2]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ} {Q : ℕ → ℝ} {y : ℕ → PalmSample}

/-- **From some size on the key of the caller at an address names the address.** -/
theorem keys_ev (hg : ∀ A, P1160.Good (P1160.val (p.limit ω) A)) (W : Weak Q y (p.limit ω).tree) (A : S12.Address) : ∀ᶠ j in atTop,
    ∃ c, finiteCaller (y j) A = some c ∧ 0 < c.disk.filling.1 ∧ ∀ B d, finiteCaller (y j) B = some d → d.disk.key = c.disk.key → B = A := by
  have one : ∀ A, ∀ᶠ j in atTop, ∃ c, finiteCaller (y j) A = some c ∧ 0 < c.disk.filling.1 ∧ callerTrace (y j).2.1 c ≠ [] := fun A => by
    obtain ⟨v, hv, hg⟩ := P964.present hg A
    filter_upwards [(P872.present_ae (p := P1159.seqData Q y (p.limit ω).tree fun j => Classical.choice (W.place j)) (ω := ()) (W.node A)).2 v hv hg.life_pos]
      with j ⟨c, hc, h1⟩
    refine ⟨c, hc, Nat.pos_of_ne_zero fun h0 => ?_, List.length_pos_iff.1 h1⟩
    rw [P659.caller_trace_zero (P964.finite_valid hc) h0] at h1
    exact absurd h1 (by simp)
  obtain ⟨s, b, rfl⟩ : ∃ s b, A = sideAddress s b := ⟨_, _, (P661.sideAddress_sideOf A).symm⟩
  have all : ∀ᶠ j in atTop, ∀ B ∈ b.inits.toFinset, ∃ c, finiteCaller (y j) (sideAddress s B) = some c ∧ 0 < c.disk.filling.1 ∧
      callerTrace (y j).2.1 c ≠ [] := (eventually_all_finset _).2 fun B _ => one _
  filter_upwards [one (sideAddress s b), all] with j ⟨c, h1, h2, _⟩ h3
  refine ⟨c, h1, h2, fun B d h4 h5 => ?_⟩
  rw [← P661.sideAddress_sideOf B] at h4 ⊢
  obtain ⟨h6, h7⟩ := key_inj (fun B hB => h3 B (List.mem_toFinset.2 ((List.mem_inits _ _).2 hB))) h1 h4 h5.symm
  rw [← h6, ← h7]

/-- The maps with the new seeds. -/
def newMaps (p : PrimaryData Ω) (ω : Ω) (y : ℕ → PalmSample) (j : ℕ) : PalmSample :=
  smp (y j).2.1.1 (newSeed (y j) fun A => finitePrimarySource (p.finite j ω) A) (y j).2.2

/-- **The maps with the new seeds are near the sample.** -/
theorem near_new (C : Core p ω h m) (hQ : Tendsto Q atTop atTop) (W : Weak Q y (p.limit ω).tree) : Near (p.limit ω) Q (newMaps p ω y) := by
  have S := fun j => new_same (y j) fun A => finitePrimarySource (p.finite j ω) A
  have g := C.set.ready
  have tr : ∀ j a, requestTrace (newMaps p ω y j) a = requestTrace (y j) a := fun j a => trace_request (S j) a
  have no : ∀ j a, finitePrimary (newMaps p ω y j) (Q j) (pairAreaUnit (Q j)) a = finitePrimary (y j) (Q j) (pairAreaUnit (Q j)) a :=
    fun j a => primary_same (S j) _ _ a
  refine ⟨⟨hQ, fun a => (W.node a).congr fun j => (no j a).symm, fun a ε hε => (W.ring a ε hε).mono fun j hj => ?_⟩, W.weight, fun A => ?_,
    fun j => new_range (W.seeds j) fun A => g.seeds j _, fun H ε hε => ⟨W.cen ε hε, fun a => (W.sli a ε hε).mono fun j hj => ?_⟩⟩
  · unfold P1159.Balanced; rw [tr]; exact hj
  · have K := keys_ev g.conv.good W A
    have val : ∀ j, finitePrimarySource (newMaps p ω y j) A = sourceSeed (newSeed (y j) fun A => finitePrimarySource (p.finite j ω) A)
        (((finiteCaller (y j) A).map (fun c => c.disk.key)).getD (2 :: A)) := fun j => by
      have := finite_same (S j) A
      unfold finitePrimarySource
      change sourceSeed _ (((finiteCaller (smp (y j).2.1.1 _ (y j).2.2) A).map (fun c => c.disk.key)).getD (2 :: A)) = _
      rw [this]; rfl
    have node : ∀ {j c}, finiteCaller (y j) A = some c → 0 < c.disk.filling.1 → srcC (finitePrimary (y j) (Q j) (pairAreaUnit (Q j)) A) =
        if c.fresh = true then sourceSeed (y j).2.1.2 c.disk.key else 0 := fun {j c} hc h0 => by
      simp only [srcC, finitePrimary, hc, P661.nodePart, Sum.elim_inr, id, callerNode, h0, and_true]
    by_cases h0 : srcC ((p.limit ω).tree A) = 0
    · refine (g.conv.source A).congr' ?_
      filter_upwards [K, W.stale A h0] with j ⟨c, hc, h1, h2⟩ h3
      rw [node hc h1] at h3
      have hf : c.fresh = false := by
        by_contra hn
        rw [ite_eq_left (by simpa using hn)] at h3
        exact (W.seeds j _).1.ne' h3
      rw [val, hc]
      exact (new_value hc hf h2).symm
    · have e0 : srcC ((p.limit ω).tree A) = (p.limit ω).sources (Encodable.encode A) := by
        have l1 : Tendsto (fun j => (P964.finT (p.finite j ω) A).1) atTop (𝓝 (P964.limT (p.limit ω) A).1) := (continuous_fst.tendsto _).comp (g.conv.fin A)
        have l2 : Tendsto (fun j => (P964.finT (p.finite j ω) A).2.1) atTop (𝓝 (P964.limT (p.limit ω) A).2.1) :=
          ((continuous_fst.comp continuous_snd).tendsto _).comp (g.conv.fin A)
        have h0' : (P964.limT (p.limit ω) A).1 ≠ 0 := h0
        refine tendsto_nhds_unique l1 (Tendsto.congr' ?_ l2)
        filter_upwards [P964.fresh_fin g.conv (C.keyed A), P964.fin_val g.conv A] with j h2 ⟨c, hc, h3, h4⟩
        rw [hc] at h2
        simp only [Option.map_some, ne_eq, h0', not_false_eq_true, decide_true, Option.some.injEq] at h2
        rw [h4, P964.valT_source h3, ite_eq_left h2]
      rw [← e0]
      have l := (srcC_continuous.tendsto _).comp (W.node A)
      refine l.congr' ?_
      filter_upwards [K, l.eventually_ne h0] with j ⟨c, hc, h1, h2⟩ h3
      simp only [Function.comp_apply] at h3 ⊢
      rw [node hc h1] at h3 ⊢
      have hf : c.fresh = true := by
        by_contra hn
        exact h3 (ite_eq_right hn)
      rw [ite_eq_left hf, val, hc]
      exact ((S j).source A c hc hf).symm
  · have := tr j a
    unfold SliOk at hj
    rw [← this] at hj; exact hj

/-- **Any maps with the same limit tree decide the chart of the sample.** -/
theorem weak_event (C : Core p ω h m) (ht : P1159.TreeGood (p.limit ω).tree) (hQ : Tendsto Q atTop atTop) (W : Weak Q y (p.limit ω).tree)
    {groups : List (List ℕ)} {c : FiniteChartCode}
    (hy : ∀ᶠ j in atTop, finiteMosaicAdmissible (y j) (Q j) h m ∧ finiteChartCode (y j) (Q j) h m groups = c) :
    ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m ∧ finiteChartCode (p.finite j ω) (p.scale j) h m groups = c := by
  have S := fun j => new_same (y j) fun A => finitePrimarySource (p.finite j ω) A
  have R := fun j => new_range (r := fun A => finitePrimarySource (p.finite j ω) A) (W.seeds j) fun A => C.set.ready.seeds j _
  refine mix_event C ht (near_new C hQ W) (fun j => Classical.choice (W.place j)) (hy.mono fun j hj => ⟨?_, ?_⟩)
  · exact (admissible_same (S j) (W.seeds j) (R j) (Q j) h m).mpr hj.1
  · exact (code_same (S j) (W.seeds j) (R j) (Q j) h m groups).trans hj.2

end CriticalFK.P1821
#print axioms CriticalFK.P1821.weak_event
