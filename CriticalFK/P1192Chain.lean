import CriticalFK.P1192Limit
import CriticalFK.P564Plan

/-! P1192: the chain of the pieces, from the two roots to the start of every sweep and terminal; and the
frames of all entries from the frames of terminals and sweeps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BoundedContinuousFunction ENNReal
namespace CriticalFK.P1192
open I01 P564

/-- A statement about typical limit scales of every separable chart. -/
def OnScales (S : ∀ {Ω : Type} [MeasurableSpace Ω], PrimaryData Ω → FiniteChartCode → ℕ →
    ChartScales → Prop) : Prop :=
  OnBlockCharts fun p _ L c => ∀ bound, ∃ supported : Set ChartScales,
    (∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ supported) ∧
    ∀ s ∈ supported, S p c bound s

/-- Where the state before a piece comes from: one of the two roots of the central ring, the end of
another piece of the same caller, or the birth of the caller b at a designated jump. -/
inductive Source where
  | blue
  | red
  | after (t : ℕ)
  | child (t : ℕ) (b : S12.Address)

/-- Pieces which change the state: sweeps and designated jumps. -/
def Moves (c : FiniteChartCode) (t : ℕ) : Prop :=
  ∃ q, requestAt c t = some q ∧ (q.isSweep = true ∨ q.isJump = true)

section
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ)
  (s : ChartScales)

/-- The jump of piece number t gives birth to the caller b. -/
def BornAt (t : ℕ) (b : S12.Address) : Prop :=
  (∃ q, requestAt c t = some q ∧ q.isJump = true) ∧ b ∈ chartCallers c ∧
    Surely p c bound s fun j z => ∃ d, childCaller c t (p.finite j z.1) (p.scale j) z.2 = some d ∧
      mosaicCaller (p.finite j z.1) b = some d

def SameSurely (R R' : PointRead) : Prop :=
  Surely p c bound s fun j z =>
    R (p.finite j z.1) (p.scale j) z.2 = R' (p.finite j z.1) (p.scale j) z.2

def Linked (U : Set ℕ) (rank : ℕ → ℕ) (t : ℕ) : Source → Prop
  | .blue => [] ∈ chartCallers c ∧ SameSurely p c bound s (beforePoint c t) (birthPoint [])
  | .red => [0] ∈ chartCallers c ∧ SameSurely p c bound s (beforePoint c t) (birthPoint [0])
  | .after t' => t' ∈ U ∧ rank t' < rank t ∧ Moves c t' ∧
      SameSurely p c bound s (beforePoint c t) (afterPoint c t')
  | .child t' b => t' ∈ U ∧ rank t' < rank t ∧ BornAt p c bound s t' b ∧
      SameSurely p c bound s (beforePoint c t) (birthPoint b)

def isStart (c : FiniteChartCode) (t : ℕ) : Prop :=
  (∃ a u v, requestAt c t = some (.sweep a u v)) ∨ ∃ a u, requestAt c t = some (.terminal a u)

/-- The pieces of a set U which contains all sweeps and terminals are reached from the two roots. -/
def Chained : Prop :=
  ∃ (U : Set ℕ) (rank : ℕ → ℕ) (src : ℕ → Source), (∀ t, isStart c t → t ∈ U) ∧
    ∀ t ∈ U, Linked p c bound s U rank t (src t)

/-- The states at the start of all sweeps converge. -/
def SweepStarts : Prop := ∀ t a u v, requestAt c t = some (.sweep a u v) →
  PointConverges p c bound s (beforePoint c t)

/-- The data of one entry converge to good limit data. -/
def EntryConverges (R : EntryRead) : Prop :=
  ∃ g, GoodEntry p c bound s g ∧ EntryLimit p c bound s R g

variable {p c bound s}

theorem Surely.mono {A B : ℕ → Ω × MosaicMarks → Prop} (h : Surely p c bound s A)
    (hAB : ∀ j z, A j z → B j z) : Surely p c bound s B := fun κ hκ =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h κ hκ) (fun _ => zero_le)
    fun j => measure_mono fun z hz hz' => hz (hAB j z hz')

theorem Surely.and {A B : ℕ → Ω × MosaicMarks → Prop} (h : Surely p c bound s A)
    (h' : Surely p c bound s B) : Surely p c bound s fun j z => A j z ∧ B j z := fun κ hκ => by
  have h2 := (h κ hκ).add (h' κ hκ)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun j => ?_
  refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
  by_cases ha : A j z
  · exact .inr fun hb => hz ⟨ha,hb⟩
  · exact .inl ha

theorem surely_always {A : ℕ → Ω × MosaicMarks → Prop} (h : ∀ j z, A j z) : Surely p c bound s A :=
  fun κ _ => by
    have : ∀ j, {z | ¬ A j z} = ∅ := fun j => eq_empty_of_forall_notMem fun z hz => hz (h j z)
    simp only [this, measure_empty]
    exact tendsto_const_nhds

theorem SameSurely.converges {R R' : PointRead} (h : SameSurely p c bound s R R')
    (h' : PointConverges p c bound s R') : PointConverges p c bound s R := by
  obtain ⟨g,h1,h2,h3⟩ := h'
  refine ⟨g,h1,h2,fun ε hε => (h.and (h3 ε hε)).mono ?_⟩
  rintro j z ⟨e,v,hv,hn⟩
  exact ⟨v,e.trans hv,hn⟩

/-- **Induction along the chain.** -/
theorem starts_converge (hb : [] ∈ chartCallers c → PointConverges p c bound s (birthPoint []))
    (hr : [0] ∈ chartCallers c → PointConverges p c bound s (birthPoint [0])) (hc : Chained p c bound s)
    (step : ∀ t, Moves c t → PointConverges p c bound s (beforePoint c t) →
      PointConverges p c bound s (afterPoint c t))
    (birth : ∀ t b, BornAt p c bound s t b → PointConverges p c bound s (beforePoint c t) →
      PointConverges p c bound s (birthPoint b)) :
    ∀ t, isStart c t → PointConverges p c bound s (beforePoint c t) := by
  obtain ⟨U,rank,src,hU,hl⟩ := hc
  have main : ∀ n t, rank t = n → t ∈ U → PointConverges p c bound s (beforePoint c t) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht htU
      have h := hl t htU
      cases hs : src t with
      | blue => rw [hs] at h; exact h.2.converges (hb h.1)
      | red => rw [hs] at h; exact h.2.converges (hr h.1)
      | after t' =>
        rw [hs] at h
        obtain ⟨h1,h2,h3,h4⟩ := h
        exact h4.converges (step t' h3 (ih _ (ht ▸ h2) t' rfl h1))
      | child t' b =>
        rw [hs] at h
        obtain ⟨h1,h2,h3,h4⟩ := h
        exact h4.converges (birth t' b h3 (ih _ (ht ▸ h2) t' rfl h1))
  exact fun t ht => main _ t rfl (hU t ht)

/-- An entry which never exists converges. -/
theorem absent_converges : EntryConverges p c bound s fun _ _ _ => (freshMode,none) := by
  refine ⟨noFrame,fun h => absurd h (by simp [noFrame]),fun ε hε K => surely_always fun j z => ?_⟩
  refine ⟨rfl,⟨rfl,fun _ => rfl⟩,fun k _ _ _ => trivial,trivial,?_,?_⟩
  · simpa [fixedExtra, freshMode, lowLabel, noFrame, EntryFrame.ends] using hε
  · simpa [fixedExtra, freshMode, labelOr, noFrame, EntryFrame.ends] using hε

/-- A valid key belongs to a realized chart. -/
theorem realized_of_keys (hmf : ∀ j, NullMeasurableSet (finiteChartEvent p c bound j)
      (p.law.prod mosaicMarkLaw)) {κ : ℕ → RawChartKey c} (hκ : AlongKeys p c bound s κ) :
    ∃ x P m, c.Realized x P m := by
  obtain ⟨j,hj⟩ := hκ.1.exists
  by_contra h
  refine hj.1 (measure_mono_null (t := {z | ¬ z ∈ finiteChartEvent p c bound j}) ?_
    (ae_iff.1 (ae_restrict_mem₀ (hmf j))))
  exact fun z _ hz => h ⟨_,_,_,hz.2⟩

/-- **All entries of the cut**, from the terminals and the disks of the sweeps. -/
theorem entries_converge (hreal : ∃ x P m, c.Realized x P m)
    (starts : ∀ t, isStart c t → PointConverges p c bound s (beforePoint c t))
    (term : ∀ t a u, requestAt c t = some (.terminal a u) →
      PointConverges p c bound s (beforePoint c t) → EntryConverges p c bound s (terminalRead c t))
    (block : SweepStarts p c bound s → ∀ (b : Fin c.blocks) i,
      (compiledLayout c b).terminals.length ≤ i → EntryConverges p c bound s (cutRead c (some b) i))
    (nuis : SweepStarts p c bound s → ∀ i a u v, requestAt c i.unpair.1 = some (.sweep a u v) →
      (¬ ∃ g ∈ c.groups, i.unpair.1 ∈ g) → EntryConverges p c bound s (cutRead c none i)) :
    ∀ b i, EntryConverges p c bound s (cutRead c b i) := by
  have hs : SweepStarts p c bound s := fun t a u v h => starts t (.inl ⟨a,u,v,h⟩)
  have ht : ∀ t a u, requestAt c t = some (.terminal a u) →
      EntryConverges p c bound s (terminalRead c t) := fun t a u h =>
    term t a u h (starts t (.inr ⟨a,u,h⟩))
  intro b i
  cases b with
  | some b =>
    by_cases hi : i < (compiledLayout c b).terminals.length
    · rw [cutRead_terminal c b i hi]
      obtain ⟨x,P,m,hx⟩ := hreal
      obtain ⟨a,u,h⟩ := terminal_request hx b (List.getElem_mem hi)
      exact ht _ a u h
    · exact block hs b i (not_lt.1 hi)
  | none =>
    by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
    · rw [cutRead_absent c i (.inl hg)]; exact absent_converges
    by_cases h1 : ∃ a u v, requestAt c i.unpair.1 = some (.sweep a u v)
    · obtain ⟨a,u,v,h⟩ := h1
      exact nuis hs i a u v h hg
    by_cases h2 : i.unpair.2 = 0 ∧ ∃ a u, requestAt c i.unpair.1 = some (.terminal a u)
    · obtain ⟨h0,a,u,h⟩ := h2
      rw [cutRead_nuisance c i hg h0 h]
      exact ht _ a u h
    · rw [cutRead_absent c i (.inr ⟨fun a u v h => h1 ⟨a,u,v,h⟩,?_⟩)]
      · exact absent_converges
      · by_cases h0 : i.unpair.2 = 0
        · exact .inr fun a u h => h2 ⟨h0,a,u,h⟩
        · exact .inl h0

end
#print axioms starts_converge
#print axioms entries_converge
end CriticalFK.P1192
