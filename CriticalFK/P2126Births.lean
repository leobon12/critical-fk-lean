import CriticalFK.P2126World
import CriticalFK.P1649Loc

/-! P2126: the state in front of a piece which starts at once is the state at the birth; the coins of all entries; a law without keys. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

theorem before_start {x : PalmSample} {P : ℝ} {m : MosaicMarks} {t : ℕ} {a : S12.Address} {r : MosaicRequest} (h : requestAt c t = some r)
    (hr : (∃ u, r = .sweep a .start u) ∨ r = .terminal a .start) : beforePoint c t x P m = birthPoint a x P m := by
  have h1 : (finiteMosaicPieces x P c.key.requests m)[t]? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m t r) := by
    unfold requestAt at h
    simp [finiteMosaicPieces, List.getElem?_zipIdx, h]
  have h2 : (readMosaicPiece x P (mosaicRequests c.key.requests) m t r).request = r := read_request ..
  have h3 : r.address = a := by rcases hr with ⟨u,rfl⟩ | rfl <;> rfl
  have h4 : (readMosaicPiece x P (mosaicRequests c.key.requests) m t r).before = mosaicState x a 0 := by rcases hr with ⟨u,rfl⟩ | rfl <;> rfl
  unfold beforePoint birthPoint
  rw [h1]
  simp only [Option.bind_eq_bind, Option.bind_some, h2, h3, h4]
  cases hd : mosaicCaller x a with
  | none => rfl
  | some d =>
    simp only [Option.bind_some, mosaicState, hd, Option.bind_eq_bind, ite_true]
    refine congrArg some (Prod.ext rfl ?_)
    have hv := P1649.caller_valid d hd
    change d.disk.boundary.rotate (d.disk.boundary.idxOf (frameAt d.disk.boundary d.sourceIndex _).active) = _
    rcases hv.2.2 with hs | h0
    · rw [← P656.boundary_length] at hs
      rw [P656.frameAt_active _ hs, List.getElem?_eq_getElem hs, Option.getD_some, List.Nodup.idxOf_getElem (P656.boundary_nodup d.disk hv.1)]
    · have : d.disk.boundary = [] := List.length_eq_zero_iff.1 ((P656.boundary_length _).trans h0)
      rw [this]; simp

/-- **All births converge** if every caller starts with a piece. -/
theorem births_converge (hS : Started c) (h : ∀ t, isStart c t → PointConverges p c bound s (beforePoint c t)) : BirthsConverge p c bound s := by
  intro a ha
  obtain ⟨r,hr,h1⟩ : ∃ r ∈ mosaicRequests c.key.requests, (∃ u, r = .sweep a .start u) ∨ r = .terminal a .start := by
    rcases hS a ha with ⟨u,hu⟩ | hu
    · exact ⟨_,hu,.inl ⟨u,rfl⟩⟩
    · exact ⟨_,hu.1,.inr rfl⟩
  obtain ⟨t,ht⟩ := List.getElem?_of_mem hr
  have h2 : requestAt c t = some r := ht
  have h3 : isStart c t := by
    rcases h1 with ⟨u,rfl⟩ | rfl
    · exact .inl ⟨_,_,_,h2⟩
    · exact .inr ⟨_,_,h2⟩
  exact SameSurely.converges (surely_always fun j z => (before_start h2 h1).symm) (h t h3)

/-- **The coins of all entries** are constants or the central coin. -/
theorem coins_fixed (hreal : ∃ x P m, c.Realized x P m)
    (term : ∀ t a u, requestAt c t = some (.terminal a u) → ∃ v, CoinFixed p c bound s (terminalRead c t) v)
    (block : ∀ (b : Fin c.blocks) i, (compiledLayout c b).terminals.length ≤ i → ∃ v, CoinFixed p c bound s (cutRead c (some b) i) v)
    (nuis : ∀ i a u v, requestAt c i.unpair.1 = some (.sweep a u v) → (¬ ∃ g ∈ c.groups, i.unpair.1 ∈ g) →
      ∃ v, CoinFixed p c bound s (cutRead c none i) v) (k : Option ℕ × ℕ) :
    ∃ v : Option Bool, Surely p c bound s fun j z => entryCoin c (p.finite j z.1) (p.scale j) z.2 k = v.getD (centralCoin (p.finite j z.1)) := by
  have absent : ∀ i, cutRead c none i = (fun _ _ _ => (freshMode,none)) → ∃ v, CoinFixed p c bound s (cutRead c none i) v := fun i h =>
    ⟨some false,surely_always fun j z => by rw [h]; rfl⟩
  obtain ⟨b,i⟩ := k
  cases b with
  | some b =>
    by_cases hb : b < c.blocks
    swap
    · exact ⟨some false,surely_always fun j z => by simp only [entryCoin, hb, dite_false, Option.getD_some]⟩
    have main : ∃ v, CoinFixed p c bound s (cutRead c (some ⟨b,hb⟩) i) v := by
      by_cases hi : i < (compiledLayout c ⟨b,hb⟩).terminals.length
      · rw [cutRead_terminal c _ i hi]
        obtain ⟨x,P,m,hx⟩ := hreal
        obtain ⟨a,u,h⟩ := terminal_request hx _ (List.getElem_mem hi)
        exact term _ a u h
      · exact block _ i (not_lt.1 hi)
    obtain ⟨v,hv⟩ := main
    refine ⟨v,hv.mono fun j z h => ?_⟩
    simp only [entryCoin, hb, dite_true]
    exact h
  | none =>
    change ∃ v, CoinFixed p c bound s (cutRead c none i) v
    by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
    · exact absent i (cutRead_absent c i (.inl hg))
    by_cases h1 : ∃ a u v, requestAt c i.unpair.1 = some (.sweep a u v)
    · obtain ⟨a,u,v,h⟩ := h1
      exact nuis i a u v h hg
    by_cases h2 : i.unpair.2 = 0 ∧ ∃ a u, requestAt c i.unpair.1 = some (.terminal a u)
    · obtain ⟨h0,a,u,h⟩ := h2
      rw [cutRead_nuisance c i hg h0 h]
      exact term _ a u h
    · refine absent i (cutRead_absent c i (.inr ⟨fun a u v h => h1 ⟨a,u,v,h⟩,?_⟩))
      by_cases h0 : i.unpair.2 = 0
      · exact .inr fun a u h => h2 ⟨h0,a,u,h⟩
      · exact .inl h0

/-- Without keys along s every law of this kind is good. -/
theorem pool_law_empty {F : LocalReaders} {L : BlockLimits Ω} (h : IsBlockExtraction p F L) (hcb : ChartCutBorel) (hk : ¬ ∃ κ, AlongKeys p c bound s κ) :
    ∃ ρ : Measure World, PoolLaw p c bound s ρ := by
  have hp := seed_prob
  have hs : ∀ A, Surely p c bound s A := fun A κ hκ => absurd ⟨κ,hκ⟩ hk
  refine ⟨_,pool_law h hcb (place := fun _ k => k) (ν := fun _ _ => seedLaw) (shape := fun _ => none) ⟨fun _ _ => hp,fun _ _ u => ?_,fun _ _ => ?_,
    fun _ => .of_forall fun _ => rfl,fun _ _ k l _ _ e => by exact_mod_cast e,fun _ _ _ _ _ _ => hs _,fun κ hκ => absurd ⟨κ,hκ⟩ hk⟩ fun _ => hs _⟩
  · exact Measure.restrict_le_self.absolutelyContinuous (by simp)
  · rw [seedLaw, Measure.restrict_apply measurableSet_Icc.compl]
    convert measure_empty (μ := volume)
    ext u; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ico, mem_empty_iff_false, iff_false]
    rintro ⟨h1,h2,h3⟩
    exact h1 ⟨h2,h3.le⟩

#print axioms births_converge
#print axioms coins_fixed
#print axioms pool_law_empty
end CriticalFK.P2126
