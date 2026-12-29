import CriticalFK.P2151Plan
import CriticalFK.P2110Small
import CriticalFK.P2110Cutoff
import CriticalFK.P1855Nest
import CriticalFK.P2135Cuts
import CriticalFK.P1629Unit

/-! P2174: `P2151.Gap6`, something is left. A cell core(d) lies in the open set which the bulks of the old parts miss (`Fits.room`). All children of d are born, and a finite family of parts names only finitely many of them.
The birth of another child is covered by a part which works on d or on a caller above d at the birth behind which d lies; the bulk of this part contains a cell inside of core(d), so it is a new part. Density of births is not needed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2174
open I01 P598
open P1548 (Full Part Stop Fits Tiling WorksAt Happens CoversBirth bulk)
open K13 (IsExploration jointInput)

/-- What is used of the input. -/
structure Rich (v : SurfaceInput) : Prop where
  small : ∀ O : Set ST1.Sphere, IsOpen O → O.Nonempty → ∃ d, d ≠ [] ∧ core .marks v d ⊆ O
  full : ∀ a, (core .marks v a).Nonempty
  born : ∀ a i, ∃ k τ, BornAt v a i k τ
  apart : ∀ a i i' k k' τ, BornAt v a i k τ → BornAt v a i' k' τ → i = i'

theorem core_kid (v : SurfaceInput) (a : S12.Address) (i : ℕ) : core .marks v (kid a i) ⊆ core .marks v a := P1855.core_kid v a i

theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] := (P1855.kid_ne a i).1

theorem kid_inj {d : S12.Address} {i j : ℕ} {c c' : S12.Address} (h : below' (kid d i) c = below' (kid d j) c') : i = j := by
  rw [P1761.below_ne (kid_ne d i), P1761.below_ne (kid_ne d j)] at h
  have e : ∀ i, kid d i = if d = [] then [i + 1] else d ++ [i] := fun i => by unfold kid below'; rfl
  rw [e, e] at h
  split_ifs at h
  · simp at h; exact h.1
  · simp at h; exact h.1

/-- A family names finitely many children of d. -/
theorem named_finite (Λ : List Part) (d : S12.Address) :
    {i | ∃ P ∈ Λ, P = .bridge d i ∨ (∃ e f, P = .slice d i e f) ∨ ∃ c, P.home = some (below' (kid d i) c)}.Finite := by
  have e : {i | ∃ P ∈ Λ, P = .bridge d i ∨ (∃ e f, P = .slice d i e f) ∨ ∃ c, P.home = some (below' (kid d i) c)} =
      ⋃ P ∈ {P | P ∈ Λ}, ({i | P = .bridge d i} ∪ ({i | ∃ e f, P = .slice d i e f} ∪ {i | ∃ c, P.home = some (below' (kid d i) c)})) := by
    ext i; simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
  rw [e]
  refine Λ.finite_toSet.biUnion fun P _ => Set.Finite.union (Set.Subsingleton.finite ?_) (Set.Finite.union (Set.Subsingleton.finite ?_) (Set.Subsingleton.finite ?_))
  · rintro i h j h'; cases h.symm.trans h'; rfl
  · rintro i ⟨_,_,h⟩ j ⟨_,_,h'⟩; cases h.symm.trans h'; rfl
  · rintro i ⟨c,h⟩ j ⟨c',h'⟩; exact kid_inj (Option.some.inj (h.symm.trans h'))

/-- A part which works on a at the birth of the child i shows its cell. -/
theorem works_bulk {v : SurfaceInput} {P : Part} {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hb : BornAt v a i k τ) (h : WorksAt v P a τ) :
    core .marks v (kid a i) ⊆ bulk v P := by
  cases P with
  | sweep b e f =>
    obtain ⟨rfl,s,t,h1,h2,h3,h4⟩ := h
    exact fun z hz => ⟨s,t,h1,h2,subset_closure (mem_iUnion₂.2 ⟨i,⟨k,τ,hb,h3,h4⟩,hz⟩)⟩
  | rest b e =>
    obtain ⟨rfl,s,h1,h2⟩ := h
    exact fun z hz => ⟨s,h1,subset_closure (mem_iUnion₂.2 ⟨i,⟨k,τ,hb,h2⟩,hz⟩)⟩
  | _ => exact h.elim

theorem works_kind {v : SurfaceInput} {P : Part} {a : S12.Address} {τ : ℝ≥0} (h : WorksAt v P a τ) : (∃ a e f, P = .sweep a e f) ∨ ∃ a e, P = .rest a e := by
  cases P with
  | sweep b e f => exact .inl ⟨_,_,_,rfl⟩
  | rest b e => exact .inr ⟨_,_,rfl⟩
  | _ => exact h.elim

/-- **One input.** -/
theorem left_of {r : Full} (R : Rich r.1.1) {π ρ : List Part} (hF : Fits r π) (hT : Tiling r π ρ) : ∃ P ∈ ρ, (∃ a e f, P = .sweep a e f) ∨ ∃ a e, P = .rest a e := by
  obtain ⟨O,hO,hne,hd⟩ := hF.room
  obtain ⟨d,d0,hdO⟩ := R.small O hO hne
  obtain ⟨i,hi⟩ := (named_finite (π ++ ρ) d).exists_notMem
  obtain ⟨k,τ,hb⟩ := R.born d i
  obtain ⟨P,hP,hc⟩ := hT.births d i k τ hb
  -- a working part whose bulk meets O is new
  have new : ∀ a j l σ, BornAt r.1.1 a j l σ → WorksAt r.1.1 P a σ → (core .marks r.1.1 (kid a j) ∩ O).Nonempty → ∃ P ∈ ρ, (∃ a e f, P = .sweep a e f) ∨ ∃ a e, P = .rest a e := by
    rintro a j l σ h1 h2 ⟨z,hz,hzO⟩
    rcases List.mem_append.1 hP with h | h
    · exact (disjoint_left.1 (hd P h) hzO (works_bulk h1 h2 hz)).elim
    · exact ⟨P,h,works_kind h2⟩
  rcases hc with (h | ⟨j,l,h1,h2⟩ | ⟨j,l,b,c,h1,h2,rfl⟩) | ⟨a,j,l,σ,c,h1,h2,rfl⟩
  · obtain ⟨z,hz⟩ := R.full (kid d i)
    exact new d i k τ hb h ⟨z,hz,hdO (core_kid _ d i hz)⟩
  · obtain rfl := R.apart d _ _ _ _ τ hb h1
    exact (hi ⟨P,hP,h2.imp_right .inl⟩).elim
  · obtain rfl := R.apart d _ _ _ _ τ hb h1
    exact (hi ⟨P,hP,.inr (.inr ⟨c,h2⟩)⟩).elim
  · obtain ⟨z,hz⟩ := R.full (below' (kid a j) c)
    refine new a j l σ h1 h2 ⟨z,?_,hdO hz⟩
    rw [P1761.below_ne (kid_ne a j)] at hz
    exact P1761.core_mono (kid_ne a j) (List.prefix_append _ _) hz

/-- **Almost every sample has a rich input.** -/
theorem rich_of {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit x ω) (H : P1629.Room x.primary ω) : Rich (surfaceInput x ω) := by
  have F := P2066.facts_of S
  refine ⟨fun O hO hne => ?_,P2110.core_nonempty S,fun a i => ?_,fun a i i' k k' τ h h' => (P2135.tree_fine S).apart a i i' k k' τ h h'⟩
  · set g := gaugeMap .marks (surfaceInput x ω).2.1.1.1
    obtain ⟨a,-,ha,-⟩ := H.fill (g ⁻¹' O) (hO.preimage g.continuous) (hne.preimage g.surjective)
    refine ⟨kid a 0,(kid_ne a 0),(core_kid _ a 0).trans ?_⟩
    rw [P1587.core_eq]
    refine image_subset_iff.2 fun z hz => ha (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨j,⟨w,h1,h2⟩,h3⟩ := ((P2110.core_near S a hz (half_pos hε)).and (S.cells a (ε / 2) (half_pos hε))).exists
    obtain ⟨u,h4,h5⟩ := h3 w h1
    exact ⟨u,h4,(dist_triangle _ _ _).trans_lt ((add_lt_add h2 h5).trans_eq (add_halves ε))⟩
  · obtain ⟨τ,h1,h2⟩ := F.tree.kid a i
    obtain ⟨k,h3⟩ := F.born_of h1 h2
    exact ⟨k,τ,h3⟩

/-- **`P2151.Gap6`**: a passage or a rest is new. -/
theorem Gap6_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.U6_1b) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2151.Gap6 := by
  intro Ω _ _ y hy q hq
  have hA : ∀ᵐ ω ∂y.primary.law, ω ∈ {ω | Rich (surfaceInput y ω)} := by
    filter_upwards [P1860.fit_ae h1 h3 hy,P1629.room_marked (P599.marked_of_surface .free y hy)] with ω a b using rich_of a.1 b
  refine ⟨{r | Rich r.1.1},?_,fun r hr π ρ => left_of hr⟩
  filter_upwards [P1548.sample_of hC h6 hy hq hA] with r ⟨ω,h,e⟩
  exact (e ▸ h : Rich r.1.1)

end CriticalFK.P2174
#print axioms CriticalFK.P2174.Gap6_of
#check (CriticalFK.P2174.Gap6_of : CriticalFK.S02.CLE4SphereLaw → CriticalFK.S10.U6_1b → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2151.Gap6)
