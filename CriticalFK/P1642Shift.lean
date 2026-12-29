import CriticalFK.P1599Defs

/-! P1642: an extraction is known if its stages from N on are known and each single stage is sound: all other
clauses speak about late stages. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1642
open I01

/-- One stage: size, finite map, placement. -/
structure Stage (Ω : Type) where
  scale : ℝ
  finite : Ω → PalmSample
  placement : (ω : Ω) → ST1.FlagSphere (ST1.representative (finite ω).2.1.1.1).1.val ≃ₜ ST1.Sphere

namespace Stage
variable {Ω Ω' : Type}

def comp (S : Stage Ω) (ψ : Ω' → Ω) : Stage Ω' where
  scale := S.scale
  finite ω := S.finite (ψ ω)
  placement ω := S.placement (ψ ω)

def coord (S : Stage Ω) (ω : Ω) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z,
    f z = ST4.uniformization (ST1.representative (S.finite ω).2.1.1.1).1
      (S.finite ω).2.1.1.2 ((S.placement ω).symm z)
  then h.choose else Homeomorph.refl _

def sample (S : Stage Ω) (ω : Ω) : S09.FiniteSample := ⟨ST4.size (S.finite ω).1,(S.finite ω).2.1.1⟩

def read (S : Stage Ω) (ω : Ω) (q : ℕ) : ℝ :=
  let a := (Encodable.decode (α := S12.Address) q.unpair.1).getD []
  match finiteCaller (S.finite ω) a with
  | none => 0
  | some c => callerPath (S.finite ω).2.1 c S.scale
      (Real.toNNReal (((Encodable.decode (α := ℚ) q.unpair.2).getD 0 : ℚ) : ℝ)) 0

/-- What an extraction says about one stage at one sample. -/
structure Sound (S : Stage Ω) (ω : Ω) : Prop where
  positive : S09.PositivePlacement (S.sample ω) (S.placement ω)
  area : IsFiniteMeasure (S09.placedArea (S.sample ω) (S.placement ω))
  loops : ∃ η : S09.SourceLoop (S.sample ω) → ST3.ParametrizedLoop, ∀ i,
    Function.Injective (η i) ∧ range (η i) = S.placement ω ''
      ST1.interfaceTrace (ST1.representative (S.sample ω).2.1).1.val (ST1.representative (S.sample ω).2.1).2 i

/-- What an extraction says about one stage. -/
structure Ok [MeasurableSpace Ω] (μ : Measure Ω) (S : Stage Ω) : Prop where
  pos : 0 < S.scale
  finite : Measurable S.finite
  law : μ.map S.finite = pairLaw S.scale
  tree : Measurable fun ω => finitePrimary (S.finite ω) S.scale (pairAreaUnit S.scale)
  area : Measurable fun ω (a : S12.Address) => ENNReal.ofReal (pairAreaUnit S.scale *
    (((finiteCaller (S.finite ω) a).map (fun c => S03.diskVolume c.disk.filling.2)).getD 0 : ℕ))
  read : Measurable S.read
  chart : @Measurable Ω SphereContinuous _ (borel _) fun ω => ⟨S.coord ω,(S.coord ω).continuous⟩
  chart_symm : @Measurable Ω SphereContinuous _ (borel _) fun ω => ⟨(S.coord ω).symm,(S.coord ω).symm.continuous⟩
  sound : ∀ᵐ ω ∂μ, S.Sound ω

theorem read_comp (S : Stage Ω) (ψ : Ω' → Ω) : (S.comp ψ).read = fun ω => S.read (ψ ω) := by
  funext ω q
  simp only [read,comp]
  cases finiteCaller (S.finite (ψ ω)) ((Encodable.decode (Nat.unpair q).1).getD []) <;> rfl

theorem Ok.comp [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω'} {ν : Measure Ω} {S : Stage Ω}
    (h : S.Ok ν) {ψ : Ω' → Ω} (hψ : MeasurePreserving ψ μ ν) : (S.comp ψ).Ok μ where
  pos := h.pos
  finite := h.finite.comp hψ.measurable
  law := (P599.map_pull hψ h.finite.aemeasurable).trans h.law
  tree := h.tree.comp hψ.measurable
  area := h.area.comp hψ.measurable
  read := (read_comp S ψ) ▸ h.read.comp hψ.measurable
  chart := h.chart.comp hψ.measurable
  chart_symm := h.chart_symm.comp hψ.measurable
  sound := (hψ.quasiMeasurePreserving.ae h.sound).mono fun _ h => ⟨h.positive,h.area,h.loops⟩

end Stage

variable {Ω : Type} [MeasurableSpace Ω]

def stageAt (x : RawSurfaceData Ω) (j : ℕ) : Stage Ω :=
  ⟨x.primary.scale j,x.primary.finite j,fun ω => x.primary.placement ω j⟩

theorem read_stageAt (x : RawSurfaceData Ω) (j : ℕ) :
    (primaryExperiment x.primary).finiteRead j = (stageAt x j).read := by
  funext ω q
  simp only [primaryExperiment,primaryFiniteRead,Stage.read,stageAt]
  cases finiteCaller (x.primary.finite j ω) ((Encodable.decode (Nat.unpair q).1).getD []) <;> rfl

/-- Every stage of an extraction is sound. -/
theorem ok_of {x : RawSurfaceData Ω} (h : IsRawChartExtraction x) (j : ℕ) : (stageAt x j).Ok x.primary.law := by
  obtain ⟨⟨⟨⟨h1,h2,h3,h4,h5,⟨⟨a1,a2,a3,a4,a5⟩,a6,a7⟩,h7⟩,h13⟩,k1,k2,k3,k4,k5⟩,c,-⟩ := h
  refine ⟨(h2 j).1,(h2 j).2.1,(h2 j).2.2,a1 j,a3 j,read_stageAt x j ▸ a6 j,(c j).1,(c j).2,k5.mono fun ω hω => ?_⟩
  obtain ⟨b1,b2,b3,⟨η,b4,-⟩,-⟩ := hω
  exact ⟨b1 j,b3.1 j,η j,b4 j⟩

section shift
variable {N : ℕ}

theorem ev {p : ℕ → Prop} (N : ℕ) (h : ∀ᶠ j in atTop, p (j + N)) : ∀ᶠ j in atTop, p j := by
  rw [← map_add_atTop_eq_nat N]; exact h

theorem tend {A : Type*} {l : Filter A} {f : ℕ → A} (N : ℕ) (h : Tendsto (fun j => f (j + N)) atTop l) :
    Tendsto f atTop l := (tendsto_add_atTop_iff_nat N).1 h

theorem upper (N : ℕ) (A : ℕ → Set ST1.Sphere) :
    spatialUpperLimit (fun j => A (j + N)) = spatialUpperLimit A := by
  apply Subset.antisymm
  · refine subset_iInter fun k => (iInter_subset _ k).trans (closure_mono ?_)
    exact iUnion₂_subset fun j hj => subset_iUnion₂_of_subset (j + N) (show k ≤ j + N by omega) subset_rfl
  · refine subset_iInter fun k => (iInter_subset _ (k + N)).trans (closure_mono ?_)
    refine iUnion₂_subset fun j hj => subset_iUnion₂_of_subset (j - N) (show k ≤ j - N by omega) ?_
    change A j ⊆ A (j - N + N)
    rw [Nat.sub_add_cancel (by omega)]

/-- Late members of a sequence are given by b, the first N by a. -/
theorem extend {T : ℕ → Type*} (N : ℕ) (a : ∀ n, T n) (b : ∀ n, T (n + N)) :
    ∃ c : ∀ n, T n, (∀ n, c (n + N) = b n) ∧
      ∀ P : ∀ n, T n → Prop, (∀ n, P n (a n)) → (∀ n, P (n + N) (b n)) → ∀ n, P n (c n) := by
  have key : ∀ n, ∃ t : T n, (∀ m (h : m + N = n), t = h ▸ b m) ∧ ((∃ m, m + N = n) ∨ t = a n) := fun n => by
    by_cases h : N ≤ n
    · refine ⟨(Nat.sub_add_cancel h) ▸ b (n - N),fun m hm => ?_,.inl ⟨_,Nat.sub_add_cancel h⟩⟩
      subst hm
      have : ∀ (l : ℕ) (e : l = m) (e' : l + N = m + N), (e' ▸ b l : T (m + N)) = b m := by
        intro l e e'; subst e; rfl
      exact this _ (by omega) _
    · exact ⟨a n,fun m hm => absurd hm (by omega),.inr rfl⟩
  choose c h1 h2 using key
  refine ⟨c,fun n => h1 _ n rfl,fun P ha hb n => ?_⟩
  rcases h2 n with ⟨m,rfl⟩ | h
  · rw [h1 _ m rfl]; exact hb m
  · rw [h]; exact ha n

theorem finiteWeakly {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : ℕ → Measure E} {ν : Measure E}
    (h : S09.FiniteWeakly (fun n => μ (n + N)) ν) (h0 : ∀ n, IsFiniteMeasure (μ n)) : S09.FiniteWeakly μ ν :=
  ⟨h0,h.2.1,fun f hf hb => tend N (h.2.2 f hf hb)⟩

theorem fullLoop {x : ℕ → S09.FiniteSample} {y : S09.SphereSample} {H : ∀ n, S09.Source (x n) ≃ₜ ST3.Sphere}
    (h : S09.FullLoopComparison (fun n => x (n + N)) y fun n => H (n + N))
    (ha : ∀ n, ∃ η : S09.SourceLoop (x n) → ST3.ParametrizedLoop, ∀ i, Function.Injective (η i) ∧
      range (η i) = H n '' ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
        (ST1.representative (x n).2.1).2 i) : S09.FullLoopComparison x y H := by
  obtain ⟨η,h1,h2⟩ := h
  choose a ha using ha
  obtain ⟨c,hc,hP⟩ := extend (T := fun n => S09.SourceLoop (x n) → ST3.ParametrizedLoop) N a η
  refine ⟨c,hP (fun n η => ∀ i, Function.Injective (η i) ∧ range (η i) = H n ''
    ST1.interfaceTrace (ST1.representative (x n).2.1).1.val (ST1.representative (x n).2.1).2 i) ha h1,
    fun ε hε => ev N ?_⟩
  simp only [hc]
  exact h2 ε hε

theorem marked {x : ℕ → S09.FiniteMarked} {y : S09.SphereMarked}
    (h : S09.MarkedComparison (fun n => x (n + N)) y)
    (ha : ∀ n, ∃ H : S09.Source (x n).1 ≃ₜ ST3.Sphere, S09.PositivePlacement (x n).1 H ∧
      IsFiniteMeasure (S09.placedArea (x n).1 H) ∧
      ∃ η : S09.SourceLoop (x n).1 → ST3.ParametrizedLoop, ∀ i, Function.Injective (η i) ∧
      range (η i) = H '' ST1.interfaceTrace (ST1.representative (x n).1.2.1).1.val
        (ST1.representative (x n).1.2.1).2 i) : S09.MarkedComparison x y := by
  obtain ⟨H,η,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  choose H₀ a1 a2 a3 using ha
  choose η₀ a3 using a3
  obtain ⟨c,hc,hP⟩ := extend (T := fun n => (S09.Source (x n).1 ≃ₜ ST3.Sphere) × ST3.ParametrizedLoop) N
    (fun n => (H₀ n,η₀ n (x n).2.1)) (fun n => (H n,η n))
  have e1 : ∀ n, (c (n + N)).1 = H n := fun n => by rw [hc]
  have e2 : ∀ n, (c (n + N)).2 = η n := fun n => by rw [hc]
  obtain ⟨-,l1,-⟩ := id h4
  refine ⟨fun n => (c n).1,fun n => (c n).2,
    hP (fun n c => S09.PositivePlacement (x n).1 c.1) a1 h1,fun ε hε => ev N ?_,
    finiteWeakly (N := N) ?_ (hP (fun n c => IsFiniteMeasure (S09.placedArea (x n).1 c.1)) a2 h3.1),
    fullLoop (N := N) ?_ (hP (fun n c => ∃ η : S09.SourceLoop (x n).1 → ST3.ParametrizedLoop,
      ∀ i, Function.Injective (η i) ∧ range (η i) = c.1 '' ST1.interfaceTrace
        (ST1.representative (x n).1.2.1).1.val (ST1.representative (x n).1.2.1).2 i)
        (fun n => ⟨_,a3 n⟩) fun n => ⟨_,h4.choose_spec.1 n⟩),
    hP (fun n c => Function.Injective c.2 ∧ range c.2 = c.1 '' ST1.interfaceTrace
        (ST1.representative (x n).1.2.1).1.val (ST1.representative (x n).1.2.1).2 (x n).2.1)
        (fun n => a3 n _) h5,tend N ?_,fun side => tend N ?_,fun i => tend N ?_,fun flip => tend N (h9 flip),
    tend N h10⟩
  · simp only [e1]; exact h2 ε hε
  · simp only [e1]; exact h3
  · simp only [e1]; exact h4
  · simp only [e2]; exact h6
  · simp only [e1,e2]; exact h7 side
  · simp only [e1]; exact h8 i

end shift
end CriticalFK.P1642
