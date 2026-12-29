import CriticalFK.P2030Rel
import CriticalFK.P2136
import CriticalFK.P2078Limits
import CriticalFK.P2068Density
import CriticalFK.P1836Facts
import CriticalFK.P1998Special

/-! P2030: words for the proof of `TiedGap5`, and what one surface gives. The chart e of x is cut again with one new list h' of requests: the same addresses, new bands of the clocks. With the marks f u it cuts x, with the marks g u
it cuts y, into exactly the pieces of e (`Cuts`; `P1995.Exact` with z = 0, a = 1 for x). By the proved pieces of `P1995` both charts settle, on codes c₁ and c₂ with groups, ports and rows of e. `AtCuts Φ`: Φ holds for these two codes. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2030
open S15 I01 P701 P557 P598 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells
open P1995 (Exact Settled)

/-- The addresses of two lists are the same. -/
def SameNames (h h' : ℕ) : Prop := (mosaicRequests h').map MosaicRequest.address = (mosaicRequests h).map MosaicRequest.address

/-- A change of the marks which keeps a density, as long as it stays in the cube. -/
structure Keeps (f : Seeds → Seeds) : Prop where
  measurable : Measurable f
  null : ∀ N, MeasurableSet N → seedsLaw N = 0 → ∀ᵐ w ∂seedsLaw, (∀ key, f w key ∈ Ioo (0 : ℝ) 1) → f w ∉ N

section Topic
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The list h' cuts x with the marks (w,l) and y with the marks (w',l') into the pieces of the chart e of x at p. -/
structure BothCut (c : GridCode) (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (e : LocalChartType) (p : Ω × MosaicMarks) (ω' : Ω') (h' : ℕ) (l : List ℕ) (w : Seeds) (l' : List ℕ) (w' : Seeds) : Prop where
  names : SameNames e.1.key.requests h'
  one : Exact x x 0 1 e p p.1 h' l w
  two : Exact x y (shellShift c) (size c) e p ω' h' l' w'
end Topic

/-- A set G of good points of x, a level m, and a coupling with tied inputs. -/
def OnTies (Φ : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], GridCode → ℕ → RawSurfaceData Ω → RawSurfaceData Ω' → LocalChartType → Set (Ω × MosaicMarks) → ℕ →
    Measure ((Ω × S10.WallSample) × (Ω' × S10.WallSample)) → Prop) : Prop :=
  ForShells fun c i _ _ _ _ x y _ _ => ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), P1629.Normal e.1 → MeasurableSet G → (∀ p ∈ G, Good .marks x (shellBandOf c) (points (shellInner c)) e p) →
    ∀ (S : Finset ℂ) (ρ : ℝ), Off S ρ → ∀ m Γ, P1622.Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, TiedLink c i S ρ m (fieldInput x r.1) (fieldInput y r.2)) → Φ c i x y e G m Γ

/-- **One list cuts both.** For a new list h' the new marks f h' u for x and g h' u for y are functions of the old marks u alone. The ranks for x stay, those for y are new. -/
def Cuts : Prop := ∀ (e : LocalChartType) (i : ℕ), P1629.Normal e.1 → ∃ f g : ℕ → Seeds → Seeds, (∀ h', Keeps (f h') ∧ Keeps (g h')) ∧
  OnTies fun c i' x y e' G m Γ => i' = i → e' = e → ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → P1995.Below m (surfaceInput x r.1.1) (mosaicRequests e.1.key.requests) u →
    ∃ h' l', BothCut c x y e (r.1.1,u) r.2.1 h' u.2 (f h' u.1) l' (g h' u.1)

/-- **Φ holds for the two codes** on which the charts of x and of y settle at a common cut, outside of null sets of points of x and of y. -/
def AtCuts (Φ : FiniteChartCode → FiniteChartCode → Prop) : Prop := OnTies fun c _ x y e G m Γ =>
  ∃ (N : Set (_ × MosaicMarks)) (N' : Set (_ × MosaicMarks)), (MeasurableSet N ∧ (x.primary.law.prod mosaicMarkLaw) N = 0) ∧ (MeasurableSet N' ∧ (y.primary.law.prod mosaicMarkLaw) N' = 0) ∧
    ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → P1995.Below m (surfaceInput x r.1.1) (mosaicRequests e.1.key.requests) u →
      ∀ h' l w l' w', BothCut c x y e (r.1.1,u) r.2.1 h' l w l' w' → (r.1.1,(w,l)) ∉ N → (r.2.1,(w',l')) ∉ N' →
        ∀ c₁ c₂, Settled x x e.1 h' c₁ (r.1.1,u) (r.1.1,(w,l)) → Settled x y e.1 h' c₂ (r.1.1,u) (r.2.1,(w',l')) → Φ c₁ c₂

/-- The same numbers of targets are read. -/
def SameKeys : Prop := AtCuts fun c₁ c₂ => c₁.key.marks = c₂.key.marks
/-- The same signs and the same order of the values of the branches. -/
def SameTransports : Prop := AtCuts fun c₁ c₂ => c₁.transports = c₂.transports

/-! ### The link of x with itself -/

theorem route_refl {m : ℕ} {v : SurfaceInput} {a : S12.Address} (h : ∃ p, nodeAt v a = some p) : P1622.SameRoute m v a v a (OrderIso.refl _) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨rfl,⟨p,p,hp,hp,rfl,Iff.rfl,fun _ => Iff.rfl,fun _ _ _ _ => rfl,?_,?_⟩,fun j k τ hb => ⟨j,hb,rfl,rfl⟩,fun j k τ hb => ⟨j,hb,rfl⟩,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  · intro i _ j _ z w z' w' h1 h2 h3 h4
    cases h1.symm.trans h3; cases h2.symm.trans h4
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro i _ j _ y w y' w' h1 h2 h3 h4
    cases h1.symm.trans h3; cases h2.symm.trans h4
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem below_node {v : SurfaceInput} {a : S12.Address} {i : ℕ} {k τ} (h : BornAt v a i k τ) : ∃ c, nodeAt v (kid a i) = some c := by
  obtain ⟨_,c,-,h,-⟩ := h; exact ⟨c,h⟩

theorem child_refl (v : SurfaceInput) {d : S12.Address} (h : ∃ c, nodeAt v d = some c) : SameChild .marks v d v d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,c,h,h,rfl,rfl,fun _ => rfl⟩

theorem passages_refl (W : Set ℂ) (v : SurfaceInput) : (v,v) ∈ Passages .marks W := by
  intro a s t p hp hst ht _
  have e : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have km : ∀ j k u, BornAt v a j k u → KidMatch .marks W v (kid a j) v (kid a j) := fun j k u h => ⟨Iff.rfl,fun _ => child_refl v (below_node h),rfl,rfl⟩
  exact ⟨a,s,p,p,hp,hp,rfl,Iff.rfl,fun _ => Iff.rfl,by rw [e]; exact ht,by rw [e],fun u k _ _ => ⟨fun j h => ⟨j,h,km j k _ h⟩,fun j h => ⟨j,h,km j k _ h⟩⟩,fun _ _ _ _ _ _ => rfl⟩

theorem ends_refl (W : Set ℂ) (v : SurfaceInput) : (v,v) ∈ Ends .marks W := by
  intro a s p hp _ _ _
  exact ⟨a,s,p,p,hp,hp,rfl,Iff.rfl,fun _ => rfl,fun _ => Iff.rfl,fun _ _ _ => rfl,fun _ => rfl,rfl,
    fun u k _ => ⟨fun j h => ⟨j,h,child_refl v (below_node h)⟩,fun j h => ⟨j,h,child_refl v (below_node h)⟩⟩⟩

theorem unit_one (v : SurfaceInput) : P1622.inUnit 1 v = v := by unfold P1622.inUnit; rw [P887.convertTree_one]

/-- Every input with nodes and a nice exploration is linked with itself. -/
theorem link_refl {v : FieldInput} {U W : Window} {ρ : ℝ} {m : ℕ} (hn : ∀ a, ∃ p, nodeAt v.1 a = some p) {D : K13.Data} (h : K13.Realizes v.1 D) (hD : ∀ n, K13.Met D.1 n → P1860.NiceFan D.1 n) :
    P1995.RootedLink 1 0 1 U W ∅ ρ m v v := by
  refine ⟨P1998.link_one.2 ⟨⟨rfl,fun _ => 0,by rw [Real.log_one, neg_zero]; exact weylChange_const U 0,?_⟩,?_,?_,?_⟩,⟨D,D,h,h,hD,hD,by rw [affine_id]; rfl⟩⟩
  · ext φ
    change _ = (inputFields .marks v).1 φ + regular ⊤ (fun _ => 0) φ
    rw [Lib.N25_2.regular_apply (locallyIntegrable_const 0 |>.locallyIntegrableOn _)]; simp
  · exact ⟨id,fun _ => OrderIso.refl _,rfl,rfl,fun a _ => route_refl (hn a),fun a j _ _ => ⟨j,rfl,fun _ _ h => h⟩⟩
  · unfold P1622.RoutesAgree
    rw [unit_one]
    exact ⟨fun a p hp _ _ => ⟨a,p,hp,rfl,rfl,Iff.rfl,Iff.rfl⟩,passages_refl _ _,fun _ _ _ => rfl⟩
  · unfold P1622.EndsAgree
    rw [unit_one]; exact ends_refl _ _

/-! ### Names -/

theorem below_of {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (F : P1860.Fit x ω) {m h h' : ℕ} (hn : SameNames h h') {u : MosaicMarks}
    (H : P1995.Below m (surfaceInput x ω) (mosaicRequests h) u) {c : FiniteChartCode} (hc : c.key.requests = h') (u' : MosaicMarks) : Below m x c (ω,u') := by
  intro r hr
  rw [hc] at hr
  have h1 : r.address ∈ (mosaicRequests h).map MosaicRequest.address := by rw [← show _ = _ from hn]; exact List.mem_map_of_mem hr
  obtain ⟨s,hs,e⟩ := List.mem_map.1 h1
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hs
  obtain ⟨b,b1,b2⟩ := (H j s hj).1 _ le_rfl
  rw [List.take_length] at b1
  exact ⟨b,b2,e ▸ P2136.follows_of F _ b b1⟩

end CriticalFK.P2030
#print axioms CriticalFK.P2030.link_refl
#print axioms CriticalFK.P2030.below_of
