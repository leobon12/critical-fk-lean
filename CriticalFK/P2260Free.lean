import CriticalFK.P2260Climb
import CriticalFK.P2262Settle

/-! P2260, part 3 (one sample). The places which are not lost (`P2262.Clean`) satisfy `Avoid`; so the climb of part 2 can begin at the partner slot of any bridge (`land`): it lies inside of one side of one ring, open to the roof of the caller,
its height was no value of the side before the jump, and the callers above saw it at one height which is no value of their side, or never. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2260
open I01 S08 P1153 P1374 P1644 P2179 P2250 P2262
open P143 (Val)
open P1798 (sg ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt Goes)
open P1823 (Stop)
open P2220 (side_len stay)
open P2036 (nd)
open P2153 (roof)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {v : ℕ → ℕ}

/-- The places which are not lost. -/
def Free (y : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (x : ℝ) : Prop :=
  ∀ σ l, S48.sideAddress σ l = a → ∀ t c, ¬ Lost (upPath (y.primary.limit ω) σ l) (upSrc (y.primary.limit ω) σ l) t c l.length x

theorem place_put (T : Tidy y ω) (a : S12.Address) : ∃ β, ∀ k m h, place (nd (surfaceInput y ω) a) k m h = put (path (nd (surfaceInput y ω) a)) (src β ((y.primary.limit ω).sources (Encodable.encode a))) k m h := by
  obtain ⟨β, hβ⟩ := source_or T.calm.fit T.sourced a
  refine ⟨β, fun k m h => ?_⟩
  rw [← hβ]; rfl

theorem avoid_of (T : Tidy y ω) : Avoid (surfaceInput y ω) (Free y ω) := by
  intro a i k τ x hb hs' h0 h1 hN
  have S := T.calm
  obtain ⟨β, hβ⟩ := place_put T a
  obtain ⟨σ, l, hl⟩ : ∃ σ l, S48.sideAddress σ l = a := ⟨_, _, P661.sideAddress_sideOf a⟩
  have hb' := hb
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := hb'
  cases Option.some.inj ((S.ready.facts.node_at a).symm.trans b1)
  cases Option.some.inj ((S.ready.facts.node_at _).symm.trans b2)
  rw [hs'] at b6
  simp only [Bool.false_eq_true, ite_false] at b6
  set p := nd (surfaceInput y ω) a with hp
  set P₀ := perimOf (nd (surfaceInput y ω) (kid a i)) with hP₀
  have nb := P143.leftNeBot b4
  have hL : Function.leftLim (side (path p) k).val τ = sideOf p k τ + P₀ := leftLim_eq_of_tendsto b6
  have hJ : J (side (path p) k).val τ := by
    unfold J; rw [hL]; change sideOf p k τ + P₀ ≠ sideOf p k τ; linarith
  have hlev : P2262.lev (path p) k τ x = lev p (nd (surfaceInput y ω) (kid a i)) k τ x := by
    unfold P2262.lev lev; rw [hL]; rfl
  have key : ∀ (r : ℝ≥0) (m : ℤ) t c σ l, S48.sideAddress σ l = a → ¬ ((0 < tot (path p) r ∧ Val (side (path p) k).val r (P2262.lev (path p) k τ x)) ∨
      place p k m (P2262.lev (path p) k τ x) = 0 ∨
      Lost (upPath (y.primary.limit ω) σ l) (upSrc (y.primary.limit ω) σ l) t c l.length (place p k m (P2262.lev (path p) k τ x))) := by
    intro r m t c σ l hl h
    refine hN σ (l ++ [i]) (by rw [side_concat, hl]) (Function.update t l.length (τ, r)) (Function.update c l.length (k, m, β)) ?_
    rw [List.length_append, List.length_singleton]
    unfold Lost
    have e1 : upPath (y.primary.limit ω) σ (l ++ [i]) l.length = path p := by
      unfold upPath; rw [List.take_left' rfl, hl]; rfl
    have e2 : upSrc (y.primary.limit ω) σ (l ++ [i]) l.length = (y.primary.limit ω).sources (Encodable.encode a) := by
      unfold upSrc; rw [List.take_left' rfl, hl]
    simp only [Function.update_self, e1, e2, ← hβ]
    refine ⟨hJ, h.imp_right fun h => h.imp_right (lost_congr l.length (fun j hj => ⟨?_, ?_, ?_, ?_⟩) _)⟩
    · unfold upPath; rw [List.take_append_of_le_length hj.le]
    · unfold upSrc; rw [List.take_append_of_le_length hj.le]
    · rw [Function.update_of_ne hj.ne]
    · rw [Function.update_of_ne hj.ne]
  rw [hlev] at key
  exact ⟨fun t ht h => key t 0 (fun _ => 0) (fun _ => (0, 0, false)) σ l hl (.inl ⟨add_pos (S.ready.pos a 0 t ht) (S.ready.pos a 1 t ht), h⟩),
    fun m => ⟨fun h => key 0 m (fun _ => 0) (fun _ => (0, 0, false)) σ l hl (.inr (.inl h)), fun σ l hl t c h => key 0 m t c σ l hl (.inr (.inr h))⟩⟩

/-- **The partner slot of a bridge.** -/
theorem land (T : Tidy y ω) (S : Still y ω) {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k τ) (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = false)
    {I : ℕ → ℕ} (hI : P1847.Kid y.primary ω a (nd (surfaceInput y ω) a) τ I i) (hv : ∀ᶠ j in atTop, Sit (y.primary.finite j ω) a (I j) (sg k) (len y.primary ω a j (I j + 1) k + 1) (v j)) :
    Found y ω v (roof (surfaceInput y ω) a) ∧ Up y ω v a ∧ Goes y (fun j => len y.primary ω a j (I j + 1) k + 1) (sideOf (nd (surfaceInput y ω) a) k τ) ∧
      ∀ r < τ, ¬ Val (sideOf (nd (surfaceInput y ω) a) k) r (sideOf (nd (surfaceInput y ω) a) k τ) := by
  have F := S.calm.ready.facts
  have g := S.calm.fit.sam.fine.base
  have hP := g.scale
  have hw := F.tree.node a
  obtain ⟨hG, -⟩ := F.jump_of hb
  obtain ⟨b5, b4, b3, b6⟩ := jump_lim S hb
  rw [hs] at b6
  simp only [Bool.false_eq_true, ite_false] at b6
  set p := nd (surfaceInput y ω) a with hp
  set P₀ := perimOf (nd (surfaceInput y ω) (kid a i)) with hP₀
  have nb := P143.leftNeBot b4
  have hL : Function.leftLim (sw p k) τ = sideOf p k τ + P₀ := leftLim_eq_of_tendsto b6
  have pos : 0 < sideOf p k τ := S.calm.ready.pos a k τ b5
  have tot0 : 0 < tot (path p) τ := add_pos (S.calm.ready.pos a 0 τ b5) (S.calm.ready.pos a 1 τ b5)
  have hJ : J (side (path p) k).val τ := by
    unfold J
    rw [show Function.leftLim (side (path p) k).val τ = sideOf p k τ + P₀ from hL]
    change sideOf p k τ + P₀ ≠ sideOf p k τ; linarith
  obtain ⟨σ, l, hl⟩ : ∃ σ l, S48.sideAddress σ l = a := ⟨_, _, P661.sideAddress_sideOf a⟩
  have hfall := fun σ l (hl : S48.sideAddress σ l = a) => hl ▸ T.clean.fall σ l
  have hagain := T.clean.again σ l
  rw [hl] at hagain
  obtain ⟨β, hβ⟩ := place_put T a
  have miss : ∀ r < τ, ¬ Val (sideOf p k) r (sideOf p k τ) := fun r hr h => hagain ⟨(r, τ), tot0, k, hr, hJ, h⟩
  obtain ⟨m, hm, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' b4).1 (b6.eventually_const_lt (show sideOf p k τ + P₀ / 2 < sideOf p k τ + P₀ by linarith))
  obtain ⟨s, s1, s2⟩ := exists_between (show m < τ from hm)
  have hsl : (s : ℝ≥0∞) < life p := lt_trans (ENNReal.coe_lt_coe.2 s2) b5
  have high' : ∀ r, s ≤ r → r < τ → sideOf p k τ + P₀ / 2 < sideOf p k r := fun r r1 r2 => hsub ⟨s1.trans_le r1, r2⟩
  have hs' := high' s le_rfl s2
  obtain ⟨f, hf⟩ := stop_ex g hw hsl
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k τ)) :=
    lim_after g hw b5 hG hI.1 le_rfl ((at_next hG hI.1).tendsto g hw) (.of_forall fun _ => Nat.lt_succ_self _) k
  have hH : Goes y (fun j => len y.primary ω a j (I j + 1) k + 1) (sideOf p k τ) := P2217.add_lim hP 1 lA
  have low' := P2217.stays g hw (S.calm.fine a) s2 b5 hf hG hI.1 (k := k) (fun r r1 r2 => (show sideOf p k τ < sideOf p k τ + P₀ / 2 by linarith).trans (high' r r1 r2)) (by rw [hL]; linarith) hH
  have atF : ∀ᶠ j in atTop, Sit (y.primary.finite j ω) a (f j) (sg k) (len y.primary ω a j (I j + 1) k + 1) (v j) := by
    filter_upwards [hv, low', lt_ev g tendsto_id hf.1 (at_tendsto g hw hI.1) (NNReal.coe_lt_coe.2 s2)] with j ⟨z, hz, k3⟩ k2 k5
    have k5 : f j ≤ I j := le_of_lt k5
    obtain ⟨z0, hz0⟩ := P2078.state_earlier k5 hz
    exact ⟨z0, hz0, (stay hz0 k5 hz fun r a1 a2 => k2 r a1 a2).symm.trans k3⟩
  obtain ⟨g1, g2⟩ := side_up S hsl hf hH atF pos (by linarith) (fun r hr => miss r (lt_of_le_of_lt hr s2)) (fun m h => hfall σ l hl ⟨τ, (k, m, β), (fun _ => 0, fun _ => (0, 0, false)), tot0, hJ, .inl (by rw [hβ] at h; exact h)⟩)
    fun m n k1 k2 k3 k4 => rim_up S (avoid_of T) _ a rfl k1 k2 k3 k4 fun σ l hl t c h => hfall σ l hl ⟨τ, (k, m, β), (t, c), tot0, hJ, .inr (by rw [hβ] at h; exact h)⟩
  exact ⟨g1, g2, hH, miss⟩

end CriticalFK.P2260
#print axioms CriticalFK.P2260.land
