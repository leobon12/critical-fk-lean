import CriticalFK.P1600Env
import CriticalFK.P1386Limit

/-! P1600: the deterministic part of P1386 with "lower profile = upper profile" in place of the convergence of all values. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1600
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P1386

variable {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere}

/-- Lower and upper value of every test agree. -/
def Env (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) : Prop := ∀ q,
  ⨆ k, liminf (fun j => val (f j) q k) atTop = ⨆ k, limsup (fun j => val (f j) q k) atTop

theorem Env.low (h : Env f) {s : ℕ → ℕ} (hs : StrictMono s) (q : ℕ) : low (fun n => f (s n)) q = P1386.low f q :=
  (env_sub (A := fun k j => val (f j) q k) (h q) hs).1

theorem exists_conv (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) : ∃ s : ℕ → ℕ, StrictMono s ∧ Conv fun n => f (s n) := by
  obtain ⟨s, hs, h⟩ := exists_common fun (p : ℕ × ℕ) j => val (f j) p.1 p.2
  exact ⟨s, hs, fun q k => h (q, k)⟩

theorem round_of_near (hc : Env f) (h : Near f (Homeomorph.refl _)) (q : ℕ) : P1386.low f q = round q := by
  obtain ⟨s, hs, hv⟩ := exists_conv f
  rw [← hc.low hs]
  exact P1386.round_of_near hv (fun r hr => h _ (hs.comp hr)) q

theorem near_of_round {a : ℕ → Fin 3 → ST2.Sphere} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (ST2.standardMarks i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) (hc : Env f) (hf : IsRound f) : Near f (Homeomorph.refl _) := by
  intro r hr
  obtain ⟨s, hs, hv⟩ := exists_conv fun n => f (r n)
  have ht := hr.comp hs
  obtain ⟨t, ht', h⟩ := P1386.near_of_round (f := fun n => f (r (s n))) (a := fun n => a (r (s n)))
    (fun i => (ha i).comp ht.tendsto_atTop) (fun n => hm _) hv (fun q hq => (hc.low ht q).trans (hf q hq)) id strictMono_id
  exact ⟨s ∘ t, hs.comp ht', h⟩

end CriticalFK.P1600
