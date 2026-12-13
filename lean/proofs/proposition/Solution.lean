import Target

def StirlingPlane.edges : List (ℕ × ℕ) := [(0,1), (1,2), (2,3), (3,4), (0,4)]

def StirlingPlane.graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (min u.val v.val, max u.val v.val) ∈ StirlingPlane.edges
  symm := ⟨by intro u v h; exact ⟨h.1.symm, by simpa only [min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

instance : DecidableRel StirlingPlane.graph.Adj := fun u v => by
  change Decidable (u ≠ v ∧ (min u.val v.val, max u.val v.val) ∈ StirlingPlane.edges)
  infer_instance

def StirlingPlane.pos : Fin 5 → ℝ × ℝ := ![(0,0), (1,0), (2,0), (2,1), (0,1)]

def StirlingPlane.arc (u v : Fin 5) (t : ℝ) : ℝ × ℝ :=
  ((1-t) * (StirlingPlane.pos u).1 + t * (StirlingPlane.pos v).1,
   (1-t) * (StirlingPlane.pos u).2 + t * (StirlingPlane.pos v).2)

theorem StirlingPlane.pos_inj : Function.Injective StirlingPlane.pos := by
  intro u v heq
  fin_cases u <;> fin_cases v <;> norm_num [StirlingPlane.pos] at *

theorem StirlingPlane.sortedEdges (u v : Fin 5) (hlt : u < v)
    (hadj : StirlingPlane.graph.Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 4) := by
  revert hadj hlt
  fin_cases u <;> fin_cases v <;> decide

theorem StirlingPlane.cont (u v : Fin 5) : Continuous (StirlingPlane.arc u v) := by
  unfold StirlingPlane.arc
  fun_prop

theorem StirlingPlane.arc_inj {u v : Fin 5} (h : u < v) :
    Function.Injective (StirlingPlane.arc u v) := by
  intro s t heq
  have hpos : StirlingPlane.pos u ≠ StirlingPlane.pos v := fun he => h.ne (StirlingPlane.pos_inj he)
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  change (1-s) * (StirlingPlane.pos u).1 + s * (StirlingPlane.pos v).1 =
    (1-t) * (StirlingPlane.pos u).1 + t * (StirlingPlane.pos v).1 at hx
  change (1-s) * (StirlingPlane.pos u).2 + s * (StirlingPlane.pos v).2 =
    (1-t) * (StirlingPlane.pos u).2 + t * (StirlingPlane.pos v).2 at hy
  by_contra hne
  apply hpos
  apply Prod.ext
  · have hp : (s-t) * ((StirlingPlane.pos u).1 - (StirlingPlane.pos v).1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne))
  · have hp : (s-t) * ((StirlingPlane.pos u).2 - (StirlingPlane.pos v).2) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne))

theorem StirlingPlane.interior {u v : Fin 5} {t : ℝ} (huv : u < v)
    (ha : StirlingPlane.graph.Adj u v) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let p := StirlingPlane.arc u v t
    ((u = 0 ∧ v = 1) ∧ (0 < p.1 ∧ p.1 < 1 ∧ p.2 = 0)) ∨
    ((u = 1 ∧ v = 2) ∧ (1 < p.1 ∧ p.1 < 2 ∧ p.2 = 0)) ∨
    ((u = 2 ∧ v = 3) ∧ (p.1 = 2 ∧ 0 < p.2 ∧ p.2 < 1)) ∨
    ((u = 3 ∧ v = 4) ∧ (0 < p.1 ∧ p.1 < 2 ∧ p.2 = 1)) ∨
    ((u = 0 ∧ v = 4) ∧ (p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 1)) := by
  obtain ⟨ht0, ht1⟩ := ht
  rcases StirlingPlane.sortedEdges u v huv ha with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · left
    exact ⟨⟨rfl, rfl⟩, by simpa [StirlingPlane.arc, StirlingPlane.pos] using And.intro ht0 ht1⟩
  · right; left
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    norm_num [StirlingPlane.arc, StirlingPlane.pos]
    constructor <;> linarith
  · right; right; left
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    norm_num [StirlingPlane.arc, StirlingPlane.pos]
    exact ⟨by ring, ht0, ht1⟩
  · right; right; right; left
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    norm_num [StirlingPlane.arc, StirlingPlane.pos]
    exact ⟨by linarith, by linarith⟩
  · right; right; right; right
    exact ⟨⟨rfl, rfl⟩, by simpa [StirlingPlane.arc, StirlingPlane.pos] using And.intro ht0 ht1⟩

theorem StirlingPlane.interior_avoids_vertex {u v : Fin 5} {t : ℝ} (huv : u < v)
    (ha : StirlingPlane.graph.Adj u v) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (w : Fin 5) :
    StirlingPlane.arc u v t ≠ StirlingPlane.pos w := by
  intro heq
  have h := StirlingPlane.interior huv ha ht
  dsimp only at h
  rw [heq] at h
  fin_cases w <;> norm_num [StirlingPlane.pos] at h

theorem StirlingPlane.interiors_disjoint {u v x y : Fin 5} (huv : u < v) (hxy : x < y)
    (ha : StirlingPlane.graph.Adj u v) (hb : StirlingPlane.graph.Adj x y)
    (hne : u ≠ x ∨ v ≠ y) :
    Disjoint (StirlingPlane.arc u v '' Set.Ioo 0 1) (StirlingPlane.arc x y '' Set.Ioo 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
  have h₁ := StirlingPlane.interior huv ha ht
  have h₂ := StirlingPlane.interior hxy hb hs
  dsimp only at h₁ h₂
  rw [heq] at h₂
  rcases h₁ with ⟨⟨rfl, rfl⟩, h₁, h₂a, h₃⟩ | ⟨⟨rfl, rfl⟩, h₁, h₂a, h₃⟩ |
    ⟨⟨rfl, rfl⟩, h₁, h₂a, h₃⟩ | ⟨⟨rfl, rfl⟩, h₁, h₂a, h₃⟩ | ⟨⟨rfl, rfl⟩, h₁, h₂a, h₃⟩ <;>
  rcases h₂ with ⟨⟨rfl, rfl⟩, h₄, h₅, h₆⟩ | ⟨⟨rfl, rfl⟩, h₄, h₅, h₆⟩ |
    ⟨⟨rfl, rfl⟩, h₄, h₅, h₆⟩ | ⟨⟨rfl, rfl⟩, h₄, h₅, h₆⟩ | ⟨⟨rfl, rfl⟩, h₄, h₅, h₆⟩ <;>
  first | exact hne.elim (fun h => h rfl) (fun h => h rfl) | linarith

theorem StirlingPlane.isPlanar : graphicalStirlingPlanar StirlingPlane.graph := by
  refine ⟨StirlingPlane.pos, StirlingPlane.arc, StirlingPlane.pos_inj, ?_, ?_⟩
  · intro u v huv ha
    refine ⟨(StirlingPlane.cont u v).continuousOn, (StirlingPlane.arc_inj huv).injOn,
      ?_, ?_, fun w _ ht => StirlingPlane.interior_avoids_vertex huv ha ht w⟩
    · simp [StirlingPlane.arc]
    · simp [StirlingPlane.arc]
  · exact fun _ _ _ _ => StirlingPlane.interiors_disjoint

def StirlingPlane.supportDecision (p : Equiv.Perm (Fin 5)) :
    Decidable (graphicalStirlingSupported StirlingPlane.graph p) := by
  unfold graphicalStirlingSupported
  infer_instance

def StirlingPlane.filter (k : ℕ) : Finset (Equiv.Perm (Fin 5)) :=
  @Finset.filter _ (fun p => graphicalStirlingSupported StirlingPlane.graph p ∧
    p.partition.parts.card = k)
    (fun p => @instDecidableAnd _ _ (StirlingPlane.supportDecision p) (inferInstance))
    (@Finset.univ _ fintypePerm)

theorem StirlingPlane.countEq (k : ℕ) :
    graphicalStirlingOrdinaryCount StirlingPlane.graph k = (StirlingPlane.filter k).card := by
  unfold graphicalStirlingOrdinaryCount
  congr 1
  ext p
  simp [graphicalStirlingPermutations, StirlingPlane.filter]

theorem StirlingPlane.count1 : (StirlingPlane.filter 1).card = 2 := by decide +kernel
theorem StirlingPlane.count2 : (StirlingPlane.filter 2).card = 0 := by decide +kernel
theorem StirlingPlane.count3 : (StirlingPlane.filter 3).card = 5 := by decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨k₀, hlo, hhi, hinc, hdec⟩ :=
    h 5 StirlingPlane.graph (by decide) StirlingPlane.isPlanar
  by_cases hpeak : k₀ = 1
  · have hstep := hdec 2 (by omega) (by decide)
    rw [StirlingPlane.countEq, StirlingPlane.countEq, StirlingPlane.count2, StirlingPlane.count3] at hstep
    omega
  · have hstep := hinc 1 (by decide) (by omega)
    rw [StirlingPlane.countEq, StirlingPlane.countEq, StirlingPlane.count1, StirlingPlane.count2] at hstep
    omega
