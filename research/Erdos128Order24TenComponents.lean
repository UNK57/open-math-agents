import Mathlib.Tactic

namespace Erdos128Order24TenComponents

abbrev Component := ℕ × ℕ

def valid (c : Component) : Prop := 1 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ 4
def vertices (cs : List Component) : ℕ := (cs.map fun c => c.1 + c.2).sum
def edges (cs : List Component) : ℕ := (cs.map fun c => c.1 * c.2).sum

private theorem sum_bound (cs : List Component) (a b : ℕ)
    (h : ∀ c ∈ cs, a * (c.1 * c.2) ≤ b * (c.1 + c.2)) :
    a * edges cs ≤ b * vertices cs := by
  induction cs with
  | nil => simp [edges, vertices]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simpa [edges, vertices, Nat.mul_add] using Nat.add_le_add hc ht

private theorem smaller_side_bounds (c : Component) (h : valid c) (hs : c.1 ≤ 2) :
    3 * (c.1 * c.2) ≤ 4 * (c.1 + c.2) := by
  obtain ⟨p, q⟩ := c
  rcases h with ⟨hp, hpq, hq⟩
  dsimp at *
  interval_cases p <;> interval_cases q <;> decide

private theorem no_two_four_bound (c : Component) (h : valid c) (hs : c.1 ≤ 2)
    (hne : c ≠ (2, 4)) : 5 * (c.1 * c.2) ≤ 6 * (c.1 + c.2) := by
  obtain ⟨p, q⟩ := c
  rcases h with ⟨hp, hpq, hq⟩
  dsimp at *
  interval_cases p <;> interval_cases q <;> first | contradiction | decide

private theorem max_two_bound (c : Component) (h : valid c) (hs : c.2 ≤ 2) :
    c.1 * c.2 ≤ c.1 + c.2 := by
  obtain ⟨p, q⟩ := c
  rcases h with ⟨hp, hpq, hq⟩
  dsimp at *
  have hp2 : p ≤ 2 := hpq.trans hs
  interval_cases p <;> interval_cases q <;> decide

/-- Dense twelve-sets in the fourteen outside vertices force either a
four-by-four component or two components with the indicated large sides. -/
theorem component_alternatives (cs : List Component)
    (hValid : ∀ c ∈ cs, valid c) (hVertices : vertices cs ≤ 14)
    (hEdges : 18 ≤ edges cs)
    (hDelete : ∀ c ∈ cs, 2 ≤ c.1 → 12 + 2 * c.2 ≤ edges cs) :
    (4, 4) ∈ cs ∨
      ∃ (before : List Component) (c : Component) (after : List Component),
        cs = before ++ c :: after ∧ 3 ≤ c.1 ∧ ∃ d ∈ before ++ after, 3 ≤ d.2 := by
  by_cases hFour : (4, 4) ∈ cs
  · exact Or.inl hFour
  apply Or.inr
  by_cases hBig : ∃ c ∈ cs, 3 ≤ c.1
  · obtain ⟨c, hc, hLeft⟩ := hBig
    obtain ⟨before, after, rfl⟩ := List.append_of_mem hc
    by_cases hSecond : ∃ d ∈ before ++ after, 3 ≤ d.2
    · exact ⟨before, c, after, rfl, hLeft, hSecond⟩
    exfalso
    have hOther (d : Component) (hd : d ∈ before ++ after) : d ∈ before ++ c :: after := by
      simp only [List.mem_append, List.mem_cons] at hd ⊢
      exact hd.imp id Or.inr
    have hRest : edges (before ++ after) ≤ vertices (before ++ after) := by
      have h := sum_bound (before ++ after) 1 1 (fun d hd => by
        have hSmall : d.2 ≤ 2 := by
          by_contra hn
          exact hSecond ⟨d, hd, by omega⟩
        simpa using max_two_bound d (hValid d (hOther d hd)) hSmall)
      simpa using h
    have hVS : vertices (before ++ c :: after) = c.1 + c.2 + vertices (before ++ after) := by
      simp [vertices, List.sum_append, Nat.add_left_comm]
    have hES : edges (before ++ c :: after) = c.1 * c.2 + edges (before ++ after) := by
      simp [edges, List.sum_append, Nat.add_left_comm]
    obtain ⟨p, q⟩ := c
    have hpq := hValid (p, q) (by simp)
    have hNe : (p, q) ≠ (4, 4) := fun h => hFour (by simp [← h])
    have hDrop := hDelete (p, q) (by simp) (by omega)
    rw [hVS] at hVertices
    rw [hES] at hEdges hDrop
    rcases hpq with ⟨hp, hpq, hq⟩
    dsimp at hLeft hp hpq hq hDrop hVertices hEdges
    have hp4 : p ≤ 4 := hpq.trans hq
    interval_cases p <;> interval_cases q <;> first | contradiction | omega
  · exfalso
    have hSmall (c : Component) (hc : c ∈ cs) : c.1 ≤ 2 := by
      by_contra hn
      exact hBig ⟨c, hc, by omega⟩
    have hRough := sum_bound cs 3 4
      (fun c hc => smaller_side_bounds c (hValid c hc) (hSmall c hc))
    have hNo (c : Component) (hc : c ∈ cs) : c ≠ (2, 4) := by
      rintro rfl
      have h := hDelete (2, 4) hc (by decide)
      omega
    have hSharp := sum_bound cs 5 6
      (fun c hc => no_two_four_bound c (hValid c hc) (hSmall c hc) (hNo c hc))
    omega

theorem witness_budget {k : ℕ} (hMin : 3 ≤ k) (hMax : k ≤ 4) :
    6 - k ≤ 10 - 2 * k ∧ 3 * (6 - k) + 2 ≤ 11 := by
  omega

end Erdos128Order24TenComponents

#print axioms Erdos128Order24TenComponents.component_alternatives
#print axioms Erdos128Order24TenComponents.witness_budget
