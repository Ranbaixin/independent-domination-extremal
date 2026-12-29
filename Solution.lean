module
public import Minimum
public import FortyFive

/-! The compared results. The statement-only Challenge module is not a dependency. -/
@[expose] public section
namespace MaxInd
variable {V : Type}

/-- There is an independent dominating set of size at most 2 + 3n/128. -/
theorem upperBound (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x)) :
    ∃ S, maximalIndependent A S ∧ 128 * sz L S ≤ 256 + 3 * L.length :=
  independentDomination L A hn hc hs hlo hi ha

/-- Every positive t gives a connected graph on 384t vertices with minimum 9t + 2. -/
theorem attainment (t : Nat) (ht : 1 ≤ t) :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 384*t ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A (9*t+2) :=
  sharpFamily t ht

/-- Equality is attainable in connected graphs precisely at the positive multiples of 384. -/
theorem exactOrders (n : Nat) (hn : 0 < n) :
    (∃ (V : Type) (L : List V) (A : V → V → Prop) (k : Nat),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = n ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A k ∧ 128*k = 256 + 3*n) ↔ 384 ∣ n :=
  equalityOrders n hn

/-- Up to order 44, some independent dominating set has at most two vertices. -/
theorem belowFortyFive (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (h44 : L.length ≤ 44) :
    ∃ S, maximalIndependent A S ∧ sz L S ≤ 2 :=
  smallMaximal L A hn hc hs hlo hi ha h44

/-- At order 45 the known grid gives a connected example with minimum three. -/
theorem firstExample :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 45 ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A 3 :=
  fortyFiveWitness


/-- A 45-vertex graph in the class with minimum at least three has
nine maximum-degree vertices and their common degree is 24. -/
theorem atFortyFive (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S)
    (h45 : L.length = 45) :
    sz L (maxSet L A) = 9 ∧ (∀ u, maxSet L A u → sz L (A u) = 24) := by
  obtain ⟨hm, _, _, hu⟩ := parameters45 L A hn hc hs hlo hi ha hq h45
  exact ⟨hm, fun u h => (hu u h).2⟩

end MaxInd
