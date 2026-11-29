{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ObservationSquare where

-- Read the entire square of a path of meridian observations.  Rebase
-- both endpoint rows by their actual fixed-pole readings; the complete
-- observation equality then produces both pole caps and the square
-- equality.  No truncation or uniqueness of square fillers is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.ExteriorCancellation as E

private variable ℓQ ℓX : Level

module Observation (Q : Type ℓQ) (X : Type ℓX) where
  Data : Type (ℓ-max ℓQ ℓX)
  Data = Σ[ n ∈ X ] Σ[ s ∈ X ] (Q → n ≡ s)

  north south : Data → X
  north o = o .fst
  south o = o .snd .fst
  rays : (o : Data) → Q → north o ≡ south o
  rays o = o .snd .snd

  fixed : (n s : X) → (Q → n ≡ s) → Data
  fixed n s r = n , s , r

  extract : {a b : Data} (H : a ≡ b) (q : Q)
    → E.Box (cong north H) (cong south H) (rays a q) (rays b q)
  extract H q i j = rays (H i) q j

  change-path : {a b : Data} {H K : a ≡ b} (h : H ≡ K) (q : Q)
    → E.change (cong (cong north) h) (cong (cong south) h) refl refl
        (extract H q) ≡ extract K q
  change-path h q = fromPathP (λ i → extract (h i) q)

  module Marked {n₀ s₀ n₁ s₁ : X}
    {r₀ r₀′ : Q → n₀ ≡ s₀} {r₁ r₁′ : Q → n₁ ≡ s₁}
    (m₀ : (q : Q) → r₀ q ≡ r₀′ q) (m₁ : (q : Q) → r₁ q ≡ r₁′ q)
    (H : fixed n₀ s₀ r₀ ≡ fixed n₁ s₁ r₁) where

    first : fixed n₀ s₀ r₀ ≡ fixed n₀ s₀ r₀′
    first i = fixed n₀ s₀ (λ q → m₀ q i)
    last : fixed n₁ s₁ r₁ ≡ fixed n₁ s₁ r₁′
    last i = fixed n₁ s₁ (λ q → m₁ q i)

    rebased : fixed n₀ s₀ r₀′ ≡ fixed n₁ s₁ r₁′
    rebased = sym first ∙∙ H ∙∙ last
    normalized : fixed n₀ s₀ r₀′ ≡ fixed n₁ s₁ r₁′
    normalized = sym first ∙ H ∙ last
    rebase-computes : rebased ≡ normalized
    rebase-computes = doubleCompPath≡compPath (sym first) H last

    filler : PathP (λ i → first i ≡ last i) H rebased
    filler = doubleCompPath-filler (sym first) H last

    north-reading : cong north H ≡ cong north rebased
    north-reading i j = north (filler i j)
    south-reading : cong south H ≡ cong south rebased
    south-reading i j = south (filler i j)

    square-reading : (q : Q)
      → E.change north-reading south-reading (m₀ q) (m₁ q) (extract H q)
        ≡ extract rebased q
    square-reading q = fromPathP
      {A = λ i → E.Box (north-reading i) (south-reading i) (m₀ q i) (m₁ q i)}
      (λ i j k → rays (filler i j) q k)

    module Compared (K : fixed n₀ s₀ r₀′ ≡ fixed n₁ s₁ r₁′)
      (law : normalized ≡ K) where
      whole : rebased ≡ K
      whole = rebase-computes ∙ law

      north-cap : cong north H ≡ cong north K
      north-cap = north-reading ∙ cong (cong north) whole
      south-cap : cong south H ≡ cong south K
      south-cap = south-reading ∙ cong (cong south) whole

      square : (q : Q)
        → E.change north-cap south-cap (m₀ q) (m₁ q) (extract H q)
          ≡ extract K q
      square q =
        (λ i → E.change north-cap south-cap
          (rUnit (m₀ q) i) (rUnit (m₁ q) i) (extract H q))
        ∙ sym (E.compose-change north-reading south-reading (m₀ q) (m₁ q)
          (cong (cong north) whole) (cong (cong south) whole) refl refl (extract H q))
        ∙ cong (E.change (cong (cong north) whole) (cong (cong south) whole) refl refl)
          (square-reading q)
        ∙ change-path whole q
