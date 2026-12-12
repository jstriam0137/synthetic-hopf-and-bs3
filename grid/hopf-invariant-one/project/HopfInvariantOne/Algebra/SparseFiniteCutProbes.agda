{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseFiniteCutProbes where

-- Eleven literal four-arrow row probes form the identity minor on the
-- eleven non-cycle source candidates, and vanish on both remaining
-- columns. Agda verifies the complete finite matrix (all six orders)
-- by definitional computation; the external generator is not trusted.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.List.Base using ([]; _∷_; map)
open import HopfInvariantOne.Algebra.BooleanReflection
  using (Index; first; next; allIndex; allIndex-sound; boolEq; boolEq-sound)
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T

data Probe : Type₀ where
  qO qL₁ qL₂ qL₃ qL₄ qL₅ qL₆ qM₁ qM₂ qT₁ qT₂ : Probe
row : Probe → P.Four
row qO = (0 , 1) , (0 , 2) , (0 , 5) , (1 , 6)
row qL₁ = (0 , 3) , (1 , 4) , (2 , 6) , (4 , 5)
row qL₂ = (0 , 3) , (1 , 4) , (2 , 5) , (4 , 6)
row qL₃ = (0 , 4) , (1 , 3) , (2 , 6) , (4 , 5)
row qL₄ = (0 , 4) , (1 , 6) , (2 , 3) , (4 , 5)
row qL₅ = (0 , 4) , (1 , 3) , (2 , 5) , (4 , 6)
row qL₆ = (0 , 4) , (1 , 5) , (2 , 3) , (4 , 6)
row qM₁ = (0 , 2) , (1 , 3) , (3 , 6) , (5 , 6)
row qM₂ = (0 , 3) , (1 , 2) , (3 , 6) , (5 , 6)
row qT₁ = (0 , 2) , (1 , 3) , (3 , 5) , (6 , 7)
row qT₂ = (0 , 3) , (1 , 2) , (3 , 5) , (6 , 7)
which : Probe → T.Label
which qO = T.odds
which qL₁ = T.l₁
which qL₂ = T.l₂
which qL₃ = T.l₃
which qL₄ = T.l₄
which qL₅ = T.l₅
which qL₆ = T.l₆
which qM₁ = T.m₁
which qM₂ = T.m₂
which qT₁ = T.t₁
which qT₂ = T.t₂
match : Probe → T.Label → Bool
match qO T.odds = true
match qL₁ T.l₁ = true
match qL₂ T.l₂ = true
match qL₃ T.l₃ = true
match qL₄ T.l₄ = true
match qL₅ T.l₅ = true
match qL₆ T.l₆ = true
match qM₁ T.m₁ = true
match qM₂ T.m₂ = true
match qT₁ T.t₁ = true
match qT₂ T.t₂ = true
match _ _ = false

triple : {X : Type₀} → R.Triple X → Cubical.Data.List.Base.List X
triple (a , b , c) = a ∷ b ∷ c ∷ []
word : R.Order → T.Label → E.Word
word o l = triple (R.order o (T.Construction.candidate 0 l))
entry : Probe → T.Label → R.Order → Bool
entry q l o = P.parity (P.read (row q)) (E.cuts (word o l))

private
  import Cubical.Data.Vec.Base as V

  lookup : ∀ {ℓ n} {A : Type ℓ} → V.Vec A n → Index n → A
  lookup xs first = V.head xs
  lookup xs (next i) = lookup (V.tail xs) i

  -- Numeric table positions are clamped; every witness below is in range.
  position : ∀ {n} → ℕ → Index (suc n)
  position zero = first
  position {zero} (suc k) = first
  position {suc n} (suc k) = next (position {n} k)

  probes : V.Vec Probe 11
  probes = qO V.∷ qL₁ V.∷ qL₂ V.∷ qL₃ V.∷ qL₄ V.∷ qL₅ V.∷ qL₆ V.∷ qM₁ V.∷ qM₂ V.∷ qT₁ V.∷ qT₂ V.∷
    V.[]

  allProbe : (Probe → Bool) → Bool
  allProbe f = allIndex 11 (λ i → f (lookup probes i))
  getProbe : (f : Probe → Bool) → allProbe f ≡ true → (v : Probe) → f v ≡ true
  getProbe f h qO = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 0)
  getProbe f h qL₁ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 1)
  getProbe f h qL₂ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 2)
  getProbe f h qL₃ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 3)
  getProbe f h qL₄ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 4)
  getProbe f h qL₅ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 5)
  getProbe f h qL₆ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 6)
  getProbe f h qM₁ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 7)
  getProbe f h qM₂ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 8)
  getProbe f h qT₁ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 9)
  getProbe f h qT₂ = allIndex-sound 11 (λ i → f (lookup probes i)) h (position 10)

  labels : V.Vec T.Label 13
  labels = T.square V.∷ T.neighbours V.∷ T.odds V.∷ T.l₁ V.∷ T.l₂ V.∷ T.l₃ V.∷ T.l₄ V.∷ T.l₅ V.∷
    T.l₆ V.∷ T.m₁ V.∷ T.m₂ V.∷ T.t₁ V.∷ T.t₂ V.∷ V.[]

  allLabel : (T.Label → Bool) → Bool
  allLabel f = allIndex 13 (λ i → f (lookup labels i))
  getLabel : (f : T.Label → Bool) → allLabel f ≡ true → (v : T.Label) → f v ≡ true
  getLabel f h T.square = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 0)
  getLabel f h T.neighbours = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 1)
  getLabel f h T.odds = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 2)
  getLabel f h T.l₁ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 3)
  getLabel f h T.l₂ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 4)
  getLabel f h T.l₃ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 5)
  getLabel f h T.l₄ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 6)
  getLabel f h T.l₅ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 7)
  getLabel f h T.l₆ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 8)
  getLabel f h T.m₁ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 9)
  getLabel f h T.m₂ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 10)
  getLabel f h T.t₁ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 11)
  getLabel f h T.t₂ = allIndex-sound 13 (λ i → f (lookup labels i)) h (position 12)

  orders : V.Vec R.Order 6
  orders = R.abc V.∷ R.acb V.∷ R.bac V.∷ R.bca V.∷ R.cab V.∷ R.cba V.∷ V.[]

  allOrder : (R.Order → Bool) → Bool
  allOrder f = allIndex 6 (λ i → f (lookup orders i))
  getOrder : (f : R.Order → Bool) → allOrder f ≡ true → (v : R.Order) → f v ≡ true
  getOrder f h R.abc = allIndex-sound 6 (λ i → f (lookup orders i)) h (position 0)
  getOrder f h R.acb = allIndex-sound 6 (λ i → f (lookup orders i)) h (position 1)
  getOrder f h R.bac = allIndex-sound 6 (λ i → f (lookup orders i)) h (position 2)
  getOrder f h R.bca = allIndex-sound 6 (λ i → f (lookup orders i)) h (position 3)
  getOrder f h R.cab = allIndex-sound 6 (λ i → f (lookup orders i)) h (position 4)
  getOrder f h R.cba = allIndex-sound 6 (λ i → f (lookup orders i)) h (position 5)

  eqEntry : Probe → T.Label → R.Order → Bool
  eqEntry q l o = boolEq (entry q l o) (match q l)
  labelTest : Probe → T.Label → Bool
  labelTest q l = allOrder (eqEntry q l)
  probeTest : Probe → Bool
  probeTest q = allLabel (labelTest q)
  verified : allProbe probeTest ≡ true
  verified = refl

identity-minor : (q : Probe) (l : T.Label) (o : R.Order) → entry q l o ≡ match q l
identity-minor q l o = boolEq-sound (entry q l o) (match q l)
  (getOrder (eqEntry q l) (getLabel (labelTest q) (getProbe probeTest verified q) l) o)
