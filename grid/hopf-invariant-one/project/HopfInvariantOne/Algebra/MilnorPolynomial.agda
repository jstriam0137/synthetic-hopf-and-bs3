{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorPolynomial where

-- The full countable polynomial algebra F₂[ξ₁,ξ₂,...].  Every map below
-- is an actual homomorphism induced from the free-polynomial HIT.  The
-- projection theorem identifies its Milnor coproduct with the formulas
-- used by the finite degree-49 certificate; no Ext comparison is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as P
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as U
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorProjection as MP
open MP using (MilnorMonomial; monomial; twoPower)

MilnorRing : CommRing ℓ-zero
MilnorRing = CP.PolynomialRing ℕ

TensorRing : Type₀ → CommRing ℓ-zero
TensorRing Slots = CP.PolynomialRing (Slots × ℕ)

C² C³ C⁴ : CommRing ℓ-zero
C² = TensorRing (F.Fin 2)
C³ = TensorRing (F.Fin 3)
C⁴ = TensorRing (F.Fin 4)

-- Preservation of arbitrary monomial evaluation, including all higher
-- ξ-generators, by a ring homomorphism.  Source and target universes may
-- differ; the polynomial source is small.
module RingMap {ℓ ℓ'} {A : CommRing ℓ} {B : CommRing ℓ'}
  (f : CommRingHom A B) where
  module A = CommRingStr (A .snd)
  module B = CommRingStr (B .snd)
  module EA = Exponentiation A
  module EB = Exponentiation B
  module MA = MP.InRing A
  module MB = MP.InRing B
  open IsCommRingHom (f .snd)

  power-image : (x : A .fst) (n : ℕ)
    → f .fst (x EA.^ n) ≡ (f .fst x) EB.^ n
  power-image x zero = pres1
  power-image x (suc n) = pres· _ _
    ∙ cong (B._·_ (f .fst x)) (power-image x n)

  higher-image : (v : ℕ → A .fst) (w : ℕ → B .fst)
    → ((n : ℕ) → f .fst (v n) ≡ w n)
    → (hs : List ℕ)
    → f .fst (MA.higherProduct v hs) ≡ MB.higherProduct w hs
  higher-image v w agreement [] = pres1
  higher-image v w agreement (h ∷ hs) = pres· _ _
    ∙ cong₂ B._·_ (agreement (suc (suc (suc h))))
        (higher-image v w agreement hs)

  monomial-image : (v : ℕ → A .fst) (w : ℕ → B .fst)
    → ((n : ℕ) → f .fst (v n) ≡ w n)
    → (m : MilnorMonomial)
    → f .fst (MA.evaluateMonomial v m) ≡ MB.evaluateMonomial w m
  monomial-image v w agreement (monomial a b hs) = pres· _ _
    ∙ cong₂ B._·_
      (pres· _ _ ∙ cong₂ B._·_
        (power-image (v 1) a ∙ cong (EB._^ a) (agreement 1))
        (power-image (v 2) b ∙ cong (EB._^ b) (agreement 2)))
      (higher-image v w agreement hs)

module Slots (S : Type₀) where
  R = TensorRing S
  open CommRingStr (R .snd)
  open Exponentiation R
  module M = MP.InRing R

  -- The raw variable numbered n denotes ξ_(n+1); ξ₀ is the unit.
  ξ : S → ℕ → R .fst
  ξ s zero = 1r
  ξ s (suc n) = CP.Polynomial.var (s , n)

  -- The n+1 summands have i=r,...,r+n.  With r=0 this is exactly
  -- Δξ_n = Σ_(i=0)^n ξ_(n-i)^(2^i) ⊗ ξ_i.
  deltaTail : S → S → ℕ → ℕ → R .fst
  deltaTail l r zero i = (ξ l zero ^ twoPower i) · ξ r i
  deltaTail l r (suc n) i =
    (ξ l (suc n) ^ twoPower i) · ξ r i + deltaTail l r n (suc i)

  deltaGenerator : S → S → ℕ → R .fst
  deltaGenerator l r n = deltaTail l r n zero

  delta-zero : (l r : S) → deltaGenerator l r zero ≡ 1r
  delta-zero l r = ·IdR (1r · 1r) ∙ ·IdL 1r

  slotMonomial : S → MilnorMonomial → R .fst
  slotMonomial s = M.evaluateMonomial (ξ s)

  deltaMonomial : S → S → MilnorMonomial → R .fst
  deltaMonomial l r = M.evaluateMonomial (deltaGenerator l r)

-- Universal evaluation of the full tensor polynomial algebra from
-- values of every ξ-generator in every tensor slot.
module SlotEvaluation {ℓ} (R : CommRing ℓ)
  (coefficients : CommRingHom BoolCR R) (S : Type₀)
  (values : S → ℕ → R .fst)
  (unit-value : (s : S) → values s zero ≡ CommRingStr.1r (R .snd)) where
  module T = Slots S
  module M = MP.InRing R

  hom : CommRingHom (TensorRing S) R
  hom = U.inducedHom R coefficients (λ { (s , n) → values s (suc n) })

  ξ-image : (s : S) (n : ℕ) → hom .fst (T.ξ s n) ≡ values s n
  ξ-image s zero = IsCommRingHom.pres1 (hom .snd) ∙ sym (unit-value s)
  ξ-image s (suc n) = refl

  slot-monomial-image : (s : S) (m : MilnorMonomial)
    → hom .fst (T.slotMonomial s m) ≡ M.evaluateMonomial (values s) m
  slot-monomial-image s = RingMap.monomial-image hom (T.ξ s) (values s) (ξ-image s)

module Single where
  open CommRingStr (MilnorRing .snd)
  module M = MP.InRing MilnorRing

  ξ : ℕ → MilnorRing .fst
  ξ zero = 1r
  ξ (suc n) = CP.Polynomial.var n

  embedMonomial : MilnorMonomial → MilnorRing .fst
  embedMonomial = M.evaluateMonomial ξ

module Two = Slots (F.Fin 2)

coproduct : CommRingHom MilnorRing C²
coproduct = CP.substitution
  (λ n → Two.deltaGenerator F.zero (F.suc F.zero) (suc n))

coproduct-generator : (n : ℕ)
  → coproduct .fst (Single.ξ n) ≡ Two.deltaGenerator F.zero (F.suc F.zero) n
coproduct-generator zero = IsCommRingHom.pres1 (coproduct .snd)
  ∙ sym (Two.delta-zero F.zero (F.suc F.zero))
coproduct-generator (suc n) = refl

coproduct-monomial : (m : MilnorMonomial)
  → coproduct .fst (Single.embedMonomial m)
    ≡ Two.deltaMonomial F.zero (F.suc F.zero) m
coproduct-monomial = RingMap.monomial-image coproduct Single.ξ
  (Two.deltaGenerator F.zero (F.suc F.zero)) coproduct-generator

module PureProjection {ℓ} (R : CommRing ℓ)
  (coefficients : CommRingHom BoolCR R) (S : Type₀) (X : S → R .fst) where
  open CommRingStr (R .snd)
  open Exponentiation R
  module T = Slots S
  module ET = Exponentiation (TensorRing S)
  module RT = CommRingStr (TensorRing S .snd)
  module M = MP.InRing R
  module E = SlotEvaluation R coefficients S
    (λ s → M.generatorProjection (X s)) (λ _ → refl)

  projection : CommRingHom (TensorRing S) R
  projection = E.hom

  ξ-image = E.ξ-image

  slot-monomial-image : (s : S) (m : MilnorMonomial)
    → projection .fst (T.slotMonomial s m) ≡ M.pureProjection (X s) m
  slot-monomial-image = E.slot-monomial-image

  tail-image : (l r : S) (n i : ℕ)
    → projection .fst (T.deltaTail l r n i) ≡ M.coproductTail (X l) (X r) n i
  tail-image l r zero i = IsCommRingHom.pres· (projection .snd)
    (T.ξ l zero ET.^ twoPower i) (T.ξ r i)
    ∙ cong₂ _·_
      (RingMap.power-image projection (T.ξ l zero) (twoPower i)
       ∙ cong (_^ twoPower i) (ξ-image l zero))
      (ξ-image r i)
  tail-image l r (suc n) i = IsCommRingHom.pres+ (projection .snd)
    ((T.ξ l (suc n) ET.^ twoPower i) RT.· T.ξ r i)
    (T.deltaTail l r n (suc i))
    ∙ cong₂ _+_
      (IsCommRingHom.pres· (projection .snd)
         (T.ξ l (suc n) ET.^ twoPower i) (T.ξ r i)
       ∙ cong₂ _·_
         (RingMap.power-image projection (T.ξ l (suc n)) (twoPower i)
          ∙ cong (_^ twoPower i) (ξ-image l (suc n)))
         (ξ-image r i))
      (tail-image l r n (suc i))

  delta-generator-image : (l r : S) (n : ℕ)
    → projection .fst (T.deltaGenerator l r n)
      ≡ M.projectedGeneratorCoproduct (X l) (X r) n
  delta-generator-image l r n = tail-image l r n zero

  delta-monomial-image : (l r : S) (m : MilnorMonomial)
    → projection .fst (T.deltaMonomial l r m) ≡ M.deltaProjection (X l) (X r) m
  delta-monomial-image l r = RingMap.monomial-image projection
    (T.deltaGenerator l r) (M.projectedGeneratorCoproduct (X l) (X r))
    (delta-generator-image l r)

-- This composite applies the actual full Milnor coproduct first and
-- only then projects away ξ₂, ξ₃,... in both tensor factors.
module ProjectedCoproduct {ℓ} (R : CommRing ℓ)
  (coefficients : CommRingHom BoolCR R) (X Y : R .fst) where
  module M = MP.InRing R
  values : F.Fin 2 → R .fst
  values F.zero = X
  values (F.suc F.zero) = Y
  module Q = PureProjection R coefficients (F.Fin 2) values

  coproduct-then-projection : (m : MilnorMonomial)
    → Q.projection .fst (coproduct .fst (Single.embedMonomial m))
      ≡ M.deltaProjection X Y m
  coproduct-then-projection m = cong (Q.projection .fst) (coproduct-monomial m)
    ∙ Q.delta-monomial-image F.zero (F.suc F.zero) m

module Three = Slots (F.Fin 3)
module Four = Slots (F.Fin 4)

data Split : Type₀ where split₁ split₂ split₃ : Split

-- Internal coproduct cofaces C³→C⁴.  The unaltered tensor factors stay
-- in their original order, and the selected factor receives the full
-- coproduct, including all higher Milnor generators and unit terms.
insertionValues : Split → F.Fin 3 → ℕ → C⁴ .fst
insertionValues split₁ F.zero = Four.deltaGenerator F.zero F.one
insertionValues split₁ F.one = Four.ξ F.two
insertionValues split₁ F.two = Four.ξ F.three
insertionValues split₂ F.zero = Four.ξ F.zero
insertionValues split₂ F.one = Four.deltaGenerator F.one F.two
insertionValues split₂ F.two = Four.ξ F.three
insertionValues split₃ F.zero = Four.ξ F.zero
insertionValues split₃ F.one = Four.ξ F.one
insertionValues split₃ F.two = Four.deltaGenerator F.two F.three

insertion-unit : (p : Split) (s : F.Fin 3)
  → insertionValues p s zero ≡ CommRingStr.1r (C⁴ .snd)
insertion-unit split₁ F.zero = Four.delta-zero F.zero F.one
insertion-unit split₁ F.one = refl
insertion-unit split₁ F.two = refl
insertion-unit split₂ F.zero = refl
insertion-unit split₂ F.one = Four.delta-zero F.one F.two
insertion-unit split₂ F.two = refl
insertion-unit split₃ F.zero = refl
insertion-unit split₃ F.one = refl
insertion-unit split₃ F.two = Four.delta-zero F.two F.three

module Insertion (p : Split) = SlotEvaluation C⁴
  (P.constPolynomial BoolCR (F.Fin 4 × ℕ)) (F.Fin 3)
  (insertionValues p) (insertion-unit p)

insert : Split → CommRingHom C³ C⁴
insert p = Insertion.hom p

tensor₃ : MilnorMonomial → MilnorMonomial → MilnorMonomial → C³ .fst
tensor₃ m n p = Three.M.triple (Three.slotMonomial F.zero m)
  (Three.slotMonomial F.one n) (Three.slotMonomial F.two p)

internalBoundary₃ : C³ .fst → C⁴ .fst
internalBoundary₃ p = (insert split₁ .fst p + insert split₂ .fst p)
  + insert split₃ .fst p
  where open CommRingStr (C⁴ .snd)

-- The two outer cofaces insert a unit tensor factor.  These are actual
-- polynomial substitutions as well, not deletion by a normalization
-- convention.  The degree-49 functional subsequently kills them.
renameSlots : {S T : Type₀} → (S → T)
  → CommRingHom (TensorRing S) (TensorRing T)
renameSlots ren = CP.substitution
  (λ { (s , n) → CP.Polynomial.var (ren s , n) })

outerLeft outerRight : CommRingHom C³ C⁴
outerLeft = renameSlots F.suc
outerRight = renameSlots F.weakenFin

boundary₃ : C³ .fst → C⁴ .fst
boundary₃ p = (outerLeft .fst p + internalBoundary₃ p) + outerRight .fst p
  where open CommRingStr (C⁴ .snd)

module ProjectedInsertions {ℓ} (R : CommRing ℓ)
  (coefficients : CommRingHom BoolCR R) (X₁ X₂ X₃ X₄ : R .fst) where
  open CommRingStr (R .snd)
  module M = MP.InRing R
  module R³ = CommRingStr (C³ .snd)
  module R⁴ = CommRingStr (C⁴ .snd)

  axes : F.Fin 4 → R .fst
  axes F.zero = X₁
  axes F.one = X₂
  axes F.two = X₃
  axes F.three = X₄

  module Q = PureProjection R coefficients (F.Fin 4) axes

  projectedValues : Split → F.Fin 3 → ℕ → R .fst
  projectedValues split₁ F.zero = M.projectedGeneratorCoproduct X₁ X₂
  projectedValues split₁ F.one = M.generatorProjection X₃
  projectedValues split₁ F.two = M.generatorProjection X₄
  projectedValues split₂ F.zero = M.generatorProjection X₁
  projectedValues split₂ F.one = M.projectedGeneratorCoproduct X₂ X₃
  projectedValues split₂ F.two = M.generatorProjection X₄
  projectedValues split₃ F.zero = M.generatorProjection X₁
  projectedValues split₃ F.one = M.generatorProjection X₂
  projectedValues split₃ F.two = M.projectedGeneratorCoproduct X₃ X₄

  values-image : (p : Split) (s : F.Fin 3) (n : ℕ)
    → Q.projection .fst (insertionValues p s n) ≡ projectedValues p s n
  values-image split₁ F.zero = Q.delta-generator-image F.zero F.one
  values-image split₁ F.one = Q.ξ-image F.two
  values-image split₁ F.two = Q.ξ-image F.three
  values-image split₂ F.zero = Q.ξ-image F.zero
  values-image split₂ F.one = Q.delta-generator-image F.one F.two
  values-image split₂ F.two = Q.ξ-image F.three
  values-image split₃ F.zero = Q.ξ-image F.zero
  values-image split₃ F.one = Q.ξ-image F.one
  values-image split₃ F.two = Q.delta-generator-image F.two F.three

  projectedInsertion : Split → CommRingHom C³ R
  projectedInsertion p = Q.projection ∘cr insert p

  insertion-generator-image : (p : Split) (s : F.Fin 3) (n : ℕ)
    → projectedInsertion p .fst (Three.ξ s n) ≡ projectedValues p s n
  insertion-generator-image p s n =
    cong (Q.projection .fst) (Insertion.ξ-image p s n) ∙ values-image p s n

  insertion-monomial-image : (p : Split) (s : F.Fin 3) (m : MilnorMonomial)
    → projectedInsertion p .fst (Three.slotMonomial s m)
      ≡ M.evaluateMonomial (projectedValues p s) m
  insertion-monomial-image p s = RingMap.monomial-image (projectedInsertion p)
    (Three.ξ s) (projectedValues p s) (insertion-generator-image p s)

  insertion-tensor-image : (p : Split) (m n k : MilnorMonomial)
    → projectedInsertion p .fst (tensor₃ m n k)
      ≡ M.triple (M.evaluateMonomial (projectedValues p F.zero) m)
          (M.evaluateMonomial (projectedValues p F.one) n)
          (M.evaluateMonomial (projectedValues p F.two) k)
  insertion-tensor-image p m n k = h.pres·
    ((Three.slotMonomial F.zero m) R³.· (Three.slotMonomial F.one n))
    (Three.slotMonomial F.two k)
    ∙ cong₂ _·_
      (h.pres· (Three.slotMonomial F.zero m) (Three.slotMonomial F.one n)
       ∙ cong₂ _·_ (insertion-monomial-image p F.zero m)
           (insertion-monomial-image p F.one n))
      (insertion-monomial-image p F.two k)
    where module h = IsCommRingHom (projectedInsertion p .snd)

  internal-boundary-image : (m n p : MilnorMonomial)
    → Q.projection .fst (internalBoundary₃ (tensor₃ m n p))
      ≡ M.columnProjection X₁ X₂ X₃ X₄ m n p
  internal-boundary-image m n p = q.pres+
    ((insert split₁ .fst t) R⁴.+ (insert split₂ .fst t)) (insert split₃ .fst t)
    ∙ cong₂ _+_
      (q.pres+ (insert split₁ .fst t) (insert split₂ .fst t)
       ∙ cong₂ _+_ (insertion-tensor-image split₁ m n p)
           (insertion-tensor-image split₂ m n p))
      (insertion-tensor-image split₃ m n p)
    where
    t = tensor₃ m n p
    module q = IsCommRingHom (Q.projection .snd)

  renaming-generator-image : (ren : F.Fin 3 → F.Fin 4)
    (s : F.Fin 3) (n : ℕ)
    → (Q.projection ∘cr renameSlots ren) .fst (Three.ξ s n)
      ≡ M.generatorProjection (axes (ren s)) n
  renaming-generator-image ren s zero =
    IsCommRingHom.pres1 ((Q.projection ∘cr renameSlots ren) .snd)
  renaming-generator-image ren s (suc n) = Q.ξ-image (ren s) (suc n)

  renaming-monomial-image : (ren : F.Fin 3 → F.Fin 4)
    (s : F.Fin 3) (m : MilnorMonomial)
    → (Q.projection ∘cr renameSlots ren) .fst (Three.slotMonomial s m)
      ≡ M.pureProjection (axes (ren s)) m
  renaming-monomial-image ren s = RingMap.monomial-image
    (Q.projection ∘cr renameSlots ren) (Three.ξ s)
    (M.generatorProjection (axes (ren s))) (renaming-generator-image ren s)

  renaming-tensor-image : (ren : F.Fin 3 → F.Fin 4) (m n p : MilnorMonomial)
    → (Q.projection ∘cr renameSlots ren) .fst (tensor₃ m n p)
      ≡ M.triple (M.pureProjection (axes (ren F.zero)) m)
          (M.pureProjection (axes (ren F.one)) n)
          (M.pureProjection (axes (ren F.two)) p)
  renaming-tensor-image ren m n p = h.pres·
    ((Three.slotMonomial F.zero m) R³.· (Three.slotMonomial F.one n))
    (Three.slotMonomial F.two p)
    ∙ cong₂ _·_
      (h.pres· (Three.slotMonomial F.zero m) (Three.slotMonomial F.one n)
       ∙ cong₂ _·_ (renaming-monomial-image ren F.zero m)
           (renaming-monomial-image ren F.one n))
      (renaming-monomial-image ren F.two p)
    where module h = IsCommRingHom ((Q.projection ∘cr renameSlots ren) .snd)

  outerLeftFormula outerRightFormula : MilnorMonomial → MilnorMonomial
    → MilnorMonomial → R .fst
  outerLeftFormula m n p = M.triple (M.pureProjection X₂ m)
    (M.pureProjection X₃ n) (M.pureProjection X₄ p)
  outerRightFormula m n p = M.triple (M.pureProjection X₁ m)
    (M.pureProjection X₂ n) (M.pureProjection X₃ p)

  outer-left-image : (m n p : MilnorMonomial)
    → Q.projection .fst (outerLeft .fst (tensor₃ m n p)) ≡ outerLeftFormula m n p
  outer-left-image = renaming-tensor-image F.suc

  outer-right-image : (m n p : MilnorMonomial)
    → Q.projection .fst (outerRight .fst (tensor₃ m n p)) ≡ outerRightFormula m n p
  outer-right-image = renaming-tensor-image F.weakenFin

  full-boundary-image : (m n p : MilnorMonomial)
    → Q.projection .fst (boundary₃ (tensor₃ m n p))
      ≡ (outerLeftFormula m n p + M.columnProjection X₁ X₂ X₃ X₄ m n p)
          + outerRightFormula m n p
  full-boundary-image m n p = q.pres+
    ((outerLeft .fst t) R⁴.+ internalBoundary₃ t) (outerRight .fst t)
    ∙ cong₂ _+_
      (q.pres+ (outerLeft .fst t) (internalBoundary₃ t)
       ∙ cong₂ _+_ (outer-left-image m n p) (internal-boundary-image m n p))
      (outer-right-image m n p)
    where
    t = tensor₃ m n p
    module q = IsCommRingHom (Q.projection .snd)
