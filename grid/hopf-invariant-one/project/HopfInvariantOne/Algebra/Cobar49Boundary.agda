{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Boundary where

-- The degree-49 functional on the FULL countable Milnor polynomial
-- algebra. Its input differential is the actual sum of coproduct and
-- outer coface homomorphisms; no projected differential is substituted
-- for that input. Universal polynomial spanning and the off-degree
-- support argument cover every source polynomial, in every degree.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (false≢true; isSetBool)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.FinData as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.Cobar49Support
open import HopfInvariantOne.Algebra.Cobar49Polynomial hiding (target-nonzero)
open import HopfInvariantOne.Algebra.Cobar49PolynomialBasis
open import HopfInvariantOne.Algebra.Cobar49PolynomialSplits
  using (degree49-projection-annihilated)
open import HopfInvariantOne.Algebra.Cobar49Coverage using (Degree49Column)
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorCocycle as MC
import HopfInvariantOne.Algebra.MilnorSpanning as Spanning
open import HopfInvariantOne.Algebra.Cobar49AllDegrees using (all-monomial-projections-annihilated)
import Cubical.HITs.PropositionalTruncation as PT

open P
open Exponentiation PolynomialRing
module M = MP.InRing PolynomialRing
module Projection = Milnor.ProjectedInsertions
  PolynomialRing coefficientHom X₁ X₂ X₃ X₄
module R³ = CommRingStr (Milnor.C³ .snd)
module R⁴ = CommRingStr (Milnor.C⁴ .snd)
module Q = IsCommRingHom (Projection.Q.projection .snd)

fullFunctional : Milnor.C⁴ .fst → Bool
fullFunctional p = evaluate (Projection.Q.projection .fst p)

fullFunctional-zero : fullFunctional R⁴.0r ≡ false
fullFunctional-zero = cong evaluate Q.pres0

fullFunctional-add : (x y : Milnor.C⁴ .fst)
  → fullFunctional (x R⁴.+ y) ≡ fullFunctional x ⊕ fullFunctional y
fullFunctional-add x y = cong evaluate (Q.pres+ x y)

module PureTriple {ℓ : Level} (R : CommRing ℓ)
  (ev : R .fst → Bool) (ev0 : ev (CommRingStr.0r (R .snd)) ≡ false) where
  module Gstr = CommRingStr (R .snd)
  module Gexp = Exponentiation R
  module G = MP.InRing R

  pure-cases : (X : R .fst) (m : MP.MilnorMonomial)
    → (G.pureProjection X m ≡ Gstr.0r)
      ⊎ (Σ[ a ∈ ℕ ] (G.pureProjection X m ≡ X Gexp.^ a))
  pure-cases X (MP.monomial a 0 []) = inr (a , G.pureProjection-pure X a)
  pure-cases X (MP.monomial a (ℕ.suc b) []) =
    inl (G.pureProjection-mixed-zero X (MP.contains-y a b []))
  pure-cases X (MP.monomial a b (h ∷ hs)) =
    inl (G.pureProjection-mixed-zero X (MP.contains-higher a b h hs))

  triple-annihilation : (X Y Z : R .fst)
    → ((a b c : ℕ) → ev (((X Gexp.^ a) Gstr.· (Y Gexp.^ b)) Gstr.· (Z Gexp.^ c)) ≡ false)
    → (m n p : MP.MilnorMonomial)
    → ev (G.triple (G.pureProjection X m)
         (G.pureProjection Y n) (G.pureProjection Z p)) ≡ false
  triple-annihilation X Y Z powers m n p
    with pure-cases X m | pure-cases Y n | pure-cases Z p
  ... | inl z | _ | _ = cong ev (G.triple-zero₁
    (G.pureProjection X m) (G.pureProjection Y n) (G.pureProjection Z p) z) ∙ ev0
  ... | inr _ | inl z | _ = cong ev (G.triple-zero₂
    (G.pureProjection X m) (G.pureProjection Y n) (G.pureProjection Z p) z) ∙ ev0
  ... | inr _ | inr _ | inl z = cong ev (G.triple-zero₃
    (G.pureProjection X m) (G.pureProjection Y n) (G.pureProjection Z p) z) ∙ ev0
  ... | inr (a , pa) | inr (b , pb) | inr (c , pc) =
    cong ev (λ i → (pa i Gstr.· pb i) Gstr.· pc i) ∙ powers a b c

outer-left-annihilated : (m n p : MP.MilnorMonomial)
  → evaluate (Projection.outerLeftFormula m n p) ≡ false
outer-left-annihilated = PureTriple.triple-annihilation PolynomialRing evaluate refl X₂ X₃ X₄
  (λ a b c →
    cong evaluate (sym (cong (λ z → (z · (X₃ ^ b)) · (X₄ ^ c)) (·IdL (X₂ ^ a))))
    ∙ evaluate-four-powers 0 a b c ∙ support-zero₁ a b c)

outer-right-annihilated : (m n p : MP.MilnorMonomial)
  → evaluate (Projection.outerRightFormula m n p) ≡ false
outer-right-annihilated = PureTriple.triple-annihilation PolynomialRing evaluate refl X₁ X₂ X₃
  (λ a b c → cong evaluate (sym (·IdR (((X₁ ^ a) · (X₂ ^ b)) · (X₃ ^ c))))
    ∙ evaluate-four-powers a b c 0 ∙ support-zero₄ a b c)

columnInput : Degree49Column → Milnor.C³ .fst
columnInput c = Milnor.tensor₃ firstMonomial secondMonomial thirdMonomial
  where open Degree49Column c

-- This is the actual five-coface degree-three differential, including
-- the two unit endpoints. Their vanishing is proved above, not assumed.
full-boundary-annihilated : (c : Degree49Column)
  → fullFunctional (Milnor.boundary₃ (columnInput c)) ≡ false
full-boundary-annihilated c =
  cong evaluate (Projection.full-boundary-image firstMonomial secondMonomial thirdMonomial)
  ∙ cong₂ _⊕_
      (cong₂ _⊕_ (outer-left-annihilated firstMonomial secondMonomial thirdMonomial)
        (degree49-projection-annihilated firstMonomial secondMonomial thirdMonomial
          first-positive second-positive third-positive total-degree))
      (outer-right-annihilated firstMonomial secondMonomial thirdMonomial)
  where open Degree49Column c

private
  A³ = CommRing→AbGroup Milnor.C³
  A⁴ = CommRing→AbGroup Milnor.C⁴
  sumHom = addGroupHom A³ A⁴

boundaryHom : AbGroupHom A³ A⁴
boundaryHom = sumHom
  (sumHom (CP.additiveHom Milnor.outerLeft)
    (sumHom (sumHom (CP.additiveHom (Milnor.insert Milnor.split₁))
                    (CP.additiveHom (Milnor.insert Milnor.split₂)))
             (CP.additiveHom (Milnor.insert Milnor.split₃))))
  (CP.additiveHom Milnor.outerRight)

boundaryHom-agrees : boundaryHom .fst ≡ Milnor.boundary₃
boundaryHom-agrees = refl

chainInput : List Degree49Column → Milnor.C³ .fst
chainInput [] = R³.0r
chainInput (c ∷ cs) = columnInput c R³.+ chainInput cs

all-boundaries-annihilated : (cs : List Degree49Column)
  → fullFunctional (Milnor.boundary₃ (chainInput cs)) ≡ false
all-boundaries-annihilated [] =
  cong fullFunctional (IsGroupHom.pres1 (boundaryHom .snd)) ∙ fullFunctional-zero
all-boundaries-annihilated (c ∷ cs) =
  cong fullFunctional (IsGroupHom.pres· (boundaryHom .snd) (columnInput c) (chainInput cs))
  ∙ fullFunctional-add (Milnor.boundary₃ (columnInput c)) (Milnor.boundary₃ (chainInput cs))
  ∙ cong₂ _⊕_ (full-boundary-annihilated c) (all-boundaries-annihilated cs)

-- The detected word is the same actual polynomial whose cocycle proof
-- lives in MilnorCocycle; there is no duplicate target definition.
target : Milnor.C⁴ .fst
target = MC.target

module TargetImage = MC.TargetProjection PolynomialRing coefficientHom X₁ X₂ X₃ X₄

full-target-detected : fullFunctional target ≡ true
full-target-detected = cong evaluate TargetImage.target-image
  ∙ evaluate-four-powers 1 16 16 16 ∙ target-value

target-is-cocycle : MC.boundary₄ target ≡ CommRingStr.0r (MC.C⁵ .snd)
target-is-cocycle = MC.target-is-cocycle

target-not-a-boundary : (cs : List Degree49Column)
  → Milnor.boundary₃ (chainInput cs) ≡ target → ⊥
target-not-a-boundary cs equation = false≢true
  (sym (all-boundaries-annihilated cs) ∙ cong fullFunctional equation ∙ full-target-detected)

target-nonzero : target ≡ R⁴.0r → ⊥
target-nonzero equation = false≢true
  (sym fullFunctional-zero ∙ sym (cong fullFunctional equation) ∙ full-target-detected)

-- No positivity, degree, boundedness, or finite-enumeration membership
-- assumptions occur in this monomial theorem.
every-tensor-boundary-annihilated : (m n p : MP.MilnorMonomial)
  → fullFunctional (Milnor.boundary₃ (Milnor.tensor₃ m n p)) ≡ false
every-tensor-boundary-annihilated m n p =
  cong evaluate (Projection.full-boundary-image m n p)
  ∙ cong₂ _⊕_
      (cong₂ _⊕_ (outer-left-annihilated m n p)
        (all-monomial-projections-annihilated m n p))
      (outer-right-annihilated m n p)

every-sum-boundary-annihilated : (ts : List Spanning.TripleMonomial)
  → fullFunctional (Milnor.boundary₃ (Spanning.sumTensors ts)) ≡ false
every-sum-boundary-annihilated [] =
  cong fullFunctional (IsGroupHom.pres1 (boundaryHom .snd)) ∙ fullFunctional-zero
every-sum-boundary-annihilated (t ∷ ts) =
  cong fullFunctional (IsGroupHom.pres· (boundaryHom .snd)
    (Spanning.interpret t) (Spanning.sumTensors ts))
  ∙ fullFunctional-add (Milnor.boundary₃ (Spanning.interpret t))
      (Milnor.boundary₃ (Spanning.sumTensors ts))
  ∙ cong₂ _⊕_
      (every-tensor-boundary-annihilated (Spanning.first t) (Spanning.second t) (Spanning.third t))
      (every-sum-boundary-annihilated ts)

-- The input is an arbitrary element of the actual polynomial HIT.
-- Propositional truncation is eliminated only into a proposition (a
-- Boolean equality); no choice of a normal form is assumed.
every-boundary-annihilated : (p : Milnor.C³ .fst)
  → fullFunctional (Milnor.boundary₃ p) ≡ false
every-boundary-annihilated p = PT.rec
  (isSetBool (fullFunctional (Milnor.boundary₃ p)) false)
  (λ { (ts , equation) →
    cong (λ z → fullFunctional (Milnor.boundary₃ z)) equation
    ∙ every-sum-boundary-annihilated ts }) (Spanning.span p)

target-not-any-boundary : (p : Milnor.C³ .fst)
  → Milnor.boundary₃ p ≡ target → ⊥
target-not-any-boundary p equation = false≢true
  (sym (every-boundary-annihilated p) ∙ cong fullFunctional equation ∙ full-target-detected)
