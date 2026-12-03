{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BilinearHomology where

-- Bilinear cycle pairings with actual boundary witnesses descend to
-- the image-quotient cohomology. The Milnor instance supplies every
-- field of this interface from its concrete concatenation and Leibniz.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as HC

record Pairing {ℓ} (a b t : HC.ShortComplex ℓ) : Type ℓ where
  private
    module A = HC.Construction a
    module B = HC.Construction b
    module T = HC.Construction t
  field
    pair : A.Cycles .fst → B.Cycles .fst → T.Cycles .fst
    left-additive : (x x' : A.Cycles .fst) (y : B.Cycles .fst)
      → pair (x A.Zg.+ x') y ≡ pair x y T.Zg.+ pair x' y
    right-additive : (x : A.Cycles .fst) (y y' : B.Cycles .fst)
      → pair x (y B.Zg.+ y') ≡ pair x y T.Zg.+ pair x y'
    leftSource : HC.ShortComplex.Incoming a .fst → B.Cycles .fst → HC.ShortComplex.Incoming t .fst
    rightSource : A.Cycles .fst → HC.ShortComplex.Incoming b .fst → HC.ShortComplex.Incoming t .fst
    left-boundary : (x : HC.ShortComplex.Incoming a .fst) (y : B.Cycles .fst)
      → T.boundaryHom .fst (leftSource x y) ≡ pair (A.boundaryHom .fst x) y
    right-boundary : (x : A.Cycles .fst) (y : HC.ShortComplex.Incoming b .fst)
      → T.boundaryHom .fst (rightSource x y) ≡ pair x (B.boundaryHom .fst y)

module Construction {ℓ} {a b t : HC.ShortComplex ℓ} (pairing : Pairing a b t) where
  module A = HC.Construction a
  module B = HC.Construction b
  module T = HC.Construction t
  open Pairing pairing

  leftCycleLinear : (y : B.Cycles .fst) → AbGroupHom A.Cycles T.Cycles
  leftCycleLinear y = (λ x → pair x y) , makeIsGroupHom (λ x x' → left-additive x x' y)

  rightCycleLinear : (x : A.Cycles .fst) → AbGroupHom B.Cycles T.Cycles
  rightCycleLinear x = pair x , makeIsGroupHom (right-additive x)

  left-minus : (x x' : A.Cycles .fst) (y : B.Cycles .fst)
    → pair (x A.Zg.- x') y ≡ pair x y T.Zg.- pair x' y
  left-minus x x' y = left-additive x (A.Zg.- x') y
    ∙ cong (T.Zg._+_ (pair x y)) (IsGroupHom.presinv (leftCycleLinear y .snd) x')

  right-minus : (x : A.Cycles .fst) (y y' : B.Cycles .fst)
    → pair x (y B.Zg.- y') ≡ pair x y T.Zg.- pair x y'
  right-minus x y y' = right-additive x y (B.Zg.- y')
    ∙ cong (T.Zg._+_ (pair x y)) (IsGroupHom.presinv (rightCycleLinear x .snd) y')

  left-relation : (x x' : A.Cycles .fst) (y : B.Cycles .fst)
    → A.Relation x x' → T.Relation (pair x y) (pair x' y)
  left-relation x x' y = PT.map λ { (z , boundary) → leftSource z y ,
    left-boundary z y ∙ cong (λ u → pair u y) boundary ∙ left-minus x x' y }

  right-relation : (x : A.Cycles .fst) (y y' : B.Cycles .fst)
    → B.Relation y y' → T.Relation (pair x y) (pair x y')
  right-relation x y y' = PT.map λ { (z , boundary) → rightSource x z ,
    right-boundary x z ∙ cong (pair x) boundary ∙ right-minus x y y' }

  product : A.Homology .fst → B.Homology .fst → T.Homology .fst
  product = SQ.rec2 T.Hg.is-set (λ x y → T.class (pair x y))
    (λ x x' y rel → SQ.eq/ (pair x y) (pair x' y) (left-relation x x' y rel))
    (λ x y y' rel → SQ.eq/ (pair x y) (pair x y') (right-relation x y y' rel))

  class-product : (x : A.Cycles .fst) (y : B.Cycles .fst)
    → product (A.class x) (B.class y) ≡ T.class (pair x y)
  class-product x y = refl

  additive-left : (x x' : A.Homology .fst) (y : B.Homology .fst)
    → product (x A.Hg.+ x') y ≡ product x y T.Hg.+ product x' y
  additive-left = SQ.elimProp3 (λ _ _ _ → T.Hg.is-set _ _)
    (λ x x' y → cong T.class (left-additive x x' y))

  additive-right : (x : A.Homology .fst) (y y' : B.Homology .fst)
    → product x (y B.Hg.+ y') ≡ product x y T.Hg.+ product x y'
  additive-right = SQ.elimProp3 (λ _ _ _ → T.Hg.is-set _ _)
    (λ x y y' → cong T.class (right-additive x y y'))

  leftLinear : (y : B.Homology .fst) → AbGroupHom A.Homology T.Homology
  leftLinear y = (λ x → product x y) , makeIsGroupHom (λ x x' → additive-left x x' y)

  rightLinear : (x : A.Homology .fst) → AbGroupHom B.Homology T.Homology
  rightLinear x = product x , makeIsGroupHom (additive-right x)
