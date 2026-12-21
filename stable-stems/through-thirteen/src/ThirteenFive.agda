{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenFive where

-- The two James boundaries allow descent all the way to S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import ThirteenJames using (Stable)
open import ThirteenAlphaBeta using (αβ)
open import AlphaBetaRise using (first)
open import AlphaBetaFive using (on-first)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₄; E₅)
import FifthOnto
import SixthReflection as Six
import ThirteenSeven as Seven
open import SuspensionComposition using (iterate)

A = π'Gr 17 (S₊∙ 5)
above : GroupHom Six.A Stable
above = compGroupHom Six.E₆ Seven.stabilize
stabilize : GroupHom A Stable
stabilize = compGroupHom E₅ above

abstract
  surjective : isSurjective stabilize
  surjective y = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (u , s) →
    T.map (λ { (w , p) → w , cong (fst above) p ∙ cong (fst Seven.stabilize) s ∙ t })
      (FifthOnto.onto u) }) (Six.onto v) }) (Seven.surjective y)

  kernel : (x : fst Six.A) → isInKer above x → Period 4 Six.A x
  kernel x p = multiply Six.A x 2 2 ∙ Six.kernel _
    (homPresℤ· Six.E₆ x (pos 2) ∙ Seven.two _ p)

  criterion : isInKer E₄ first ≡ (αβ ≡ 1π' 28)
  criterion = cong (_≡ 1π' 18) on-first ∙ Six.criterion
