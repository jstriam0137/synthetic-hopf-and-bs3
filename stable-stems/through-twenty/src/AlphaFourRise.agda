{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module AlphaFourRise where

-- Propagate the bracket on S³. Keeping the last suspension explicit
-- makes its sign visible in the shuffle with α₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspendedClasses using (normalize)
open import SuspensionComposition using (raise; iterate)
open import ThirdSquare using (Good)
open import ThirdProjectedBracket using (Last)
open import AlphaFourBracket using (G; module Output)
open import BetaOne as B using (α₁)
import HigherStems.Toda as Toda
import TodaPairRaise
import TodaSuspension

G₈ = π'Gr 22 (S₊∙ 8)
E² = iterate 17 2 2
E⁵ = iterate 17 2 5
module At (w : Last) where
  l = raise 15 4 3 w
  k = raise 15 4 6 w
  module Five = Toda.Bracket (α₁ 0) (degree 7 3) l
  module Eight = Toda.Bracket (α₁ 3) (degree 10 3) k

  private
    module A (a : S₊∙ 6 →∙ S₊∙ 3) = TodaPairRaise.Twice a (degree 5 3) (suspMap 15 w)
      (suspMap 5 a) (degree 6 3) (raise 15 4 2 w) (α₁ 0) (degree 7 3) l
    module H = TodaPairRaise.Twice (α₁ 0) (degree 7 3) l
      (α₁ 1) (degree 8 3) (raise 15 4 4 w) (α₁ 2) (degree 9 3) (raise 15 4 5 w) using (send)
    module V = TodaSuspension.Between (α₁ 2) (degree 9 3) (raise 15 4 5 w) using (member-at)

  module From (c : Good) where
    open Good c
    abstract
      five : (x : fst G) → Output.Member a w x → Five.Member (fst E² x)
      five x m = A.send a (cong ∣_∣₂ (normalize 5 a)) (ordinary-degree-class 5 3)
        (cong ∣_∣₂ (normalize 16 (suspMap 15 w))) (cong ∣_∣₂ (normalize 6 (suspMap 5 a)) ∙ raised)
        (ordinary-degree-class 6 3) (cong ∣_∣₂ (normalize 17 (raise 15 4 2 w))) x m

      eight : (x : fst G) → Output.Member a w x → Eight.Member (GroupStr.inv (snd G₈) (fst E⁵ x))
      eight x m = V.member-at (α₁ 3) (degree 10 3) k
        (cong ∣_∣₂ (normalize 9 (α₁ 2)) ∙ B.step 2)
        (ordinary-degree-class 9 3) (cong ∣_∣₂ (normalize 20 (raise 15 4 5 w))) _
        (H.send (cong ∣_∣₂ (normalize 7 (α₁ 0)) ∙ B.step 0)
          (ordinary-degree-class 7 3) (cong ∣_∣₂ (normalize 18 l))
          (cong ∣_∣₂ (normalize 8 (α₁ 1)) ∙ B.step 1) (ordinary-degree-class 8 3)
          (cong ∣_∣₂ (normalize 19 (raise 15 4 4 w))) _ (five x m))
