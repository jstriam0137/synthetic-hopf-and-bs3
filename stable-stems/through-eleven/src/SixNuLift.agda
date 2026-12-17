{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixNuLift where

-- Precomposing a lift of ησ by ν₁₄ lifts [ι₉,ι₉]ν₁₇ back to S⁶.
-- Its double is [ι₆,ι₆]ν₁₁², which is nonzero by SixthNonzero.
open import Cubical.Foundations.Prelude
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspensionComposition using (iterate)
open import PrimaryStable using (up)
open import EleventhDescent using (B; E₆)
open import SixHopfNu using (right)
open import SixDescent using (A₆)
open import ElevenHighKernel using (A₉)
open import SixthCriterion using (wν²; kernel)
open import MarkedProducts using (ση; ση-nonzero)
open import NineNu using (wν; order; forward)
open import ThreeByThree using (Period)
import ElevenSevenKernel as K
import SixthNonzero
import SixthSquare
import Epsilon
import SevenDescent as D
import NineWhitehead as H
import EtaSigmaLift as Lift

rise = iterate 16 5 3

Choice = Σ[ b ∈ fst B ] (fst rise b ≡ wν) × (pos 2 ℤ[ B ]· b ≡ wν²)

module Along (v : fst A₆) (p : fst D.lower v ≡ H.ησ) where
  b = fst right v

  private
    stable : fst up v ≡ ση
    stable = cong (fst H.W.E) p ∙ H.agree ∙ H.L.E-ση
    module L = SixthSquare.Direction v
      (λ h → ση-nonzero (sym stable ∙ h))
      (λ h → Epsilon.distinct (sym h ∙ stable))

    abstract
      nonzero : ¬ Period 2 B b
      nonzero q = SixthNonzero.nonzero (L.detects q)

  abstract
    image : fst rise b ≡ wν
    image = forward v p

    double : pos 2 ℤ[ B ]· b ≡ wν²
    double = T.rec (S.squash₂ _ _) (Sum.rec (λ q → Empty.rec (nonzero q)) (λ q → q))
      (transport (kernel _) (K.injective (fst E₆ (pos 2 ℤ[ B ]· b))
        (homPresℤ· rise b (pos 2) ∙ cong (pos 2 ℤ[ A₉ ]·_) image ∙ order)))

abstract
  exists : T.∥ Choice ∥₁
  exists = T.map (λ { (v , p) → Along.b v p , Along.image v p , Along.double v p }) Lift.lift
