{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaSigmaBracket where

-- A first unconditional example. The null-Hopf relation σν = 0
-- lets us fill ⟨σ,ν,η,2⟩. Postcompose by η to obtain compatible
-- defining systems for ⟨ησ,ν,η,2⟩, in exactly the dimensions of
-- the ε bracket. Neither assertion concerns nonvanishing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import LowProducts using (η; ν)
open import SuspensionComposition using (raise; iterate; module Post)
open import TwelfthStable using (stable)
import EnhancedDegrees
import MarkedNullHopf
import FourfoldPost

σ₁₉ = raise 18 11 7 (σ 3)
ν₂₆ = raise 21 18 7 (ν 14)
module Action = FourfoldPost.For (η 15) σ₁₉ ν₂₆ (η 26) (degree 29 2)
module Lower = Action.Source
module Upper = Action.Target

abstract
  product : ∣ σ₁₉ ∘∙ ν₂₆ ∣₂ ≡ 1π' 29
  product = sym (Post.natural 21 18 11 (σ 3) 7 ∣ ν 14 ∣₂)
    ∙ cong (fst (iterate 21 11 7)) MarkedNullHopf.full
    ∙ IsGroupHom.pres1 (snd (iterate 21 11 7))

  lower-system : T.∥ Lower.System ∥₁
  lower-system = Lower.compatible product (isContr→isProp (fourth-stem 20) _ _)
    (source-degree 29 2 (η 26) ∙ EnhancedDegrees.first 26 ∣ η 26 ∣₂)
    (λ c → isContr→isProp (stable 5) _ _)
    (λ c → isContr→isProp (fifth-stem 19) _ _)

  upper-system : T.∥ Upper.System ∥₁
  upper-system = T.map Action.system lower-system

  defined : T.∥ Upper.Candidate ∥₁
  defined = Action.defined lower-system
