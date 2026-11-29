{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.CoordinatedAntipode where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
open import SyntheticGeometry.BS3.Cellular.EquivalenceMonodromy
module Family (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (sides : PT.∥ Side ≃ Bool ∥₁) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Reflection = Anti.Signed A L signs
  module Flip = Two.Swap Side sides
  TwoPoints : Type₁
  TwoPoints = Σ[ B ∈ Type ] PT.∥ B ≃ Bool ∥₁
  Parameters : Type₁
  Parameters = Σ[ T ∈ TwoPoints ] Σ[ M ∈ (A → Type) ] ((j : A) → M j ≃ fst T)
  origin-parameters : Parameters
  origin-parameters = (Side , sides) , L , k

  pole-loop : Path TwoPoints (Side , sides) (Side , sides)
  pole-loop = ΣPathP (ua Flip.equivalence , isProp→PathP (λ _ → PT.squash₁) sides sides)

  coordinates-path : PathP (λ i → (j : A) → Reflection.reversal i j ≃ ua Flip.equivalence i) k k
  coordinates-path i j = equivalence-path (Two.Swap.equivalence (L j) (signs j)) Flip.equivalence
    (k j) (λ x → sym (Two.flip-natural (signs j) sides (k j) x)) i

  signed-loop : origin-parameters ≡ origin-parameters
  signed-loop i = pole-loop i , Reflection.reversal i , coordinates-path i

  sphere : Parameters → Type
  sphere p = F.Signed.ConeRealization A (fst (snd p))
  pole : Parameters → Type
  pole p = fst (fst p)

  abstract
    signed-loop-twice : signed-loop ∙ signed-loop ≡ refl
    signed-loop-twice = sym (retEq projection (signed-loop ∙ signed-loop))
      ∙ cong (invEq projection)
        (congFunct pole signed-loop signed-loop
          ∙ sym (uaCompEquiv Flip.equivalence Flip.equivalence)
          ∙ cong ua Flip.square ∙ uaIdEquiv)
      ∙ retEq projection refl
      where
      projection : (origin-parameters ≡ origin-parameters) ≃ (Side ≡ Side)
      projection = compEquiv
        (cong fst , isEmbeddingFstΣProp (λ T → isContr→isProp (labelled-family-contractible A (fst T))))
        (cong fst , isEmbeddingFstΣProp (λ _ → PT.squash₁))
