{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenFiltrationLine where

-- The final line of the binary tower picks out a single sphere
-- class. Connectedness of the space of towers removes the choice
-- of realization.
open import Cubical.Foundations.Prelude
import ConnectedChoice
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StableTower
open import KappaNuSphere using (Y)
open import SeventeenTailWitness using (module Over)
open import SeventeenUpper using (separated)
import SeventeenTailInjection
import StableDivision
import StableTimeline
import StableTowerUniqueness
import BinaryImageUniqueness
import TowerPrimary
open IsGroupHom

private
  module Choice = ConnectedChoice.Family {I = T₁₂} {X = fst Y}
    exists₁₂ StableTowerUniqueness.step₁₂ S.squash₂ Over.Ninth (λ _ _ → T.squash₁)
    using (Holds; on; select; unique)

Late : fst Y → Type
Late = Choice.Holds

private
  module At (t : T₁₂) where
    open StableTimeline.Over t using (X₉)
    open SeventeenTailInjection.Over t using (f₉)
    open Over t using (Ninth; second; live)

    abstract
      bound : ImageBound 2 (fst f₉)
      bound = TowerPrimary.count-at (StableTimeline.Suffix.tower₉ t) 60 (StableDivision.positive t 16 (3 , refl)) f₉
        (λ j → separated (compGroupHom j f₉))

      unique : (x y : fst Y) → Ninth x → Ninth y → x ≡ y
      unique x y p q = T.rec2 (S.squash₂ _ _) (λ { (v , _ , e) (w , _ , d) →
        sym e ∙ BinaryImageUniqueness.unique S.squash₂ (fst f₉) bound (1π' 63 {A = X₉}) v w
          (λ z → live x p (sym e ∙ z ∙ pres1 (snd f₉)))
          (λ z → live y q (sym d ∙ z ∙ pres1 (snd f₉))) ∙ d }) p q

      exists : T.∥ Σ[ x ∈ fst Y ] Late x ∥₁
      exists = T.map (λ { (v , h) → v , T.∣ t , h ∣₁ }) second

abstract
  on : (t : T₁₂) (x : fst Y) → Late x → Over.Ninth t x
  on = Choice.on

  unique : (x y : fst Y) → Late x → Late y → x ≡ y
  unique = Choice.unique At.unique

  singleton : isContr (Σ[ x ∈ fst Y ] Late x)
  singleton = Choice.select At.unique (T.rec T.squash₁ At.exists exists₁₂)

generator : fst Y
generator = fst (fst singleton)

late : Late generator
late = snd (fst singleton)

abstract
  nonzero : ¬ (generator ≡ 1π' 63)
  nonzero z = T.rec Empty.isProp⊥ (λ { (t , h) → Over.live t generator h z }) late
