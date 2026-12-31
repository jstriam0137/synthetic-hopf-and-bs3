{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenFiltrationLine where

-- The filtration-seven class does not depend on the Adams realization.
open import Cubical.Foundations.Prelude
import ConnectedChoice
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StableTower
open import EtaStarStable using (X)
open import SixteenBinary using (Late; module Over)
open import SixteenIntegral using (separated)
import SixteenEstimate
import SixteenSurvival
import StableTimeline
import StableTowerUniqueness
import BinaryImageUniqueness
open IsGroupHom

private
  module At (t : T₁₂) where
    open StableTimeline.Over t using (X₇)
    open SixteenEstimate.Over t using (f₇; seventh-bound)
    open SixteenSurvival.Over t using (module L)
    open Over t using (High; high)

    abstract
      bound : ImageBound 2 (fst f₇)
      bound = seventh-bound separated

      unique : (x y : fst X) → High x → High y → x ≡ y
      unique x y = T.rec2 (S.squash₂ _ _) λ { (v , p , e) (w , q , d) →
        sym e ∙ BinaryImageUniqueness.unique S.squash₂ (fst f₇) bound (1π' 62 {A = X₇}) v w
          (λ z → high v p (z ∙ pres1 (snd f₇)))
          (λ z → high w q (z ∙ pres1 (snd f₇))) ∙ d }

      exists : T.∥ Σ[ x ∈ fst X ] Late x ∥₁
      exists = T.map (λ { (v , p) → fst f₇ S.∣ v ∣₂ , T.∣ t , T.∣ S.∣ v ∣₂ , p , refl ∣₁ ∣₁ }) L.hit

  module Choice = ConnectedChoice.Family {I = T₁₂} {X = fst X}
    exists₁₂ StableTowerUniqueness.step₁₂ S.squash₂ Over.High (λ _ _ → T.squash₁)
    using (on; select; unique)

abstract
  on : (t : T₁₂) (x : fst X) → Late x → Over.High t x
  on = Choice.on

  unique : (x y : fst X) → Late x → Late y → x ≡ y
  unique = Choice.unique At.unique

  singleton : isContr (Σ[ x ∈ fst X ] Late x)
  singleton = Choice.select At.unique (T.rec T.squash₁ At.exists exists₁₂)

generator : fst X
generator = fst (fst singleton)

late : Late generator
late = snd (fst singleton)

abstract
  nonzero : ¬ (generator ≡ 1π' 62)
  nonzero z = T.rec Empty.isProp⊥ (λ { (t , h) → T.rec Empty.isProp⊥
    (λ { (v , p , e) → Over.high t v p (e ∙ z) }) h }) late
