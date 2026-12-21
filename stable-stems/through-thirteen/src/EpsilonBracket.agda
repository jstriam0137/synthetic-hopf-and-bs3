{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonBracket where

-- A representative of the marked ε determines the triple obstruction.
-- This statement is uniform in the representative and its marking.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import SuspensionComposition using (raise)
open import Epsilon using (ε)
open import EpsilonNu using (ν₂₆; product)
open import TwelfthStable using (stable)
import KappaFamily as K

Representative = Σ[ e ∈ (S₊∙ 18 →∙ S₊∙ 10) ] ST.∣ e ∣₂ ≡ ε
module On (w : Representative) = K.For (stable 4) (raise 17 9 8 (fst w)) ν₂₆
  (product (fst w) (snd w))

abstract
  exists : T.∥ Representative ∥₁
  exists = ST.elim {B = λ x → T.∥ Σ[ e ∈ (S₊∙ 18 →∙ S₊∙ 10) ] ST.∣ e ∣₂ ≡ x ∥₁}
    (λ _ → isProp→isSet T.squash₁) (λ e → T.∣ e , refl ∣₁) ε

  defined : ((x : fst K.G) → K.Period x → x ≡ 1π' 31) →
    T.∥ Σ[ w ∈ Representative ] On.Four.Candidate w ∥₁
  defined odd = T.rec T.squash₁ (λ w → T.map
    (λ c → w , On.Four.from-system w c)
    (On.sufficient w (odd (On.obstruction w) (On.twice w)))) exists
