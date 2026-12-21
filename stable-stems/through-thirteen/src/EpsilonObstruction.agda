{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonObstruction where

-- The obstruction descends through the set of homotopy classes.
-- It is the same for every representative of the marked class ε.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import EpsilonBracket using (Representative; exists; module On)
open import Epsilon using (ε)
import KappaFamily as K

module Descend {A B : Type₀} (x : ST.∥ A ∥₂) (s : isSet B)
    (f : (Σ[ u ∈ A ] ST.∣ u ∣₂ ≡ x) → B) where
  R = Σ[ u ∈ A ] ST.∣ u ∣₂ ≡ x
  private
    abstract
      same : (u v : R) → f u ≡ f v
      same u v = T.rec (s _ _)
        (λ p → cong f (Σ≡Prop (λ _ → ST.squash₂ _ _) p))
        (Iso.fun ST.PathIdTrunc₀Iso (snd u ∙ sym (snd v)))

  abstract
    read : T.∥ R ∥₁ → B
    read = T.rec→Set s f same

    agrees : (h : T.∥ R ∥₁) (u : R) → read h ≡ f u
    agrees h u = cong read (T.squash₁ h T.∣ u ∣₁)

private
  module A = GroupStr (snd K.G)
  module Read = Descend ε A.is-set On.obstruction

obstruction : fst K.G
obstruction = Read.read exists

Defined = T.∥ Σ[ w ∈ Representative ] On.Four.Candidate w ∥₁

opaque
  agrees : (w : Representative) → obstruction ≡ On.obstruction w
  agrees = Read.agrees exists

  twice : K.Period obstruction
  twice = T.rec (A.is-set _ _) (λ w →
    cong (pos 2 ℤ[ K.G ]·_) (agrees w) ∙ On.twice w) exists

  compatible : obstruction ≡ A.1g → (w : Representative) → T.∥ On.Four.System w ∥₁
  compatible z w = On.sufficient w (sym (agrees w) ∙ z)

  necessary : (w : Representative) → On.Four.System w → obstruction ≡ A.1g
  necessary w c = agrees w ∙ On.necessary w c

  criterion : (obstruction ≡ A.1g) ≡ Defined
  criterion = hPropExt (A.is-set _ _) T.squash₁
    (λ z → T.rec T.squash₁ (λ w → T.map
      (λ c → w , On.Four.from-system w c) (compatible z w)) exists)
    (T.rec (A.is-set _ _) (λ w → T.rec (A.is-set _ _)
      (λ v → necessary (fst w) (fst v)) (snd (snd w))))

  from-three : pos 3 ℤ[ K.G ]· obstruction ≡ A.1g → Defined
  from-three t = transport criterion (sym (A.·IdR obstruction)
    ∙ cong (obstruction A.·_) (sym twice) ∙ t)
