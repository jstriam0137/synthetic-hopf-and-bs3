{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.FiniteKernelExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors using (isFinSetTotal)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import Cubical.HITs.PropositionalTruncation as PT

module At {X C : AbGroup ℓ-zero} (r : AbGroupHom X C) where
  private
    module H = AbGroupStr (X .snd)
    module G = AbGroupStr (C .snd)
    module R = IsGroupHom (r .snd)
    im-set : isSet (Im r)
    im-set = isSetΣ G.is-set (λ _ → isProp→isSet PT.squash₁)

  cover : X .fst → Im r
  cover x = r .fst x , PT.∣ x , refl ∣₁

  shift : (c : Im r) (w : fiber (r .fst) (c .fst)) → Iso (Ker r) (fiber cover c)
  Iso.fun (shift c (x , e)) (k , z) = (k H.+ x) , Σ≡Prop (λ _ → PT.squash₁)
    (R.pres· k x ∙ cong₂ G._+_ z e ∙ G.+IdL (c .fst))
  Iso.inv (shift c (x , e)) (v , p) = (v H.- x) ,
    R.pres· v (H.- x) ∙ cong₂ G._+_ (cong fst p) (R.presinv x ∙ cong G.-_ e) ∙ G.+InvR (c .fst)
  Iso.sec (shift c (x , e)) (v , p) = Σ≡Prop (λ _ → im-set _ _)
    (sym (H.+Assoc v (H.- x) x) ∙ cong (v H.+_) (H.+InvL x) ∙ H.+IdR v)
  Iso.ret (shift c (x , e)) (k , z) = Σ≡Prop (λ _ → G.is-set _ _)
    (sym (H.+Assoc k x (H.- x)) ∙ cong (k H.+_) (H.+InvR x) ∙ H.+IdR k)

  finite : isFinSet (Ker r) → isFinSet (Im r) → isFinSet (X .fst)
  finite kernel image = isFinSetTotal _ (_ , image) cover λ c → PT.rec isPropIsFinSet
    (λ w → EquivPresIsFinSet (isoToEquiv (shift c w)) kernel) (c .snd)
