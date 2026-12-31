{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyConeRepresentative where

-- A fourfold bracket modeled by extensions over the three-cell complex
-- S⁶⁰ ∪₂ e⁶¹ ∪_c e⁶³. Fixing r fixes the coextension c of η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π')
open import HopfWitnesses using (η₆₀)
open import NuStarNu using (ν₆₂)
open import MooreEtaCone using (two; module C)
import MooreEtaNuCone
open ST using (∣_∣₂)

module System = MooreEtaNuCone.At η₆₀ ν₆₂ using (module M; module Step)
Track = System.M.Right
S = S₊∙ 46

module At (r : Track) where
  module M = System.Step r
  D = M.U.A.Cofiber
  module Along {X : Pointed₀} (b : D →∙ X) where
    bottom = (b ∘∙ M.U.A.quotient) ∘∙ C.quotient
    value : M.Right → S₊∙ 66 →∙ X
    value q = b ∘∙ M.coextension q

    module Post {Y : Pointed₀} (p : X →∙ Y) where
      abstract
        restrict : ((p ∘∙ b) ∘∙ M.U.A.quotient) ∘∙ C.quotient ≡ p ∘∙ bottom
        restrict = cong (_∘∙ C.quotient) (∘∙-assoc p b M.U.A.quotient)
          ∙ ∘∙-assoc p (b ∘∙ M.U.A.quotient) C.quotient

        evaluate : (q : M.Right) → (p ∘∙ b) ∘∙ M.coextension q ≡ p ∘∙ value q
        evaluate q = ∘∙-assoc p b (M.coextension q)

  Represents : π' 60 S → π' 66 S → Type₀
  Represents y x = T.∥ Σ[ b ∈ (D →∙ S) ] Σ[ q ∈ M.Right ]
    (∣ Along.bottom b ∣₂ ≡ y) × (∣ Along.value b q ∣₂ ≡ x) ∥₁

Member : π' 60 S → π' 66 S → Type₀
Member y x = T.∥ Σ[ r ∈ Track ] At.Represents r y x ∥₁
