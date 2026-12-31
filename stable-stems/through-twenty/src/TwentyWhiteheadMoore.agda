{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyWhiteheadMoore where

-- The η-axis of H₂₀ has a lift of order two. First extend η across
-- the bottom of the Moore cone in the homotopy fibre of W₁₉.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.Data.Empty
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import HigherStems.TodaNullVariation using (module Adjunct)
open import TodaTranslation using (module Adjunction)
open import StableStems.ClassicalLow using (first; first-at-one)
open import LowProducts using (η)
open import WhiteheadReadout using (module TwoCases)
open import JoinInterchange using (normalize-many)
open import EighteenUpperColumns using (w; rise; onto; A₁₆)
open import WhiteheadQuadratic using (W)
open import WhiteheadMoore using (module L; module Given; C; u; Step)
import NineteenEtaDeath
open S using (∣_∣₂)

private
  module A = Adjunct C C
  module F = TwoCases (first 0)
  module H = TwoCases (first 34)

  abstract
    loop : T.∥ Step ∥₁
    loop = get F.one refl
      where
      get : (x : fst (StableStems.ClassicalLow.H.G 0)) → x ≡ F.one → T.∥ Step ∥₁
      get = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
        λ h e → let p = Iso.inv A.comparison h
                    q = cong ∣_∣₂ (Iso.sec A.comparison h) ∙ e
                in T.map (λ t → p , t , λ z → F.live (sym q ∙ cong ∣_∣₂ (cong A.map z ∙ A.unit)))
                  (A.null-loop (p ∙ p) (cong ∣_∣₂ (Adjunction.product C C p p)
                    ∙ cong₂ F.A._·_ q q ∙ cong (F.one F.A.·_) (sym (F.A.·IdR F.one))
                    ∙ F.C.period F.one))

    lift : T.∥ L.Result ∥₁
    lift = T.rec T.squash₁ (λ { (v , t) → get v t }) (onto w)
      where
      get : (v : fst A₁₆) → fst rise v ≡ w → T.∥ L.Result ∥₁
      get = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
        λ g e → T.rec T.squash₁ (λ a → T.rec T.squash₁
          (Given.At.extension g a (λ v → NineteenEtaDeath.zero ∣ v ∣₂)) loop)
          (Iso.fun S.PathIdTrunc₀Iso (sym e ∙ cong ∣_∣₂ (sym (normalize-many 33 15 3 g))))

abstract
  exists : T.∥ Σ[ b ∈ (L.M.M →∙ S₊∙ 37) ] (∣ b ∘∙ L.M.bottom ∣₂ ≡ ∣ η 34 ∣₂)
    × (∣ W ∘∙ b ∣₂ ≡ ∣ const∙ _ _ ∣₂) ∥₁
  exists = T.map (λ { (b , live , t) → b , Sum.rec (λ z → Cubical.Data.Empty.rec (live z))
    (λ r → r ∙ first-at-one 34) (H.cases ∣ b ∘∙ L.M.bottom ∣₂) , cong ∣_∣₂ t }) lift
