{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedSourceComposition where

-- Source naturality of the complete normalized map, including its
-- normalization path. This is a neutral function-space lemma.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)

private
  variable
    ℓX ℓS ℓT ℓU ℓB ℓD : Level

postcomposeNormalized : {X : Type ℓX} {S : Type ℓS}
  {B : Type ℓB} {D : Type ℓD}
  (unit : X → S) (constant : X → B) (post : B → D) →
  NormalizedMap unit constant → NormalizedMap unit (post ∘ constant)
postcomposeNormalized unit constant post (f , keep) =
  (post ∘ f) , λ x → cong post (keep x)

abstract
  postcomposeComposition : {X : Type ℓX} {S : Type ℓS}
    {T : Type ℓT} {B : Type ℓB} {D : Type ℓD}
    (unit : X → S) (middle : X → T) (constant : X → B)
    (post : B → D)
    (first : NormalizedMap unit middle)
    (second : NormalizedMap middle constant) →
    postcomposeNormalized unit constant post
      (composeNormalized unit middle constant first second)
    ≡ composeNormalized unit middle (post ∘ constant) first
      (postcomposeNormalized middle constant post second)
  postcomposeComposition unit middle constant post first second i =
    (post ∘ fst second ∘ fst first) , λ x →
      cong-∙ post (snd second x) (cong (fst second) (snd first x)) i

  sourceThroughEnvironment : {X : Type ℓX} {S : Type ℓS}
    {T : Type ℓT} {U : Type ℓU} {B : Type ℓB} {D : Type ℓD}
    (unit : X → S) (middle : X → T) (constant : X → B)
    (restrictEnvironment : T → U) (restrictSection : B → D)
    (wholeEnvironment : NormalizedMap unit middle)
    (localEnvironment : NormalizedMap unit (restrictEnvironment ∘ middle))
    (environmentPath : postcomposeNormalized unit middle restrictEnvironment
      wholeEnvironment ≡ localEnvironment)
    (wholeReader : NormalizedMap middle constant)
    (localReader : NormalizedMap (restrictEnvironment ∘ middle)
      (restrictSection ∘ constant))
    (readerPath : postcomposeNormalized middle constant restrictSection wholeReader
      ≡ strictPrecomposeNormalized middle restrictEnvironment
        (restrictSection ∘ constant) localReader) →
    postcomposeNormalized unit constant restrictSection
      (composeNormalized unit middle constant wholeEnvironment wholeReader)
    ≡ composeNormalized unit (restrictEnvironment ∘ middle)
        (restrictSection ∘ constant) localEnvironment localReader
  sourceThroughEnvironment unit middle constant restrictEnvironment restrictSection
    wholeEnvironment localEnvironment environmentPath wholeReader localReader readerPath =
    postcomposeComposition unit middle constant restrictSection wholeEnvironment wholeReader
    ∙ cong (composeNormalized unit middle (restrictSection ∘ constant) wholeEnvironment)
        readerPath
    ∙ cong (λ e → composeNormalized unit (restrictEnvironment ∘ middle)
        (restrictSection ∘ constant) e localReader) environmentPath

-- Restrict a fully specified comparison of composable paths.
restrictComposite : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'}
  (f : A → B) {x y z : A} (p : x ≡ y) (q : y ≡ z)
  {r : x ≡ z} → p ∙ q ≡ r → cong f p ∙ cong f q ≡ cong f r
restrictComposite f p q e = sym (cong-∙ f p q) ∙ cong (cong f) e
