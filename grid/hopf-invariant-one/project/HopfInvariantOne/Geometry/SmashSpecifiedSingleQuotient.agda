{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashSpecifiedSingleQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit; symDistr)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.CofiberSpecifiedNullTrack as Selected
import HopfInvariantOne.Geometry.SmashTotalConePartialNulls as Partial
import HopfInvariantOne.Geometry.SmashTotalConeZeroTracks as Zero
import HopfInvariantOne.Geometry.SmashCofiberQuotient as Read
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Natural
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Mapping
import HopfInvariantOne.Geometry.SmashMappingPureNaturality as Pure
import HopfInvariantOne.Geometry.CofiberAmbientTracks as Ambient
import HopfInvariantOne.Geometry.SmashAdjunctionPureTracks as Adj

module At {ℓ : Level} {A B : Pointed ℓ} (f : A →∙ B) (X : Pointed ℓ) where
  module L = Partial.Left f X
  T = L.F.Cofiber ⋀∙ X
  private
    M = X →∙ T ∙
    q = L.F.quotient
    module K = Read.Construction.ForTarget f X T (idfun∙ T)
    module N = Zero.Target L.F.Cofiber X
    module W = Natural.Left f X using (forward; equivalence)
    c = K.transformed-cone
    p₁ = sym (Cof.PointedArrow.specified-extension-codomain f (K.cone .fst) (K.cone .snd))
    p₂ = cong (_∘∙ q) (Iso.sec (Cone.pointedConeMappingIso f M) K.curried)
    p₃ = sym (Smash.uncurry-precompose q K.curried)
    p₄ = cong (_∘∙ L.d) (Iso.sec (Smash.adjunctionIso L.F.Cofiber X T) (idfun∙ T))
    p₅ = ∘∙-idʳ L.d
    ambient : c .fst ≡ L.d
    ambient = cong Smash.uncurry (p₁ ∙ p₂) ∙ p₃ ∙ p₄ ∙ p₅
    ambient-at : (s : typ B) (b : typ X) → cong (λ h → h .fst (inr (s , b))) ambient ≡ refl
    ambient-at s b = cong-∙ ev (cong Smash.uncurry (p₁ ∙ p₂)) (p₃ ∙ p₄ ∙ p₅)
      ∙ Pure.zero-loop (cong-∙ ec p₁ p₂ ∙ Pure.zero-loop refl
        (cong (cong eX) (Ambient.At.AtPoint.section-at f (typ M) (pt M) K.curried s)))
        (cong-∙ ev p₃ (p₄ ∙ p₅) ∙ Pure.zero-loop (cong sym (Mapping.uncurry-precompose-core q K.curried s b))
        (cong-∙ ev p₄ p₅ ∙ Pure.zero-loop (Adj.At.AtPoint.section-at L.F.Cofiber X (typ T) (pt T) (idfun∙ T) (inr s) b) refl))
      where
      ec = λ h → h .fst s .fst b
      ev = λ h → h .fst (inr (s , b))
      eX = λ h → h .fst b
    module Element (a : typ A) (x : typ X) where
      eX : (X →∙ T) → typ T
      eX h = h .fst x
      part = cong (K.curried .fst) (push a)
      raw : cong (λ h → h .fst a .fst x) (K.cone .snd) ≡ N.left x (sym (push a))
      raw = cong sym (cong-∙ eX (sym (K.curried .snd)) part)
        ∙ symDistr (sym (cong eX (K.curried .snd))) (cong eX part)
        ∙ cong (cong (λ k → N.pair k x) (sym (push a)) ∙_) (sym (rUnit (sym (N.ry x))))
      same-null : cong (λ h → h .fst (inr (a , x))) (c .snd) ≡ cong (λ h → h .fst (inr (a , x))) L.null
      same-null = Mapping.cone-smash-null-core f X K.cone a x ∙ raw
        ∙ cong (N.left x) (sym (Selected.At.track f a)) ∙ sym (L.pure a x)
  cone : K.transformed-cone ≡ (L.d , L.null)
  cone = Mapping.cone-smash-path-from-core f c (L.d , L.null) ambient λ a x →
    Element.same-null a x ∙ lUnit _ ∙ cong (_∙ cong (λ h → h .fst (inr (a , x))) L.null) (sym (ambient-at (f .fst a) x))
  specific = Cof.PointedArrow.specified-extension L.u L.d L.null
  agrees : W.forward ≡ specific
  agrees = cong (Iso.fun (Cone.pointedConeMappingIso L.u T)) cone
  equivalence : isEquiv (specific .fst)
  equivalence = subst isEquiv (cong fst agrees) (W.equivalence .fst .snd)
