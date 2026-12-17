{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesConeExtension where

-- The third James attachment detects nullity on the preceding stage.
-- The retraction is relative to J₂, which is sufficient for the kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import HopfKernel.AttachmentKernel using (post-injective)
open import StemSeven.JamesDimension using
  (module Stage; Dimension; dim-stage₂; dim-seam₃; dim-sphere; section-connectivity)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesBoundary as B
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import StemSeven.JamesCover as E
import FibreExtension

cone : Pointed₀
cone = P.cofib (fst B.third-attaching) , P.inr (pt J.stage)

include : J.stage →∙ cone
include = P.inr , refl

private
  open Dim using (weaken)

  product : Dimension 12 (S₊ 4 × Stage.𝕁 2)
  product R c = T.map (λ f z → f (fst z) (snd z))
    (dim-sphere (λ x → (y : Stage.𝕁 2) → R (x , y))
      (λ x → section-connectivity 8 dim-stage₂ 5 (λ y → R (x , y)) (λ y → c (x , y))))

  abstract
    dim-three : Dimension 12 (typ F.three)
    dim-three = Dim.along-equiv (invEquiv (Stage.𝕁ₙ₊₂≃Pushout 1))
      (Dim.pushout 11 _ _ (weaken (weaken (weaken dim-seam₃))) product
        (weaken (weaken (weaken (weaken dim-stage₂)))))

    dim-two : Dimension 11 (typ J.stage)
    dim-two = Dim.along-equiv (invEquiv B.Two.C≃J₂)
      (weaken (weaken (weaken dim-stage₂)))

    connected : isConnected 2 (typ F.three)
    connected = connectedFunPresConnected 2
      (isConnectedSubtr 2 3 (isConnectedPath 5 (sphereConnected 5) _ _))
      (isConnectedFunSubtr 2 14 _ F.read-three-connected)

    stage : isConnectedFun 12 (fst N.include)
    stage = isConnectedComp _ _ 12 (Stage.isConnectedIncl 4 (sphereConnected 4) 2)
      (isEquiv→isConnected _ (snd B.Two.C≃J₂) 12)

  module Extend = FibreExtension.Across.At 12 (fst N.include) stage (pt F.three)
    connected (fst E.pointed-cover) E.pointed-cover-connected (fst include)
    (P.inl tt) (λ s → sym (P.push s))

  based : {X Y : Pointed₀} (f : X →∙ Y) (y : typ Y) →
    (fst f ≡ (λ _ → y)) → f ≡ const∙ X Y
  based {X} {Y} (g , p) y h = J (λ u _ → (q : u (pt X) ≡ pt Y) → (u , q) ≡ const∙ X Y)
    (λ q i → (λ _ → q i) , λ j → q (i ∨ j)) (sym h) p

  abstract
    descend : (x : π' 14 J.stage) → isInKer (π'∘∙Hom 13 N.include) x →
      isInKer (π'∘∙Hom 13 include) x
    descend = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u p →
      T.rec2 (ST.squash₂ _ _) (λ { (r , e) h → cong ST.∣_∣₂
        (based (include ∘∙ u) (r (pt F.three)) (funExt λ s →
          sym (e (fst u s)) ∙ cong r (λ i → fst (h i) s))) })
        (Extend.extend refl dim-two dim-three) (Iso.fun ST.PathIdTrunc₀Iso p)

    agrees : (x : π' 14 J.stage) →
      fst (π'∘∙Hom 13 J.read-word) x ≡
      fst (π'∘∙Hom 13 F.read-three) (fst (π'∘∙Hom 13 N.include) x)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (cong (_∘∙ u) (sym N.read-agrees) ∙ ∘∙-assoc F.read-three N.include u)

abstract
  kernel : (x : π' 14 J.stage) → isInKer (π'∘∙Hom 13 J.read-word) x →
    isInKer (π'∘∙Hom 13 include) x
  kernel x p = descend x (post-injective 13 F.read-three F.read-three-connected _
    (sym (agrees x) ∙ p))
