{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ThirdJamesFiniteNull where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.SequentialColimit as Colim
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import HopfKernel.AttachmentKernel using (post-injective)
import JamesRimPrimaryLift as J
import JamesRimFiniteStage as F
import ThirdJamesBoundary as B

private
  module Read = J.J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))

include : J.stage →∙ F.three
include = (λ x → I.incl (fst J.J₂.C≃J₂ x)) , refl

read-agrees : F.read-three ∘∙ include ≡ J.read-word
read-agrees = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z →
  cong (fst Read.∞≃Ω) (sym (Colim.push (fst J.J₂.C≃J₂ z))))

attaching-in-third-null : ST.∣ include ∘∙ B.third-attaching ∣₂ ≡ 1π' 5
attaching-in-third-null = post-injective 4 F.read-three
  (isConnectedFunSubtr 7 1 _ F.read-three-connected) _ (cong ST.∣_∣₂
    (sym (∘∙-assoc F.read-three include B.third-attaching)
     ∙ cong (_∘∙ B.third-attaching) read-agrees ∙ B.read-third-null))

pointed-null : PT.∥ include ∘∙ B.third-attaching ≡ const∙ _ _ ∥₁
pointed-null = Iso.fun ST.PathIdTrunc₀Iso attaching-in-third-null
