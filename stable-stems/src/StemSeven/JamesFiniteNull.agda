{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesFiniteNull where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (+-comm)
open import Cubical.Homotopy.Connected using (isConnected)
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
import StemSeven.JamesReading as J
import StemSeven.JamesFinite as F
import StemSeven.JamesBoundary as B

private
  module Read = J.J₂.LoopComparison 4 (sphereConnected 4) (isConnectedSubtr 2 3 (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))

include : J.stage →∙ F.three
include = (λ x → I.incl (fst J.J₂.C≃J₂ x)) , refl

read-agrees : F.read-three ∘∙ include ≡ J.read-word
read-agrees = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z →
  cong (fst Read.∞≃Ω) (sym (Colim.push (fst J.J₂.C≃J₂ z))))

attaching-in-third-null : ST.∣ include ∘∙ B.third-attaching ∣₂ ≡ 1π' 11
attaching-in-third-null = post-injective 10 F.read-three
  (isConnectedFunSubtr 13 3 _ F.read-three-connected) _ (cong ST.∣_∣₂
    (sym (∘∙-assoc F.read-three include B.third-attaching)
     ∙ cong (_∘∙ B.third-attaching) read-agrees ∙ B.read-third-null))

pointed-null : PT.∥ include ∘∙ B.third-attaching ≡ const∙ _ _ ∥₁
pointed-null = Iso.fun ST.PathIdTrunc₀Iso attaching-in-third-null
