{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfKernel.JamesStage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
open import Cubical.HITs.Join
open import Cubical.HITs.James.Inductive
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.Inductive.Base as StageBase
import Cubical.HITs.James.Inductive.Reduced as Red
import Cubical.HITs.James.Inductive.ColimitEquivalence as Words
import Cubical.HITs.SequentialColimit as Colim
import Cubical.HITs.James.LoopSuspEquiv as JLoop
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Whitehead
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin ; sphere→Join)

-- For a suspension X, the folded Whitehead attachment gives J₂(X).
module Cell (A∙@(A , a) : Pointed₀) where
  X∙ = Susp∙ A
  X = Susp A
  W : join A A → X∙ ⋁ X∙
  W = joinTo⋁ {A = A∙} {B = A∙}

  C = Pushout (λ (_ : join A A) → tt) (fold⋁ ∘ W)
  M = Pushout {B = Pushout W (λ _ → tt)} inl (fold⋁ {A = X∙})

  M≃C : M ≃ C
  M≃C = pushoutSwitchEquiv ∙ₑ
    isoToEquiv (PushoutDistr.PushoutDistrIso (fold⋁ {A = X∙}) W (λ _ → tt))
    ∙ₑ pushoutSwitchEquiv

  M≃J₂push : M ≃ Pushout {A = X∙ ⋁ X∙} ⋁↪ fold⋁
  M≃J₂push = pushoutEquiv inl fold⋁ ⋁↪ fold⋁
    (idEquiv _) (isoToEquiv (invIso (Iso-Susp×Susp-cofibJoinTo⋁ A A a a)))
    (idEquiv _) (Susp×Susp→cofibW≡ A A a a) refl

  module Stage = JamesInd X∙

  C≃J₂ : C ≃ Stage.𝕁 2
  C≃J₂ = invEquiv M≃C ∙ₑ M≃J₂push ∙ₑ invEquiv Stage.𝕁₂≃P[X×X←X⋁X→X]

  module LoopComparison (d : ℕ) (conn : isConnected (1 + d) X)
                        (connected : isConnected 2 X) where
    read : Red.𝕁Red∞ X∙ ≃ J.James X∙
    read = isoToEquiv (iso (Words.𝕁→James X∙) (Words.J→𝕁ames X∙)
                           (Words.J→𝕁→James X∙) (Words.𝕁→J→𝕁ames X∙))
    ∞≃words = Red.𝕁ames∞≃𝕁Red∞ X∙ ∙ₑ read
    ∞≃Ω = ∞≃words ∙ₑ JLoop.J≃ΩΣ X∙ connected
    cell→Ω : C → fst (Ω (Susp∙ X))
    cell→Ω = fst ∞≃Ω ∘ Stage.inl∞ d conn 2 ∘ fst C≃J₂

    cell→Ω-connected : isConnectedFun (3 · d) cell→Ω
    cell→Ω-connected = isConnectedComp _ _ _
      (isEquiv→isConnected _ (snd ∞≃Ω) _)
      (isConnectedComp _ _ _ (Stage.isConnectedInl d conn 2)
        (isEquiv→isConnected _ (snd C≃J₂) _))

    private
      one : X → Stage.𝕁 1
      one x = StageBase._∷_ x StageBase.[]

      bottom-J₂ : (x : X) → fst C≃J₂ (inr x) ≡ StageBase.incl (one x)
      bottom-J₂ x =
        cong (invEq Stage.𝕁₂≃P[X×X←X⋁X→X] ∘ fst M≃J₂push) (retEq M≃C (inr x))
        ∙ retEq Stage.𝕁₂≃P[X×X←X⋁X→X] (StageBase.incl (one x))

      read-one : (x : X) → ∞≃words .fst (Colim.incl (one x)) ≡ J._∷_ x J.[]
      read-one x = cong (λ z → J._∷_ z J.[]) (transportRefl x)

      code = JLoop.Code X∙ connected
      encode = JLoop.ΩΣ≃J X∙ connected
      merid-code : (x : X) (xs : J.James X∙)
        → subst code (merid x) xs ≡ J._∷_ x xs
      merid-code x xs = uaβ (_ , JLoop.isEquiv∷ X∙ connected x) xs

      encode-unit : (x : X) → fst encode (toSusp X∙ x) ≡ J._∷_ x J.[]
      encode-unit x =
        substComposite code (merid x) (sym (merid (pt X∙))) J.[]
        ∙ cong (subst code (sym (merid (pt X∙))))
            (merid-code x J.[] ∙ J.unit (J._∷_ x J.[]) ∙ sym (merid-code (pt X∙) _))
        ∙ transport⁻Transport (cong code (merid (pt X∙))) _

    bottom-is-suspension-unit : (x : X) → cell→Ω (inr x) ≡ toSusp X∙ x
    bottom-is-suspension-unit x =
      cong (fst ∞≃Ω) (cong Colim.incl (bottom-J₂ x) ∙ sym (Colim.push (one x)))
      ∙ cong (invEq encode) (read-one x ∙ sym (encode-unit x))
      ∙ retEq encode (toSusp X∙ x)

