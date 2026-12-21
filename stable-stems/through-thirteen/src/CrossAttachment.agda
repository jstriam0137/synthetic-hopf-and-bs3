{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CrossAttachment where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (_⋁∙ₗ_; ⋁↪)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Whitehead using (joinTo⋁; Iso-Susp×Susp-cofibJoinTo⋁; Susp×Susp→cofibW≡)
open import CellObstruction using (pointed)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
import FibreConeExcision as Ex

-- In degree 16 the two projections of a double vanish. Thus
-- every double comes from the attaching sphere of the product.
W = S₊∙ 7 ⋁∙ₗ S₊∙ 10
Top = Jn.join∙ (S₊∙ 6) (S₊∙ 9)
V = π'Gr 15 W
H = π'Gr 15 (S₊∙ 7)

attach : Top →∙ W
attach = joinTo⋁ {A = S₊∙ 6} {B = S₊∙ 9} , sym (P.push tt)

a = π'∘∙Hom 15 attach

private
  abstract
    connected : isConnected 3 (typ W)
    connected = isConnectedFun→isConnected 3
      (isConnectedFunCancel (P.inr {f = λ _ → ptSn 7} {g = λ _ → ptSn 10}) (λ _ → tt) 2
        (inrConnected 2 (λ _ → ptSn 7) (λ _ → ptSn 10)
          (isConnectedPoint 2 (isConnectedSubtr 3 5 (sphereConnected 7)) _))
        (isConnected→isConnectedFun 3 (isConnectedSubtr 3 8 (sphereConnected 10))))

    join-connected : isConnected 17 (typ Top)
    join-connected = isConnectedRetractFromIso 17 (IsoSphereJoin 6 9) (sphereConnected 16)

    high : isConnectedFun 2 (fst attach)
    high = isConnectedFunCancel' (fst attach) (λ _ → tt) 2
      (isConnected→isConnectedFun 3 connected)
      (isConnected→isConnectedFun 2 (isConnectedSubtr 2 15 join-connected))

  module B = Ex.Attachment 15 16 1 refl join-connected attach high

  prod : typ W → S₊ 7 × S₊ 10
  prod = ⋁↪ {A = S₊∙ 7} {B = S₊∙ 10}

  l : W →∙ S₊∙ 7
  l = fst ∘ prod , refl
  r : W →∙ S₊∙ 10
  r = snd ∘ prod , refl

  left = π'∘∙Hom 15 l
  right = π'∘∙Hom 15 r
  collapse = π'∘∙Hom 15 B.j

  e : typ B.Y ≃ (S₊ 7 × S₊ 10)
  e = compEquiv P.pushoutSwitchEquiv
    (isoToEquiv (invIso (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ 6) (S₊ 9) (ptSn 6) (ptSn 9))))

  abstract
    compare : (x : typ W) → fst e (fst B.j x) ≡ prod x
    compare = funExt⁻ (Susp×Susp→cofibW≡ (S₊ 6) (S₊ 9) (ptSn 6) (ptSn 9))

    both : (x : fst V) → isInKer left x → isInKer right x → isInKer collapse x
    both = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _))
      λ f p q → pointed (B.j ∘∙ f) (T.rec2 T.squash₁ (λ u v →
        T.∣ invEq e (ptSn 7 , ptSn 10) , funExt (λ z →
          sym (retEq e _) ∙ cong (invEq e)
            (compare (fst f z) ∙ ≡-× (cong (λ b → fst b z) u) (cong (λ b → fst b z) v))) ∣₁)
        (Iso.fun (S.PathIdTrunc₀Iso {a = l ∘∙ f} {b = const∙ _ _}) p)
        (Iso.fun (S.PathIdTrunc₀Iso {a = r ∘∙ f} {b = const∙ _ _}) q))

abstract
  double : ((x : fst H) → pos 2 ℤ[ H ]· x ≡ 1π' 16) →
    (x : fst V) → isInIm a (pos 2 ℤ[ V ]· x)
  double two x = B.kernel _ (both _
    (homPresℤ· left x (pos 2) ∙ two _)
    (homPresℤ· right x (pos 2) ∙ Chart.period 1 _ (sixth-stem 2) _))
