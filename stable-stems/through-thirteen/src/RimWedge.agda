{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimWedge where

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

import FibreConeExcision as Ex

-- The cross term in degree 17 is killed by two.
open import Cubical.Homotopy.Group.Base using (π'Iso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Foundations.Equiv using (secEq)
open import StableStems.ClassicalLow using (first)
open import ThreeByThree using (send; Period)
import StemSeven.TorsionTransfer
import Cubical.Algebra.Group.Properties
import SuspendedClasses as SC
open IsGroupHom
W = S₊∙ 7 ⋁∙ₗ S₊∙ 10
Top = Jn.join∙ (S₊∙ 6) (S₊∙ 9)
V = π'Gr 16 W
H = π'Gr 16 (S₊∙ 7)

attach : Top →∙ W
attach = joinTo⋁ {A = S₊∙ 6} {B = S₊∙ 9} , sym (P.push tt)

a = π'∘∙Hom 16 attach

private
  abstract
    connected : isConnected 4 (typ W)
    connected = isConnectedFun→isConnected 4
      (isConnectedFunCancel (P.inr {f = λ _ → ptSn 7} {g = λ _ → ptSn 10}) (λ _ → tt) 3
        (inrConnected 3 (λ _ → ptSn 7) (λ _ → ptSn 10)
          (isConnectedPoint 3 (isConnectedSubtr 4 4 (sphereConnected 7)) _))
        (isConnected→isConnectedFun 4 (isConnectedSubtr 4 7 (sphereConnected 10))))

    join-connected : isConnected 17 (typ Top)
    join-connected = isConnectedRetractFromIso 17 (IsoSphereJoin 6 9) (sphereConnected 16)

    high : isConnectedFun 3 (fst attach)
    high = isConnectedFunCancel' (fst attach) (λ _ → tt) 3
      (isConnected→isConnectedFun 4 connected)
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 14 join-connected))

  module B = Ex.Attachment 16 16 2 refl join-connected attach high

  prod : typ W → S₊ 7 × S₊ 10
  prod = ⋁↪ {A = S₊∙ 7} {B = S₊∙ 10}

  l : W →∙ S₊∙ 7
  l = fst ∘ prod , refl
  r : W →∙ S₊∙ 10
  r = snd ∘ prod , refl

  left = π'∘∙Hom 16 l
  right = π'∘∙Hom 16 r
  collapse = π'∘∙Hom 16 B.j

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

  sphere : S₊∙ 16 ≃∙ Top
  sphere = isoToEquiv (invIso (IsoSphereJoin 6 9)) , refl
  chart = π'Iso 16 sphere
  module X = GroupStr (snd V)

  abstract
    two : (x : fst V) → isInKer left x → isInKer right x → Period 2 V x
    two x p q = T.rec (X.is-set _ _) (λ { (v , t) →
      let u = invEq (fst chart) v in
      cong (pos 2 ℤ[ V ]·_) (sym t ∙ cong (fst a) (sym (secEq (fst chart) v))) ∙
      send {n = 2} a _ (send {n = 2} (GroupEquiv→GroupHom chart) u (Chart.period 1 _ (first 13) u)) })
      (B.kernel x (both x p q))

L : S₊∙ 7 →∙ W
L = P.inl , refl
R : S₊∙ 10 →∙ W
R = P.inr , sym (P.push tt)
i = π'∘∙Hom 16 L
j = π'∘∙Hom 16 R
v : fst V → fst V
v x = fst i (fst left x) X.· fst j (fst right x)

abstract
  split : (x : fst V) → pos 2 ℤ[ V ]· x ≡ pos 2 ℤ[ V ]· v x
  split x = Cubical.Algebra.Group.Properties.GroupTheory.·CancelR V
    (X.inv (pos 2 ℤ[ V ]· v x))
    (cong (pos 2 ℤ[ V ]· x X.·_) (sym (presinv (snd scale) (v x)))
      ∙ sym (pres· (snd scale) _ _) ∙ two _ (test left low) (test right hi)
      ∙ sym (X.·InvR _))
    where
    scale : GroupHom V V
    scale = StemSeven.TorsionTransfer.Torsion.scale V
      (Cubical.Homotopy.Group.Base.π'-comm 15 {A = W}) 2
    low : fst left (v x) ≡ fst left x
    low = pres· (snd left) _ _ ∙ cong₂ (GroupStr._·_ (snd H)) (p _) (q _)
      ∙ GroupStr.·IdR (snd H) _
      where
      p : (a : fst H) → fst left (fst i a) ≡ a
      p = S.elim (λ _ → S.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 5 (sphereConnected 7)) _ _ refl
      q : (a : fst (π'Gr 16 (S₊∙ 10))) → isInKer left (fst j a)
      q = S.elim (λ _ → S.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 5 (sphereConnected 7)) _ _ refl
    hi : fst right (v x) ≡ fst right x
    hi = pres· (snd right) _ _ ∙ cong₂ (GroupStr._·_ (snd (π'Gr 16 (S₊∙ 10)))) (p _) (q _)
      ∙ GroupStr.·IdL (snd (π'Gr 16 (S₊∙ 10))) _
      where
      p : (a : fst H) → isInKer right (fst i a)
      p = S.elim (λ _ → S.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 8 (sphereConnected 10)) _ _ refl
      q : (a : fst (π'Gr 16 (S₊∙ 10))) → fst right (fst j a) ≡ a
      q = S.elim (λ _ → S.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 8 (sphereConnected 10)) _ _ refl
    test : {D : Cubical.Algebra.Group.Base.Group₀} (f : GroupHom V D) →
      fst f (v x) ≡ fst f x → isInKer f (x X.· X.inv (v x))
    test {D} f t = pres· (snd f) _ _
      ∙ cong (fst f x Y.·_) (presinv (snd f) _ ∙ cong Y.inv t) ∙ Y.·InvR _
      where module Y = GroupStr (snd D)

forget = left
other = right
