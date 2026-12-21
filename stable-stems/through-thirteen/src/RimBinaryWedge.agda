{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimBinaryWedge where

-- Both axes are finite. The mixed attaching class, of infinite
-- order in the wedge, has at most two values in the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq; secEq)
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

open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import StemSeven.JamesReading using (module M)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound; image-precompose)
open import StemThree.GroupImageBound using (extension-from-lift)
open import RimDirection using (F; module Relative)
open import CrossAttachment using (W; Top; V; H; a; attach)
import SevenClassification
import JamesBinaryDescent
import BinarySummand
open IsGroupHom

abstract
  pair : {m n : ℕ} {A B : Type₀} → Bound m A → Bound n B → Bound (m · n) (A × B)
  pair h k l f = T.map2 (λ { (a , p) (b , q) → (λ i → pair-label (a i , b i)) ,
    λ i j r → let t = pair-label-injective r in ≡-× (p i j (cong fst t)) (q i j (cong snd t)) })
    (h l (fst ∘ f)) (k l (snd ∘ f))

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

  G = DirProd H (π'Gr 15 (S₊∙ 10))
  axes : GroupHom V G
  fst axes v = fst left v , fst right v
  snd axes = makeIsGroupHom (λ x y → ≡-× (pres· (snd left) x y) (pres· (snd right) x y))

  abstract
    seven : Bound 16 (fst H)
    seven = T.rec (isPropBound 16 (fst H)) (λ chart → group-equiv-bound chart
      (pair {8} {2} (pair {2} {4} (fin-bound 2) (pair {2} {2} (fin-bound 2) (fin-bound 2)))
        (fin-bound 2))) SevenClassification.sixteen-seven

    size : ImageBound 32 (fst axes)
    size _ f = pair {16} {2} seven (Chart.bound 1 _ (sixth-stem 2)) _ (fst axes ∘ f)

    exact : (x : fst V) → isInKer axes x → isInIm Relative.cross x
    exact x p = T.map (λ { (v , t) → invEq (fst Relative.e) v ,
      cong (fst a) (secEq (fst Relative.e) v) ∙ t })
      (B.kernel x (both x (cong fst p) (cong snd p)))

abstract
  bound : (h : W →∙ M.Q.fib) → ImageBound 64 (fst (π'∘∙Hom 15 h))
  bound h = extension-from-lift (π'∘∙Hom 15 h) axes {m = 32} {n = 2}
    (fst Relative.cross) size exact
    (BinarySummand.cyclic (compGroupHom Relative.cross (π'∘∙Hom 15 h)) Relative.root
      (λ x → let k , e = πₙ'Sⁿ-gen-by-idfun 15 x in k , sym e)
      (JamesBinaryDescent.cross h))
