{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberCohomologyConnecting where

-- The actual additive suspension isomorphism converts the proved Puppe
-- sequence to the degree-shifted cofiber long exact sequence.  All
-- surjectivity and image witnesses remain propositionally truncated.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Basic
import HopfInvariantOne.Geometry.CofiberCohomologyPuppe as Puppe

private
  variable
    ℓ : Level

module Suspension (G : AbGroup ℓ) (d : ℕ) where

  private
    suspension-iso : (A : Pointed ℓ)
      → AbGroupIso (coHomRedGr (suc d) G (Susp∙ (typ A))) (coHomRedGr d G A)
    suspension-iso A = coHomRedℤ.suspMapIso {G = G} (pos d)

  up : {A : Pointed ℓ}
    → AbGroupHom (coHomRedGr d G A) (coHomRedGr (suc d) G (Susp∙ (typ A)))
  up {A} = GroupIso→GroupHom (invGroupIso (suspension-iso A))

  down : {A : Pointed ℓ}
    → AbGroupHom (coHomRedGr (suc d) G (Susp∙ (typ A))) (coHomRedGr d G A)
  down {A} = GroupIso→GroupHom (suspension-iso A)

  up-down : {A : Pointed ℓ} (x : coHomRed (suc d) G (Susp∙ (typ A)))
    → up .fst (down .fst x) ≡ x
  up-down {A} = Iso.ret (suspension-iso A .fst)

  down-up : {A : Pointed ℓ} (x : coHomRed d G A)
    → down .fst (up .fst x) ≡ x
  down-up {A} = Iso.sec (suspension-iso A .fst)

  up-injective : {A : Pointed ℓ} {x y : coHomRed d G A}
    → up .fst x ≡ up .fst y → x ≡ y
  up-injective {A} {x} {y} equal = sym (down-up x) ∙ cong (down .fst) equal ∙ down-up y

  up-natural : {A B : Pointed ℓ} (f : A →∙ B) (x : coHomRed d G B)
    → coHomFun∙ (suc d) (suspFun∙ (f .fst)) (up .fst x)
      ≡ up .fst (coHomFun∙ d f x)
  up-natural f = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc d))
      (funExt λ { north → refl ; south → refl ; (merid a i) → refl })))

  down-natural : {A B : Pointed ℓ} (f : A →∙ B)
    (x : coHomRed (suc d) G (Susp∙ (typ B)))
    → coHomFun∙ d f (down .fst x)
      ≡ down .fst (coHomFun∙ (suc d) (suspFun∙ (f .fst)) x)
  down-natural f x = up-injective
    (sym (up-natural f (down .fst x))
      ∙ cong (coHomFun∙ (suc d) (suspFun∙ (f .fst))) (up-down x)
      ∙ sym (up-down (coHomFun∙ (suc d) (suspFun∙ (f .fst)) x)))

module Sequence {A B : Pointed ℓ} (f : A →∙ B) (G : AbGroup ℓ) (d : ℕ) where
  module C = PointedArrow f
  module E = Basic.Exact f G d
  module E⁺ = Basic.Exact f G (suc d)
  module T = Puppe.CofiberTerm f G (suc d)
  module U = Puppe.SuspensionTerm f G (suc d)
  module S = Suspension G d

  connecting : AbGroupHom (coHomRedGr d G A) (coHomRedGr (suc d) G C.Cofiber)
  connecting = compGroupHom S.up T.connecting-pullback

  connecting-restriction-zero : (x : coHomRed d G B)
    → connecting .fst (E.restriction .fst x) ≡ 0ₕ∙ (suc d)
  connecting-restriction-zero x =
    cong (T.connecting-pullback .fst) (sym (S.up-natural f x))
    ∙ U.connecting-suspended-zero (S.up .fst x)

  kernel-connecting-image-restriction : (x : coHomRed d G A)
    → isInKer connecting x → isInIm E.restriction x
  kernel-connecting-image-restriction x in-kernel = PT.map
    (λ { (y , equal) → S.down .fst y ,
      S.down-natural f y ∙ cong (S.down .fst) equal ∙ S.down-up x })
    (U.kernel-connecting-image-suspended (S.up .fst x) in-kernel)

  image-restriction-kernel-connecting : (x : coHomRed d G A)
    → isInIm E.restriction x → isInKer connecting x
  image-restriction-kernel-connecting x = PT.rec (ST.squash₂ _ _)
    (λ { (y , equal) → sym (cong (connecting .fst) equal) ∙ connecting-restriction-zero y })

  quotient-connecting-zero : (x : coHomRed d G A)
    → E⁺.quotient-pullback .fst (connecting .fst x) ≡ 0ₕ∙ (suc d)
  quotient-connecting-zero x = T.quotient-connecting-zero (S.up .fst x)

  kernel-quotient-image-connecting : (x : coHomRed (suc d) G C.Cofiber)
    → isInKer E⁺.quotient-pullback x → isInIm connecting x
  kernel-quotient-image-connecting x in-kernel = PT.map
    (λ { (y , equal) → S.down .fst y ,
      cong (T.connecting-pullback .fst) (S.up-down y) ∙ equal })
    (T.kernel-quotient-image-connecting x in-kernel)

  image-connecting-kernel-quotient : (x : coHomRed (suc d) G C.Cofiber)
    → isInIm connecting x → isInKer E⁺.quotient-pullback x
  image-connecting-kernel-quotient x = PT.rec (ST.squash₂ _ _)
    (λ { (y , equal) → sym (cong (E⁺.quotient-pullback .fst) equal) ∙ quotient-connecting-zero y })

  connecting-injective-if-restriction-zero :
    ((x : coHomRed d G B) → E.restriction .fst x ≡ 0ₕ∙ d) → isInjective connecting
  connecting-injective-if-restriction-zero vanish x in-kernel = PT.rec (ST.squash₂ _ _)
    (λ { (y , equal) → sym equal ∙ vanish y })
    (kernel-connecting-image-restriction x in-kernel)

  connecting-injective-if-quotient-surjective : isSurjective E.quotient-pullback
    → isInjective connecting
  connecting-injective-if-quotient-surjective onto = connecting-injective-if-restriction-zero
    (E.surjective-quotient-zero-restriction onto)
