{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTenAttachment where

-- The remaining Whitehead column on S¹⁰ is twice E²(σζ).
-- Work in the image of E₉. The stable binary projection sees
-- the second axis and kills the midpoint of the first.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import EighteenNineBound using (X; B; E₉)
open import EighteenNineImage as Image using (a; b; large; chart; module D; first; second)
open import EighteenTenFibre using (E₁₀)
open import EighteenTenLine using (z)
open import EighteenTenDescent using (lifted; killed; order)
open import EighteenOrders using (nonzero)
open import EighteenSevenEta using (stable; detected)
open import EighteenNineAttachment using (twice)
open import NuStarPrimary using (module P)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import ThreeByThree using (Period)
import IndexedSuspensions as I
import EighteenOctonionicCharts as K
import ProductInvolution
open IsGroupHom

after = iterate 27 9 36
read = compGroupHom after P.binary

private
  h = compGroupHom (GroupEquiv→GroupHom chart) D.include
  module A = ProductInvolution.At 2 2 refl
  mul : fst B → fst B
  mul t = pos 2 ℤ[ B ]· t

  abstract
    mono : isInjective h
    mono x p = sym (retEq (fst chart) x)
      ∙ cong (invEq (fst chart)) (Σ≡Prop (λ _ → T.squash₁) p ∙ sym (pres1 (snd chart)))
      ∙ retEq (fst chart) _

    before : (x : fst X) → fst stable x ≡ fst read (fst E₉ x)
    before x = cong (fst P.binary) (I.Classes.unpack 63 45 (fst (iterate 26 8 37) x)
      (fst after (fst E₉ x)) (split 26 8 1 36 x))

    gone : isInKer read z
    gone = cong (fst P.binary) (I.Classes.unpack 63 45 (fst after z)
      (fst (iterate 28 10 35) (fst E₁₀ z)) (split 27 9 1 35 z)
      ∙ cong (fst (iterate 28 10 35)) killed ∙ pres1 (snd (iterate 28 10 35)))
      ∙ pres1 (snd P.binary)

    mid : isInKer read (mul (fst h A.a))
    mid = cong (fst read) (cong mul first ∙ sym (homPresℤ· E₉ K.z (pos 2)))
      ∙ sym (before _) ∙ twice

    live : ¬ isInKer read (fst h A.b)
    live p = detected (before K.v ∙ cong (fst read) (sym second) ∙ p)

  module Test = A.Along h mono read mid live (λ q → large (cong mul (sym first) ∙ q))
  v = invEq (fst chart) (z , lifted)

  abstract
    reads : fst h v ≡ z
    reads = cong fst (secEq (fst chart) (z , lifted))

abstract
  boundary : z ≡ pos 2 ℤ[ B ]· a
  boundary = sym reads ∙ Test.identify v (subst (Period 2 B) (sym reads) order)
    (cong (fst read) reads ∙ gone) (λ q → nonzero (sym reads ∙ q)) ∙ cong mul first

  suspends : isInKer E₁₀ (pos 2 ℤ[ B ]· a)
  suspends = cong (fst E₁₀) (sym boundary) ∙ killed
