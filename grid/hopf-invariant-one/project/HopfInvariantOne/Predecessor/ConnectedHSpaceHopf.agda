{-# OPTIONS --safe --cubical #-}
-- Adapted from jstriam0137/synthetic-hopf-and-bs3
-- commit 76aa58c7d00c08356052c5f954afddee2de15074
-- original source: grid/core/cubical/agda/src/Hopf/Homotopy/ConnectedHSpaceHopf.agda
-- MIT license: see LICENSE in this directory; original notices retained.
-- Changes: namespace/import relocation.
-- Factored from Cubical.Homotopy.Hopf, upstream commit
-- c37782bb4e382dc41035e0970409a0c17b55e6ce, declarations through
-- IsoTotalSpaceJoin (before the first use of coherent associativity).
-- Copyright and permission notice retained below. No circle H-space,
-- coherent associativity, or coherence between unit homotopies is assumed.
{-
MIT License (with exceptions for individual files, see below)

Copyright (c) 2018 github.com/agda/cubical contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-------------------------------------

A couple of files were completely or partially copied from sources which use
different licenses. The files exempted from the MIT license are marked with
the SPDX identifier for their license. See https://spdx.org/licenses/ for a
list of SPDX identifiers.

Specifically, some files are licensed under the BSD-3-Clause license:

https://opensource.org/license/bsd-3-clause/
-}
module HopfInvariantOne.Predecessor.ConnectedHSpaceHopf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.HITs.PropositionalTruncation renaming (rec to pRec)
open import Cubical.HITs.Join
open import Cubical.Homotopy.HSpace using (HSpace)

open Iso

private
  retEq≡secEq : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B)
                  → (x : _) → secEq e (e .fst x) ≡ cong (e .fst) (retEq e x)
  retEq≡secEq {A = A} =
    EquivJ (λ B e → (x : _) → secEq e (e .fst x) ≡ cong (e .fst) (retEq e x))
           λ _ → refl

-- A stronger core than the HSpace interface: only the two separate unit
-- homotopies are used. In particular no equality between them is required.
module Unital {ℓ : Level} (A : Pointed ℓ)
  (mul : typ A → typ A → typ A)
  (left-unit : (x : typ A) → mul (pt A) x ≡ x)
  (right-unit : (x : typ A) → mul x (pt A) ≡ x)
  (conA : (x y : typ A) → ∥ x ≡ y ∥₁) where
  isEquiv-μ : (x : typ A) → isEquiv (λ z → (mul z x))
  isEquiv-μ x = pRec (isPropIsEquiv _)
                     (J (λ x _ → isEquiv (λ z → mul z x))
                       (subst isEquiv (funExt (λ z → sym (right-unit z)))
                                      (idIsEquiv (typ A))))
                     (conA (pt A) x)

  isEquiv-μ' : (x : typ A) → isEquiv (mul x)
  isEquiv-μ' x =
    pRec (isPropIsEquiv _)
          (J (λ x _ → isEquiv (mul x))
            (subst isEquiv (funExt (λ x → sym (left-unit x))) (idIsEquiv (typ A))))
          (conA (pt A) x)

  μ-eq : (x : typ A) → typ A ≃ typ A
  μ-eq x = (λ z → mul z x) , (isEquiv-μ x)

  μ-eq' : (x : typ A) → typ A ≃ typ A
  μ-eq' x = mul x , isEquiv-μ' x

  Hopf : Susp (typ A) → Type ℓ
  Hopf north = typ A
  Hopf south = typ A
  Hopf (merid a i₁) = ua (μ-eq a) i₁

  TotalSpaceHopfPush : Type _
  TotalSpaceHopfPush =
    Pushout {A = typ A × typ A} fst λ x → mul (fst x) (snd x)

  TotalSpaceHopfPush→TotalSpace :
    TotalSpaceHopfPush → Σ[ x ∈ Susp (typ A) ] Hopf x
  TotalSpaceHopfPush→TotalSpace (inl x) = north , x
  TotalSpaceHopfPush→TotalSpace (inr x) = south , x
  TotalSpaceHopfPush→TotalSpace (push (x , y) i₁) =
    merid y i₁ , ua-gluePt (μ-eq y) i₁ x

  joinIso₁ : Iso (TotalSpaceHopfPush) (join (typ A) (typ A))
  joinIso₁ = theIso
    where
    F : TotalSpaceHopfPush → join (typ A) (typ A)
    F (inl x) = inl x
    F (inr x) = inr x
    F (push (a , x) i) = push a (mul a x) i

    G : join (typ A) (typ A) → TotalSpaceHopfPush
    G (inl x) = inl x
    G (inr x) = inr x
    G (push a b i) =
      (push (a , invEq (μ-eq' a) b) ∙ cong inr (secEq (μ-eq' a) b)) i

    s : section F G
    s (inl x) = refl
    s (inr x) = refl
    s (push a b i) j =
      hcomp (λ k → λ { (i = i0) → inl a
                      ; (i = i1) → inr (secEq (μ-eq' a) b (j ∨ k))
                      ; (j = i0) → F (compPath-filler
                                       (push (a , invEq (μ-eq' a) b))
                                       (cong inr (secEq (μ-eq' a) b)) k i)
                      ; (j = i1) → push a b i})
        (hcomp (λ k → λ { (i = i0) → inl a
                      ; (i = i1) → inr (secEq (μ-eq' a) b (~ k ∨ j))
                      ; (j = i0) → push a (secEq (μ-eq' a) b (~ k)) i
                      ; (j = i1) → push a b i})
               (push a b i))

    r : retract F G
    r (inl x) = refl
    r (inr x) = refl
    r (push (x , y) i) j =
      hcomp (λ k → λ { (i = i0) → inl x
                      ; (i = i1) → inr (mul x y)
                      ; (j = i0) → (push (x , invEq (μ-eq' x) (mul x y))
                                  ∙ (λ i₁ → inr (retEq≡secEq (μ-eq' x) y (~ k) i₁))) i
                      ; (j = i1) → push (x , y) i})
         (hcomp (λ k → λ { (i = i0) → inl x
                      ; (i = i1) → inr (mul x (retEq (μ-eq' x) y k))
                      ; (j = i1) → push (x , retEq (μ-eq' x) y k) i})
                ((push (x , invEq (μ-eq' x) (mul x y))) i))

    theIso : Iso TotalSpaceHopfPush (join (typ A) (typ A))
    fun theIso = F
    inv theIso = G
    sec theIso = s
    ret theIso = r

  isEquivTotalSpaceHopfPush→TotalSpace :
    isEquiv TotalSpaceHopfPush→TotalSpace
  isEquivTotalSpaceHopfPush→TotalSpace =
    isoToIsEquiv theIso
    where
    inv' : _ → _
    inv' (north , y) = inl y
    inv' (south , y) = inr y
    inv' (merid a i , y) =
      hcomp (λ k → λ { (i = i0) → push (y , a) (~ k)
                      ; (i = i1) → inr y})
            (inr (ua-unglue (μ-eq a) i y))
      where

      pp : PathP (λ i → ua (μ-eq a) i → TotalSpaceHopfPush)
                 inl inr
      pp = ua→ {e = μ-eq a} {B = λ _ → TotalSpaceHopfPush} λ b → push (b , a)

    sect : (x : _) → TotalSpaceHopfPush→TotalSpace (inv' x) ≡ x
    sect (north , x) = refl
    sect (south , x) = refl
    sect (merid a i , y) j =
      hcomp (λ k → λ { (i = i0) → merid a (~ k ∧ ~ j)
                                  , ua-gluePt (μ-eq a) (~ k ∧ ~ j) y
                      ; (i = i1) → south , y
                      ; (j = i0) →
                        TotalSpaceHopfPush→TotalSpace
                         (hfill (λ k → λ { (i = i0) → push (y , a) (~ k)
                                          ; (i = i1) → inr y})
                                (inS (inr (ua-unglue (μ-eq a) i y)))
                                k)
                      ; (j = i1) → merid a i , y})
            ((merid a (i ∨ ~ j)) , lem (μ-eq a) i j y)
      where
      lem : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) →
                PathP (λ i → PathP (λ j → (y : ua e i) → ua e (i ∨ ~ j))
                 (λ y → ua-unglue e i y)
                 λ y → y)
                 (λ j y → ua-gluePt e (~ j) y)
                 refl
      lem {A = A} {B = B} =
        EquivJ (λ B e → PathP (λ i → PathP (λ j → (y : ua e i) → ua e (i ∨ ~ j))
          (λ y → ua-unglue e i y)
           λ y → y)
           (λ j y → ua-gluePt e (~ j) y)
           refl)
           λ i j a → ua-gluePt (idEquiv B) (i ∨ ~ j) (ua-unglue (idEquiv B) i a)

    retr : retract TotalSpaceHopfPush→TotalSpace inv'
    retr (inl x) = refl
    retr (inr x) = refl
    retr (push (x , y) i) j =
      hcomp (λ k → λ { (i = i0) → push (x , y) (~ k)
                      ; (i = i1) → inr (mul x y)
                      ; (j = i1) → push (x , y) (i ∨ ~ k)})
            (inr (mul x y))

    theIso : Iso TotalSpaceHopfPush (Σ (Susp (typ A)) Hopf)
    fun theIso = TotalSpaceHopfPush→TotalSpace
    inv theIso = inv'
    sec theIso = sect
    ret theIso = retr

  IsoTotalSpaceJoin : Iso (Σ[ x ∈ Susp (typ A) ] Hopf x) (join (typ A) (typ A))
  IsoTotalSpaceJoin =
    compIso (equivToIso (invEquiv (_ , isEquivTotalSpaceHopfPush→TotalSpace)))
            joinIso₁


  -- Stable public interface, including the actual clutching transport.
  family : Susp (typ A) → Type ℓ
  family = Hopf

  TotalSpace : Type ℓ
  TotalSpace = Σ (Susp (typ A)) family

  total-space-Iso : Iso TotalSpace (join (typ A) (typ A))
  total-space-Iso = IsoTotalSpaceJoin

  total-space-equiv : TotalSpace ≃ join (typ A) (typ A)
  total-space-equiv = isoToEquiv total-space-Iso

  meridian-transport : (a x : typ A) →
    subst family (merid a) x ≡ mul x a
  meridian-transport a x = uaβ (μ-eq a) x

  north-fiber : family north ≡ typ A
  north-fiber = refl

  south-fiber : family south ≡ typ A
  south-fiber = refl

  hopf-map : join (typ A) (typ A) → Susp (typ A)
  hopf-map = fst ∘ invEq total-space-equiv

  -- Homotopy fibers of the actual join-to-suspension map are the family.
  hopf-map-fiber : (b : Susp (typ A)) → fiber hopf-map b ≃ family b
  hopf-map-fiber b = compEquiv
    (Σ-cong-equiv-fst {B = λ z → fst z ≡ b} (invEquiv total-space-equiv))
    (invEquiv (fiberProjEquiv (Susp (typ A)) family b))

  north-homotopy-fiber : fiber hopf-map north ≃ typ A
  north-homotopy-fiber = hopf-map-fiber north

-- Requested H-space interface. The core above proves that the unit
-- coherence field of HSpace is not needed for this stage of the theorem.
module Hopf {ℓ : Level} {A : Pointed ℓ} (e : HSpace A)
  (conA : (x y : typ A) → ∥ x ≡ y ∥₁) where
  open Unital A (HSpace.μ e) (HSpace.μₗ e) (HSpace.μᵣ e) conA public
