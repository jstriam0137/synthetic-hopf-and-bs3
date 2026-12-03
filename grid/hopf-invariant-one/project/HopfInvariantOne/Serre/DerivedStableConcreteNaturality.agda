{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.DerivedStableConcreteNaturality where

-- Concrete image and homology maps on the actual derived triangles,
-- including the connective lift determined only by a truncated preimage.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
open import HopfInvariantOne.Serre.StableCoupleNaturality using (Morphism; module Laws)
import HopfInvariantOne.Serre.DerivedStableExactCouple as Derived
import HopfInvariantOne.Comparison.Homology as H

module Construction {r : ℕ} {ℓ} {C D : Couple r ℓ} (f : Morphism C D) where
  private
    module S = Couple C
    module T = Couple D
    module M = Morphism f
    module Law = Laws f
  module A = Derived.Construction C
  module B = Derived.Construction D

  image : ∀ N q t → AbGroupHom (A.Images.group N t q) (B.Images.group N t q)
  image N q t .fst x = M.absolute N q t .fst (x .fst) , PT.map
    (λ (a , p) → M.absolute N (suc q) t .fst a , sym (M.step-square N q t a) ∙ cong (M.absolute N q t .fst) p) (x .snd)
  image N q t .snd = makeIsGroupHom λ x y → B.Images.I.image≡ N t q (IsGroupHom.pres· (M.absolute N q t .snd) _ _)

  absolute : ∀ N q t → AbGroupHom (A.Absolute N q t) (B.Absolute N q t)
  absolute N q t = image (suc N) q (suc t)

  step-square : ∀ N q t x → absolute N q t .fst (A.step N q t .fst x)
    ≡ B.step N q t .fst (absolute N (suc q) t .fst x)
  step-square N q t x = B.Images.I.image≡ (suc N) (suc t) q (M.step-square (suc N) q (suc t) (x .fst))

  module Triangle (N q t : ℕ) where
    module U = A.T N q t
    module V = B.T N q t

    kernel : AbGroupHom U.Kernel V.Kernel
    kernel .fst x = M.absolute (suc N) (suc q) (suc t) .fst (x .fst) ,
      (sym (M.step-square (suc N) q (suc t) (x .fst))
        ∙ cong (M.absolute (suc N) q (suc t) .fst) (x .snd)
        ∙ IsGroupHom.pres1 (M.absolute (suc N) q (suc t) .snd))
    kernel .snd = makeIsGroupHom λ x y → kerGroup≡ (T.step (suc N) q (suc t))
      (IsGroupHom.pres· (M.absolute (suc N) (suc q) (suc t) .snd) _ _)

    chain : H.ChainMap U.complex V.complex
    chain .H.ChainMap.onIncoming = kernel
    chain .H.ChainMap.onMiddle = M.layer (suc N) (suc q) (suc t)
    chain .H.ChainMap.onOutgoing = M.layer (suc (suc N)) (advance r (suc q)) (suc t)
    chain .H.ChainMap.incoming-square x = M.connecting-square (suc N) (suc q) (suc t) (x .fst)
    chain .H.ChainMap.outgoing-square = Law.differential-square (suc N) (suc q) (suc t)

    module Map = H.Induced chain

  layer : ∀ N q t → AbGroupHom (A.Layer N q t) (B.Layer N q t)
  layer = Triangle.Map.onHomologyHom

  connecting-square : ∀ N q t x → layer N q t .fst (A.connecting N q t .fst x)
    ≡ B.connecting N q t .fst (absolute N q t .fst x)
  connecting-square N q t x = PT.rec (B.T.H.Hg.is-set N q t _ _)
    (λ (a , p) → cong (layer N q t .fst) (A.T.derived-layer-compute N q t x a p)
      ∙ cong (B.T.H.class N q t) (B.T.H.cycle≡ N q t (M.connecting-square (suc N) (suc q) (suc t) a))
      ∙ sym (B.T.derived-layer-compute N q t (absolute N q t .fst x) (M.absolute (suc N) (suc q) (suc t) .fst a)
        (sym (M.step-square (suc N) q (suc t) a) ∙ cong (M.absolute (suc N) q (suc t) .fst) p))) (x .snd)

  boundary-square : ∀ N q t x →
    image (suc (suc N)) (advance r (suc q)) (suc t) .fst (A.T.derived-boundary N q t .fst x)
    ≡ B.T.derived-boundary N q t .fst (layer N q t .fst x)
  boundary-square N q t = SQ.elimProp (λ _ → B.T.Rg.is-set N q t _ _)
    (λ z → B.T.R.image≡ N q t (M.inclusion-square (suc N) (suc q) (suc t) (z .fst)))
