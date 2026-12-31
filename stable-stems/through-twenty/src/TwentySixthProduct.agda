{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthProduct where

-- On S⁹, a class twice suspended from S⁷ is detected by its
-- stabilization. Apply this to η multiplied by the suspended
-- involution on S³. At the top the product is κη².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; -π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Range using (module Stem)
open import LowProducts using (η)
open import SuspensionComposition using (iterate; raise; module Post)
open import SuspensionThrough using (split)
open import ReadSuspensions using (on-map)
open import RhoEtaProduct using (by-eta)
open import KappaTowerFactor using (κ)
open import TwentyHalfProduct using (κη)
open import TwentySixthEntry using (x; marked)
open import SixteenLeftEta using (post; up; swap; rise)
open import SixteenNinthTrace using (invisible; kernel-test; reflects)
import SixteenEleven
import SixteenEtaInclusion
import IndexedSuspensions as I
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = GroupTheory (Stem.G 16 28)
  e = Stem.stabilize 16 28
  y = fst (iterate 17 2 10) x
  z = fst (π'∘∙Hom 22 (η 4)) (fst (iterate 17 2 5) x)

  abstract
    twice : isInKer by-eta κη
    twice = ST.elim {B = λ a → isInKer by-eta (fst TwentyHalfProduct.by-eta a)}
      (λ _ → ST.isSetPathImplicit) SixteenEtaInclusion.vanishes κ

    stable : isInKer rise (fst post y)
    stable = sym (A.invInv (fst rise (fst post y))) ∙ cong (-π' 61)
      (sym (swap y) ∙ cong (fst by-eta) (sym (I.Classes.unpack 60 45 _ _ (split 17 2 10 33 x))
        ∙ marked) ∙ twice) ∙ A.inv1g

    reflect : (u : π' 27 (S₊∙ 11)) → isInKer (iterate 26 10 35) u → u ≡ 1π' 27
    reflect u h = reflects u (sym (retEq (fst e) v) ∙ cong (invEq (fst e))
      (I.Classes.unpack 61 45 _ _ (I.through 16 0 28 v)
        ∙ sym (I.Classes.unpack 61 45 _ _ (split 26 10 7 28 u))
        ∙ h ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _)
      where
      v : fst (Stem.G 16 0)
      v = fst (iterate 26 10 7) u

    higher : isInKer SixteenNinthTrace.up (fst SixteenNinthTrace.E² z)
    higher = reflect (fst (iterate 22 6 4) z)
      (sym (I.Classes.unpack 61 45 _ _ (split 22 6 4 35 z))
        ∙ I.Classes.unpack 61 45 _ _ (split 22 6 5 34 z)
        ∙ cong (fst rise) (Post.natural 22 7 6 (η 4) 5 (fst (iterate 17 2 5) x))
        ∙ stable)

    zero : isInKer SixteenNinthTrace.E² z
    zero = kernel-test _ (invisible z) higher

abstract
  right : (g : S₊∙ 18 →∙ S₊∙ 3) → ∣ g ∣₂ ≡ x →
    ∣ η 6 ∘∙ raise 17 2 7 g ∣₂ ≡ 1π' 25
  right g p = cong (fst (π'∘∙Hom 24 (η 6))) (sym (on-map 17 2 7 g)
    ∙ cong (fst (iterate 17 2 7)) p)
    ∙ sym (Post.natural 22 7 6 (η 4) 2 (fst (iterate 17 2 5) x)) ∙ zero
