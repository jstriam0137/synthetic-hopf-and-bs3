{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereFundamentalCross where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_; snotz; module PlusBis)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.HITs.Pushout.Base using (inr)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (⌣ₖ-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun∙; coHomRed; 0ₕ∙; subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw; gen-HⁿSⁿ-raw↦1; HⁿSⁿ-raw≃G; HⁿSⁿ-raw≃G-inv; HⁿSⁿ-raw≃G-inv-isInv)
import HopfInvariantOne.Geometry.ExternalSquareProduct as Product
import HopfInvariantOne.Serre.SphereCrossDetection as Detect
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul-zero-left; mul-zero-right)

open PlusBis

module Top (n : ℕ) where
  S = S₊∙ n
  gen = gen-HⁿSⁿ-raw ℤ/2Ring n
  generator = ST.∣ gen ∣₂
  raw = HⁿSⁿ-raw≃G ℤ/2 n
  coordinate : Iso (coHomRed n ℤ/2 S) (Fin 2)
  coordinate = compIso (ST.setTruncIso (equivToIso raw)) (ST.setTruncIdempotentIso (AbGroupStr.is-set (ℤ/2 .snd)))
  read = Iso.fun coordinate

  read-one : read generator ≡ fone
  read-one = gen-HⁿSⁿ-raw↦1 ℤ/2Ring n

  read-zero : read (0ₕ∙ n) ≡ fzero
  read-zero = sym (cong (raw .fst) raw-zero) ∙ HⁿSⁿ-raw≃G-inv-isInv ℤ/2Ring n fzero
    where
    raw-zero : HⁿSⁿ-raw≃G-inv ℤ/2Ring n fzero ≡ const∙ S (EM∙ ℤ/2 n)
    raw-zero = →∙Homogeneous≡ (isHomogeneousEM n) (funExt λ x →
      cong (subst (EM ℤ/2) (+'-comm n 0)) (⌣ₖ-0ₖ {G'' = ℤ/2Ring} n 0 (gen .fst x)) ∙ subst-EM-0ₖ (+'-comm n 0))

  nonzero : ¬ (generator ≡ 0ₕ∙ n)
  nonzero p = snotz (cong fst (sym read-one ∙ cong read p ∙ read-zero))

  nonzero→generator : (z : coHomRed n ℤ/2 S) → ¬ (z ≡ 0ₕ∙ n) → z ≡ generator
  nonzero→generator z nz = isoFunInjective coordinate _ _
    (one (read z) (λ p → nz (isoFunInjective coordinate _ _ (p ∙ sym read-zero))) ∙ sym read-one)
    where
    one : (b : Fin 2) → ¬ (b ≡ fzero) → b ≡ fone
    one = ℤ/2-elim (λ n → Empty.rec (n refl)) (λ _ → refl)

module At (p q : ℕ) where
  module P = Top p
  module Q = Top q
  module T = Top (p + q)
  module X = Product.At P.S Q.S
  module D = Detect.At p q (typ Q.S)
  cross = X.cross p q

  abstract
    fundamental-nonzero : ¬ (cross P.generator Q.generator ≡ 0ₕ∙ (p + q))
    fundamental-nonzero eq = Q.nonzero (PT.rec (ST.squash₂ _ _)
      (λ path → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM q) path))
      (Iso.fun ST.PathIdTrunc₀Iso (D.reflects-zero ST.∣ Q.gen .fst ∣₂ (cong restrict eq))))
      where
      restrict : coHomRed (p + q) ℤ/2 (P.S ⋀∙ Q.S) → coHom (p + q) ℤ/2 D.X
      restrict = ST.map λ f z → f .fst (inr z)

  zero-left : (b : coHomRed q ℤ/2 Q.S) → cross (0ₕ∙ p) b ≡ 0ₕ∙ (p + q)
  zero-left = ST.elim (λ _ → ST.isSetPathImplicit) (λ b → cong ST.∣_∣₂
    (⋀→∙Homogeneous≡ (isHomogeneousEM (p + q)) λ s t → mul-zero-left p q (b .fst t)))

  zero-right : (a : coHomRed p ℤ/2 P.S) → cross a (0ₕ∙ q) ≡ 0ₕ∙ (p + q)
  zero-right = ST.elim (λ _ → ST.isSetPathImplicit) (λ a → cong ST.∣_∣₂
    (⋀→∙Homogeneous≡ (isHomogeneousEM (p + q)) λ s t → mul-zero-right p q (a .fst s)))
