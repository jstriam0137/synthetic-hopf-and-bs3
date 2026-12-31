{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsAugmentation where

-- The augmentation for the finite resolution at S³². Internal degree
-- 22 is the last one required for surjectivity through stem 14.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; inj-m+; snotz)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
open import FiniteTowerSpaces using (sphere)
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsStage
open import AdamsTerms using (H; module At)
open import AdamsProfiles
open import AdamsResolutionLow using (h0) renaming (module C0 to Check)
import AdamsAdvance as Advance
import BinaryLine as Line
open IsGroupHom

module TwoValues (d : ℕ) where
  module S = Sphere.Top d
  abstract
    cases : (x : coHomRed d ℤ/2 S.S) → (x ≡ 0ₕ∙ d) ⊎ (x ≡ S.generator)
    cases x = classify (S.read x) refl
      where
      classify : (z : Fin 2) → S.read x ≡ z → (x ≡ 0ₕ∙ d) ⊎ (x ≡ S.generator)
      classify = ℤ/2-elim (λ p → inl (isoFunInjective S.coordinate _ _ (p ∙ sym S.read-zero)))
        (λ p → inr (isoFunInjective S.coordinate _ _ (p ∙ sym S.read-one)))

module Origin where
  X = S₊∙ 32
  module S = Sphere.Top 32
  o : Spots P0 31 X
  o (zero , _) = S.gen

  module B = State P0 31 X o
  module E = B.E
  module F = B.From P0 R0
  module C = Advance.Certificate 22 P0 P0 P1 R0 R1 Check.start h0

  private
    x = E.fundamental 0
    module L = Line.ByGenerators (E.strand 0) x

    sent : fst (B.read 0) x ≡ S.generator
    sent = cong (fst (B.read 0)) (E.reads fzero)
      ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 32) refl)

    bottom : (t : Key) → Basic P0 0 t → L.L.Span (E.term 0 t)
    bottom (zero # []) h = T.∣ inr (At.retract E.L 31 x) ∣₁
    bottom (zero # (a ∷ w)) ((_ , p) , s , _) = Empty.rec
      (¬-<-zero (subst (0 <_) p (<≤-trans s ≤SumLeft)))
    bottom (suc i # w) ((r , _) , _) = Empty.rec (¬-<-zero (pred-≤-pred r))

    top : isSurjective (B.read 0)
    top z = choose-value (TwoValues.cases 32 z)
      where
      choose-value : (z ≡ 0ₕ∙ 32) ⊎ (z ≡ S.generator) →
        Cubical.Algebra.Group.Morphisms.isInIm (B.read 0) z
      choose-value (inl p) = T.∣ 0ₕ∙ _ , pres1 (snd (B.read 0)) ∙ sym p ∣₁
      choose-value (inr p) = T.∣ x , sent ∙ sym p ∣₁

    other : (u : ℕ) (z : coHomRed (32 + suc u) ℤ/2 X) → z ≡ 0ₕ∙ _
    other u = Initial.Initial.other-degree 31 (31 + suc u) (λ p → snotz (inj-m+ {m = 32} p))

    full : (u : ℕ) → u ≤ 22 → isSurjective (B.read u)
    full zero _ = top
    full (suc u) _ z = T.∣ 0ₕ∙ _ , pres1 (snd (B.read (suc u))) ∙ sym (other u z) ∣₁

  abstract
    ready : B.Ready 22
    ready = sphereConnected 32 , sphere 32 , full ,
      L.L.mono (B.read 0) (L.spans (E.AtDegree.InRange.generate zero (30 , refl)) bottom)
        (λ p → S.nonzero (sym sent ∙ p))

    presented : F.Presented 22
    presented zero p h = Empty.rec (¬-<-zero p)
    presented (suc u) p h = trivGroupHom , (λ { (i # w) a → refl }) ,
      λ z → (λ _ → refl) , λ _ → other u _

    positive : C.Complete
    positive u p h (suc i # []) ((v , e) , a) = Empty.rec (¬-<-zero (pred-≤-pred v))
    positive u p h (zero # []) ((v , e) , a) = Empty.rec (¬-<-zero
      (subst (0 <_) (sym e) (≤-trans p ≤-refl)))
    positive u p h (i # (j ∷ w)) a =
      covers P0 22 Check.positive (holds Check.contract) u h (i # (j ∷ w)) a
