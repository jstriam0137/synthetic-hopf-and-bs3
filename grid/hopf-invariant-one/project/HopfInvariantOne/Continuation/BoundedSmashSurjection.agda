{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BoundedSmashSurjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_; splitℕ-≤; ≤-+ˡ; suc-≤-suc; ≤SumRight)
import Cubical.Data.Sum.Base as Sum
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinData.FinSet using (isFinSetFinData)
open import Cubical.Data.FinSet.FiniteChoice using (choice)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isSurjective)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; _-ₖ_; -0ₖ; rUnitₖ; rCancelₖ)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Evaluation
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Columns
import HopfInvariantOne.Geometry.SmashKunnethFromBoundedBasis as Basis
open import HopfInvariantOne.Geometry.CoefficientTrivialization using (module MapsToTruncated)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
import HopfInvariantOne.Continuation.FiniteEMSumDifference as Difference
import HopfInvariantOne.Continuation.SmashProductExtension as Extension

module At {X X′ Y Y′ : Pointed₀} (a : X →∙ X′) (b : Y →∙ Y′)
  (lo lowY width : ℕ) (connX : isConnected (2 + lo) (typ X))
  (connY : isConnected (suc lowY) (typ Y)) where
  private
    d = lo + suc width
    K = EM∙ ℤ/2 d
    sub = _-ₖ_ {G = ℤ/2} {n = d}
    restriction = coHomHom∙ {G = ℤ/2} d (a ⋀→∙ b)
  LeftOnto = (p : ℕ) → p + lowY ≤ d → isSurjective (coHomHom∙ {G = ℤ/2} p a)
  RightOnto = (q : ℕ) → q ≤ width → isSurjective (coHomHom∙ {G = ℤ/2} q b)
  module With (left : LeftOnto) (right : RightOnto) (basis : Columns.Columns (typ Y) width) where
    private
      module D = Columns.Columns basis using (left; right; count; degree; representatives; normalized)
      module B = Basis.At X Y lo width connX basis using (comparison; rows)
      module S = Basis.At.S X Y lo width connX basis using (left; grade)
      module A = Basis.At.A X Y lo width connX basis using (Model)
      module R = Basis.At.A.From X Y lo width connX basis D.normalized B.rows
        using (realizes; on-product; on-representative)
      I₀ = F.Fin D.count
      p = S.left lo
      q = D.right
      mult : (i : I₀) → EM ℤ/2 (p i) → EM ℤ/2 (q i) → typ K
      mult i x y = subst (EM ℤ/2) (S.grade lo i) (Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = p i} {m = q i} x y)
      module Model (t : A.Model) where
        xval : (i : I₀) → typ X → EM ℤ/2 (p i)
        xval i x = t .fst .fst x i
        yval = D.representatives
        term : (i : I₀) → typ X → typ Y → typ K
        term i x y = mult i (xval i x) (yval i y)
        Cell : I₀ → Type₀
        Cell i = Σ[ h ∈ (typ X′ → typ Y′ → typ K) ] ((x : typ X) (y : typ Y) →
          h (a .fst x) (b .fst y) ≡ sub (term i x y) (term i x (pt Y)))
        high : (i : I₀) → lowY ≤ q i → PT.∥ Cell i ∥₁
        high i large = PT.rec2 PT.squash₁ build (L.lift (left (p i) lp)) (M.lift (right (q i) rq))
          where
          module L = Extension.At.Along (p i) a (xval i) using (Lift; lift)
          module M = Extension.At.Along (q i) b (yval i) using (Lift; lift)
          lp : p i + lowY ≤ d
          lp = subst (p i + lowY ≤_) (sym (PlusBis.+'≡+ (p i) (q i)) ∙ S.grade lo i)
            (≤-+ˡ {k = p i} large)
          rq : q i ≤ width
          rq = subst (q i ≤_) (sym (PlusBis.+'≡+ (D.left i) (q i)) ∙ D.degree i) ≤SumRight
          build : L.Lift → M.Lift → PT.∥ Cell i ∥₁
          build (f , e) (g , j) = PT.∣ h , (λ x y → cong₂ sub
            (cong₂ (mult i) (e x) (j y)) (cong₂ (mult i) (e x) (j (pt Y)))) ∣₁
            where
            h : typ X′ → typ Y′ → typ K
            h x′ y′ = sub (mult i (f x′) (g y′)) (mult i (f x′) (g (b .fst (pt Y))))

        -- A constant right column drops out when its value at the
        -- basepoint is subtracted. Its left coefficient need not lift.
        low : (i : I₀) → suc (q i) ≤ lowY → Cell i
        low i small = (λ _ _ → pt K) , λ x y → sym (rCancelₖ d (term i x (pt Y)))
          ∙ cong (λ z → sub (mult i (xval i x) z) (term i x (pt Y))) (sym (N.homotopy y))
          where
          Z = EM ℤ/2 (q i) , yval i (pt Y)
          module N = MapsToTruncated.Nullhomotopy (suc (q i)) Y
            (connected-type-≤ (2 + q i) (suc lowY) (suc-≤-suc small) connY) Z
            (hLevelEM ℤ/2 (q i)) (yval i , refl) using (homotopy)
        cell : (i : I₀) → PT.∥ Cell i ∥₁
        cell i = Sum.rec (high i) (λ small → PT.∣ low i small ∣₁) (splitℕ-≤ lowY (q i))

        module Assemble (cells : (i : I₀) → Cell i) where
          u = R.realizes t
          total : typ X′ → typ Y′ → typ K
          total x′ = Evaluation.Sum.total (typ Y′) ℤ/2 d D.count (λ i → cells i .fst x′)
          agrees : (x : typ X) (y : typ Y) → total (a .fst x) (b .fst y) ≡ u .fst (inr (x , y))
          agrees x y = Difference.At.difference d y (pt Y) (b .fst y) D.count
            (λ i → term i x) (λ i → cells i .fst (a .fst x)) (λ i → cells i .snd x y)
            ∙ cong₂ sub (sym (R.on-product t x y))
              (sym (R.on-product t x (pt Y)) ∙ cong (u .fst) (sym (push (inl x))) ∙ u .snd)
            ∙ cong (_+ₖ_ {G = ℤ/2} {n = d} (u .fst (inr (x , y)))) (-0ₖ d) ∙ rUnitₖ d _
          module E = Extension.At.Product d a b u total agrees using (extension; restricts)
          hit : isInIm restriction ST.∣ u ∣₂
          hit = PT.∣ ST.∣ E.extension ∣₂ , cong ST.∣_∣₂ E.restricts ∣₁
        all-cells : PT.∥ ((i : I₀) → Cell i) ∥₁
        all-cells = choice (I₀ , isFinSetFinData) Cell cell
        representative : isInIm restriction ST.∣ R.realizes t ∣₂
        representative = PT.rec {A = ((i : I₀) → Cell i)}
          {P = isInIm restriction ST.∣ R.realizes t ∣₂}
          PT.squash₁ (λ cells → Assemble.hit cells) all-cells
        hit : isInIm restriction (B.comparison .fst ST.∣ t ∣₂)
        hit = subst (isInIm restriction) (sym (R.on-representative t)) representative
    abstract
      onto : isSurjective restriction
      onto u = subst (isInIm restriction) (secEq B.comparison u)
        (ST.elim {B = λ v → isInIm restriction (B.comparison .fst v)}
          (λ _ → isProp→isSet PT.squash₁) Model.hit (invEq B.comparison u))

  abstract
    onto : LeftOnto → RightOnto → PT.∥ Columns.Columns (typ Y) width ∥₁ → isSurjective restriction
    onto left right bases x = PT.rec PT.squash₁ (λ basis → With.onto left right basis x) bases
