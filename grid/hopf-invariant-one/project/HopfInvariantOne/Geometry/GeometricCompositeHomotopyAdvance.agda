{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricCompositeHomotopyAdvance where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤; pred-≤-pred; suc-≤-suc)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.GeometricHomotopyExtensionRows as Rows
import HopfInvariantOne.Geometry.FiniteAdamsAdditiveCycleSplitting as Exact
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Complex
import HopfInvariantOne.Geometry.ReducedModTwoExponent as Two

module Window (base w : ℕ) (room : w ≤ base) where
  module R = Rows.Window base w room using (module T; module O; module Layer; module Pair)
  module At {h : ℕ} {X : Pointed₀} (t : R.T.Tower (3 + h) X) where
    module P = R.Pair {h = suc h} {X = X} t using (d; module First; module Next)
    module Q = R.Pair {h = h} (t .snd) using (d; Values; module From; module Next)
    private
      module E (r : ℕ) (b : r ≤ w) = Exact.Window.Triple base w room {h = h} {X = X} t r b using (Splitting; choose)
      module O = R.O using (Map; module Map; module Row; then; sum)
    Choices = (r : ℕ) (b : r ≤ w) → E.Splitting r b
    choose : PT.∥ Choices ∥₁
    choose = PT.map assemble (finite-choice K pick)
      where
      bound : (j : Fin (suc w)) → j .fst ≤ w
      bound j = pred-≤-pred (<ᵗ→< {n = j .fst} {m = suc w} (j .snd))
      K = λ (j : Fin (suc w)) → E.Splitting (j .fst) (bound j)
      pick : (j : Fin (suc w)) → PT.∥ K j ∥₁
      pick j = E.choose (j .fst) (bound j)
      assemble : ((j : Fin (suc w)) → K j) → Choices
      assemble fun r b = subst (E.Splitting r) (isProp≤ (bound j) b) (fun j)
        where j = r , <→<ᵗ {n = r} {m = suc w} (suc-≤-suc b)
    module From (κ : Choices) (c₁ : O.Map P.Next.row P.Next.row) (c₀ : O.Map P.First.row P.First.row)
      (H₀ : O.Map P.First.row P.Next.row)
      (chain : ∀ r b x → O.Map.at P.d r b .fst (O.Map.at c₁ r b .fst x) ≡ O.Map.at c₀ r b .fst (O.Map.at P.d r b .fst x))
      (prior : ∀ r b x → let z = O.Map.at P.d r b .fst x in O.Map.at P.d r b .fst (O.Map.at H₀ r b .fst z) ≡ O.Map.at c₀ r b .fst z) where
      private
        module L = P.Next.A.L using (L; a; offset; within)
        module Co = P.Next.A.Coordinate using (coordinate)
        module Low (r : ℕ) = AbGroupStr (O.Row.Gr P.First.row r .snd)
        module Mid (r : ℕ) = AbGroupStr (O.Row.Gr P.Next.row r .snd)
        defect = O.sum c₁ (O.then P.d H₀)
      closed : (r : ℕ) (b : r ≤ w) (x : O.Row.Gr P.Next.row r .fst) →
        O.Map.at P.d r b .fst (O.Map.at defect r b .fst x) ≡ Low.0g r
      closed r b x = IsGroupHom.pres· (O.Map.at P.d r b .snd) _ _
        ∙ cong₂ (Low._+_ r) (chain r b x) (prior r b x) ∙ Two.doubles (P.First.A.L.a + r) P.First.Z _
      values : Q.Values
      values j = κ r b .fst .fst (O.Map.at defect r b .fst x , closed r b x)
        where
        r = L.offset j
        b = L.within j
        x = Co.coordinate j
      H₁ : O.Map P.Next.row Q.Next.row
      H₁ = Q.From.Hₛ values
      private
        module Test = R.Layer.Compare (t .snd .fst) P.Next.row (O.then H₁ Q.d) defect using (all)
        axis : (j : Fin (EMCoordinates.count L.L)) → let r = L.offset j ; b = L.within j ; x = Co.coordinate j in
          O.Map.at Q.d r b .fst (O.Map.at H₁ r b .fst x) ≡ O.Map.at defect r b .fst x
        axis j = cong (O.Map.at Q.d r b .fst) (Q.From.bare values j) ∙ κ r b .snd (O.Map.at defect r b .fst x , closed r b x)
          where
          r = L.offset j
          b = L.within j
          x = Co.coordinate j
      boundary : (r : ℕ) (b : r ≤ w) (x : O.Row.Gr P.Next.row r .fst) →
        O.Map.at Q.d r b .fst (O.Map.at H₁ r b .fst x) ≡ O.Map.at defect r b .fst x
      boundary r b = Test.all r b axis
      identity : (r : ℕ) (b : r ≤ w) (x : O.Row.Gr P.Next.row r .fst) →
        Mid._+_ r (O.Map.at Q.d r b .fst (O.Map.at H₁ r b .fst x)) (O.Map.at H₀ r b .fst (O.Map.at P.d r b .fst x))
        ≡ O.Map.at c₁ r b .fst x
      identity r b x = cong (λ y → Mid._+_ r y z) (boundary r b x) ∙ sym (Mid.+Assoc r y z z)
        ∙ cong (Mid._+_ r y) (Two.doubles (L.a + r) P.Next.Z z) ∙ Mid.+IdR r y
        where
        y = O.Map.at c₁ r b .fst x
        z = O.Map.at H₀ r b .fst (O.Map.at P.d r b .fst x)

      on-boundaries : (r : ℕ) (b : r ≤ w) (y : O.Row.Gr Q.Next.row r .fst) → let x = O.Map.at Q.d r b .fst y in
        O.Map.at Q.d r b .fst (O.Map.at H₁ r b .fst x) ≡ O.Map.at c₁ r b .fst x
      on-boundaries r b y = boundary r b x ∙ cong (Mid._+_ r (O.Map.at c₁ r b .fst x))
        (cong (O.Map.at H₀ r b .fst) (C.differential-square-zero y) ∙ IsGroupHom.pres1 (O.Map.at H₀ r b .snd))
        ∙ Mid.+IdR r _
        where
        x = O.Map.at Q.d r b .fst y
        module C = Complex.Window.Triple.In base w room {h = h} {X = X} t r b using (differential-square-zero)
