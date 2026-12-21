{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaGeometry where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (pullback)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LayerWords using (module A)
open import OperationSpan using (K; u; tested; module Data; module Span)
open import KappaResolution
open IsGroupHom

open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Foundations.Isomorphism using (Iso)
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import KappaAxes
open import KappaPrimarySpan using (fund; primary)
import KappaPrimarySpan as Spans
import KappaTopColumns as Columns
open import KappaFirstLayer
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import FourCell

-- A map on Y with the prescribed restriction would realize the
-- doubled composite on Cη. Compare it with the original composite
-- through the two successive cofiber squares.
import KappaLowerTest as Low
import KappaUpperTest as High
import KappaAugmented as Aug
import KappaSigmaMoore as SM
import DoubleRelative as Double
import KappaRelative as Rel
open import Cubical.Foundations.HLevels using (isPropΠ)

module Test (η : S₊∙ 19 →∙ S₊∙ 18) (V : S₊∙ 23 →∙ PointedArrow.Cofiber η) (h : S₊∙ 26 →∙ S₊∙ 23)
  {i : 2 ≤ 18} {j : 4 ≤ 20} {k : 4 ≤ 24}
  (first : Witness (PointedArrow.Cofiber η) 18 2 i)
  (second : Witness (PointedArrow.Cofiber (connecting∙ (fst η) ∘∙ V)) 20 4 j)
  (third : Witness (PointedArrow.Cofiber (suspMap 25 h)) 24 4 k)
  {Y : Pointed₀} (req : Aug.Required Y) (v : Y →∙ S₊∙ 18) (b : S₊∙ 26 →∙ Y)
  (p : PointedArrow.quotient η ∘∙ (v ∘∙ b) ≡ (V ∘∙ h) ∘∙ Double.two) where
  module L = Low.At η V h first second third
  w = V ∘∙ h
  module D = Double.At w
  private off = Sphere.Initial.other-degree 25
  module With (m : SM.M →∙ S₊∙ 18) (eq : m ∘∙ SM.j ≡ SM.square) where
    module H₀ = High.At η req v m eq
    module U = H₀.Q
    α = U.left b (w ∘∙ Double.two) p

    module For (x : U.X →∙ K 18) (nz : ¬ (coHomFun∙ 18 U.base ST.∣ x ∣₂ ≡ 0ₕ∙ 18))
      (d₂ : ¬ (SqRed⁺ 18 2 ST.∣ x ∣₂ ≡ 0ₕ∙ 20)) where
      private
        z : H 18 U.Cη
        z = coHomFun∙ 18 U.j ST.∣ x ∣₂
        abstract
          mark : ¬ (z ≡ 0ₕ∙ 18)
          mark e = nz (sym (F.compose 18 U.i U.j ST.∣ x ∣₂) ∙ cong (coHomFun∙ 18 U.i) e
            ∙ pres1 (snd (coHomHom∙ 18 U.i)))
          common : (u₀ : D.W.Cofiber →∙ K 18) → coHomFun∙ 18 D.W.quotient ST.∣ u₀ ∣₂ ≡ z →
            ST.∣ u₀ ∘∙ D.a ∣₂ ≡ ST.∣ x ∘∙ α ∣₂
          common u₀ e = isInjective→isMono (coHomHom∙ {G = ℤ/2} 18 D.W₂.quotient)
            (FourCell.At.restrict-inj (w ∘∙ Double.two) 17 (off 16 (<→≢ (8 , refl))))
            {ST.∣ u₀ ∘∙ D.a ∣₂} {ST.∣ x ∘∙ α ∣₂}
            (F.compose 18 D.W₂.quotient D.a ST.∣ u₀ ∣₂
             ∙ F.homotopy 18 (D.a ∘∙ D.W₂.quotient) D.W.quotient (λ _ → refl) ST.∣ u₀ ∣₂
             ∙ e ∙ sym (F.homotopy 18 (α ∘∙ D.W₂.quotient) U.j (λ _ → refl) ST.∣ x ∣₂)
             ∙ sym (F.compose 18 D.W₂.quotient α ST.∣ x ∣₂))
      abstract
        impossible : ⊥
        impossible = PT.rec isProp⊥ (λ { (u₀ , e) →
          Rel.At.impossible w x (H₀.ladder x nz d₂) u₀ α (common u₀ e)
            (L.Read.live u₀ (λ q → mark (sym e ∙ q))) })
          (Low.Attach.extend 25 w (off 17 (<→≢ (7 , refl))) z)

    abstract
      impossible : ⊥
      impossible = PT.rec isProp⊥ (λ { (u₀ , nz , t) → read u₀ nz t }) (H₀.C.exists first)
        where
        read : (a : H 18 U.X) → ¬ (coHomFun∙ 18 U.base a ≡ 0ₕ∙ 18) →
          ¬ (SqRed⁺ 18 2 a ≡ 0ₕ∙ 20) → ⊥
        read = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → isProp⊥)) For.impossible

  abstract
    impossible : ⊥
    impossible = PT.rec isProp⊥ (λ { (m , eq) → With.impossible m eq }) SM.extends
