{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaLowerTest where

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
open import KappaResolution hiding (r)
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

-- Reading the tenth relation on C(Vν). The only surviving term
-- on the comparison cone is Sq⁴ of the lifted Sq⁴Sq².
import KappaConeComparison as Cone
open import Cubical.Foundations.HLevels using (isPropΠ)

module Attach {B : Pointed₀} (n : ℕ) (g : S₊∙ (suc n) →∙ B) where
  module C = PointedArrow g
  abstract
    extend : Gap (S₊∙ (suc n)) 18 → (v : H 18 B) →
      PT.∥ Σ[ x ∈ (C.Cofiber →∙ K 18) ] coHomFun∙ 18 C.quotient ST.∣ x ∣₂ ≡ v ∥₁
    extend off v = PT.rec PT.squash₁ (λ { (z , p) → represent z p })
      (Exact.Exact.kernel-to-image g ℤ/2 18 v (off _))
      where
      represent : (z : H 18 C.Cofiber) → coHomFun∙ 18 C.quotient z ≡ v →
        PT.∥ Σ[ x ∈ (C.Cofiber →∙ K 18) ] coHomFun∙ 18 C.quotient ST.∣ x ∣₂ ≡ v ∥₁
      represent = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁)) λ x p → PT.∣ x , p ∣₁

module At (η : S₊∙ 19 →∙ S₊∙ 18) (V : S₊∙ 23 →∙ PointedArrow.Cofiber η) (h : S₊∙ 26 →∙ S₊∙ 23)
  {i : 2 ≤ 18} {j : 4 ≤ 20} {k : 4 ≤ 24}
  (first : Witness (PointedArrow.Cofiber η) 18 2 i)
  (second : Witness (PointedArrow.Cofiber (connecting∙ (fst η) ∘∙ V)) 20 4 j)
  (third : Witness (PointedArrow.Cofiber (suspMap 25 h)) 24 4 k) where
  module C = Cone.Lower.At η
  module Test = C.Lift V first second
  module Q = Cone.Compare V h
  w = V ∘∙ h
  module D = PointedArrow w
  module T = PointedArrow V
  module J = PointedArrow Q.a
  private off = Sphere.Initial.other-degree
  abstract
    early : Early D.Cofiber
    early .Early.g₁₉ = FourCell.At.gap w 18 (off 25 17 (<→≢ (7 , refl))) C.nineteen
    early .Early.g₂₁ = FourCell.At.gap w 20 (off 25 19 (<→≢ (5 , refl))) (C.high 21 (0 , refl))
    early .Early.g₂₂ = FourCell.At.gap w 21 (off 25 20 (<→≢ (4 , refl))) (C.high 22 (1 , refl))
    early .Early.g₂₃ = FourCell.At.gap w 22 (off 25 21 (<→≢ (3 , refl))) (C.high 23 (2 , refl))
    early .Early.g₂₄ = FourCell.At.gap w 23 (off 25 22 (<→≢ (2 , refl))) (C.high 24 (3 , refl))
    early .Early.g₂₅ = FourCell.At.gap w 24 (off 25 23 (<→≢ (1 , refl))) (C.high 25 (4 , refl))
    early .Early.g₂₆ = FourCell.At.gap w 25 (off 25 24 (<→≢ (0 , refl))) (C.high 26 (5 , refl))

  module Read (x : D.Cofiber →∙ K 18) (nz : ¬ (coHomFun∙ 18 D.quotient ST.∣ x ∣₂ ≡ 0ₕ∙ 18))
    (l : Initial.Choice x) where
    module L = Initial.At x l
    private
      module Compare (y : T.Cofiber →∙ K 18)
        (eq : coHomFun∙ 18 T.quotient ST.∣ y ∣₂ ≡ coHomFun∙ 18 D.quotient ST.∣ x ∣₂)
        (p : (v : typ D.Cofiber) → fst y (fst Q.a v) ≡ fst x v) where
        module B = Square.At Q.a x (idfun∙ D.Cofiber) y p
        f : E.Generators (CohomologySquares J.Cofiber)
        f i = coHomFun∙ (e i) B.map (L.z i)
        abstract
          below : ¬ (coHomFun∙ 24 J.quotient (f (3 , tt)) ≡ 0ₕ∙ 24)
          below q = Test.detects ST.∣ y ∣₂ (λ z → nz (sym eq ∙ cong (coHomFun∙ 18 T.quotient) z
              ∙ pres1 (snd (coHomHom∙ 18 T.quotient)))) (sym restrict ∙ q)
            where
            module M = F 24
            a : H 24 (Initial.Z x)
            a = L.z (3 , tt)
            r : K 18 →∙ Initial.Z x
            r = Initial.j x
            restrict : coHomFun∙ 24 J.quotient (f (3 , tt)) ≡ SqRed⁺ 20 4 (SqRed⁺ 18 2 ST.∣ y ∣₂)
            restrict = M.compose J.quotient B.map a
              ∙ M.homotopy (B.map ∘∙ J.quotient) (r ∘∙ y) (λ _ → refl) a
              ∙ sym (M.compose y r a) ∙ cong (coHomFun∙ 24 y) (L.reads (3 , tt))
              ∙ SqRed⁺-natural 20 4 y (SqRed⁺ 18 2 u)
              ∙ cong (SqRed⁺ 20 4) (SqRed⁺-natural 18 2 y u ∙ cong (SqRed⁺ 18 2) (cong ST.∣_∣₂ (∘∙-idʳ y)))

          live : ¬ (L.eval S₁₀ ≡ 0ₕ∙ 28)
          live q = Q.detects third C.high (f (3 , tt)) below (sym (A.+IdR J.Cofiber 28 _)
            ∙ cong (A._+_ J.Cofiber 28 (SqRed⁺ 24 4 (f (3 , tt))))
              (sym (plus-zero (after 21 7 (Q.gap₂₁ (f (1 , tt)))) (after 22 6 (after 19 3 (Q.gap₁₉ (f (0 , tt)))))))
            ∙ sym (E.map-evaluation (pullback B.map) L.z S₁₀)
            ∙ cong (coHomFun∙ 28 B.map) q ∙ pres1 (snd (coHomHom∙ 28 B.map)))

      compare : (y : T.Cofiber →∙ K 18) →
        coHomFun∙ 18 T.quotient ST.∣ y ∣₂ ≡ coHomFun∙ 18 D.quotient ST.∣ x ∣₂ →
        ST.∣ y ∘∙ Q.a ∣₂ ≡ ST.∣ x ∣₂
      compare y eq = isInjective→isMono (coHomHom∙ {G = ℤ/2} 18 D.quotient)
        (FourCell.At.restrict-inj w 17 (off 25 16 (<→≢ (8 , refl))))
        {ST.∣ y ∘∙ Q.a ∣₂} {ST.∣ x ∣₂}
        (F.compose 18 D.quotient Q.a ST.∣ y ∣₂
        ∙ F.homotopy 18 (Q.a ∘∙ D.quotient) T.quotient (λ _ → refl) ST.∣ y ∣₂ ∙ eq)
    abstract
      live : ¬ (L.eval S₁₀ ≡ 0ₕ∙ 28)
      live q = PT.rec isProp⊥ (λ { (y , eq) → PT.rec isProp⊥
        (λ p → Compare.live y eq (funExt⁻ (cong fst p)) q)
        (Iso.fun ST.PathIdTrunc₀Iso (compare y eq)) })
        (Attach.extend 22 V (off 22 17 (<→≢ (4 , refl))) (coHomFun∙ 18 D.quotient ST.∣ x ∣₂))
