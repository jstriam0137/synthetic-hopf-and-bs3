{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeComparison where

module Lower where
  -- The three cells have dimensions 10, 12 and 16. The two adjacent
  -- attaching maps are detected by Sq² and Sq⁴, respectively.
  open import Cubical.Foundations.Prelude hiding (Lift; lower)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; pred-≤-pred; ¬-<-zero; <→≢)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
  import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  import FourCell

  private
    H : ℕ → Pointed₀ → Type₀
    H n A = coHomRed n ℤ/2 A

    Vanishes : ℕ → Pointed₀ → Type₀
    Vanishes n A = (x : H n A) → x ≡ 0ₕ∙ n

    off = Sphere.Initial.other-degree
    open FourCell.At using (gap; restrict-inj; connect-inj)

  module At (η : S₊∙ 11 →∙ S₊∙ 10) where
    B = PointedArrow.Cofiber η
    q : B →∙ S₊∙ 12
    q = connecting∙ (fst η)

    abstract
      eleven : Vanishes 11 B
      eleven = gap η 10 (off 10 9 (<→≢ (0 , refl)))
        (off 9 10 (λ p → <→≢ (0 , refl) (sym p)))

      high : (k : ℕ) → 13 ≤ k → Vanishes k B
      high 0 h = Empty.rec (¬-<-zero h)
      high 1 h = Empty.rec (¬-<-zero (pred-≤-pred h))
      high (suc (suc d)) h = gap η (suc d)
        (off 10 d (λ p → <→≢ (pred-≤-pred h) (sym p)))
        (off 9 (suc d) (λ p → <→≢ (≤-trans (2 , refl) h) (sym p)))

    module Lift (v : S₊∙ 15 →∙ B) {i : 2 ≤ 10} {j : 4 ≤ 12}
      (first : Witness B 10 2 i)
      (second : Witness (PointedArrow.Cofiber (q ∘∙ v)) 12 4 j) where
      private
        h = q ∘∙ v
        module V = PointedArrow v using (Cofiber; quotient)
        module K = PointedArrow h using (Cofiber; quotient)
        module Q = Square.At v h (idfun∙ (S₊∙ 15)) q (λ _ → refl) using (map; module In)
        module First = Detect.At 8 10 2 (1 , refl) i η using (detects)
        module Second = Detect.At 10 14 4 (3 , refl) j h using (detects)

        abstract
          -- Collapsing the bottom cell preserves detection in degree 16.
          top-inj : isInjective (coHomHom∙ {G = ℤ/2} 16 Q.map)
          top-inj z p = PT.rec (ST.squash₂ _ _)
            (λ { (w , eq) → sym eq ∙ cong (L.connecting .fst)
              (connect-inj v 15 (high 15 (2 , refl)) w
                (sym (cong (M.connecting .fst) (Exact.Functor.identity ℤ/2 15 (S₊∙ 15) w))
                 ∙ sym (Q.In.connecting-square ℤ/2 15 w)
                 ∙ cong (coHomFun∙ 16 Q.map) eq ∙ p))
              ∙ IsGroupHom.pres1 (L.connecting .snd) })
            (L.kernel-quotient-image-connecting z (off 11 15 (λ r → <→≢ (3 , refl) (sym r)) _))
            where
            module L = LES.Sequence h ℤ/2 15 using (connecting; kernel-quotient-image-connecting)
            module M = LES.Sequence v ℤ/2 15 using (connecting)

          -- A degree-12 class restricts to q* of a sphere class. Lift
          -- that class to C(qv), then use injectivity of restriction.
          middle-onto : (z : H 12 V.Cofiber)
            → PT.∥ Σ[ w ∈ H 12 K.Cofiber ] (coHomFun∙ 12 Q.map w ≡ z) ∥₁
          middle-onto z = PT.rec PT.squash₁ step
            (A.kernel-quotient-image-connecting (coHomFun∙ 12 V.quotient z)
              (off 9 11 (λ p → <→≢ (1 , refl) (sym p)) _))
            where
            module A = LES.Sequence η ℤ/2 11 using (connecting; module S; kernel-quotient-image-connecting)
            module M = LES.Sequence v ℤ/2 11 using (module E⁺)
            step : (Σ[ t ∈ H 11 (S₊∙ 11) ] (A.connecting .fst t ≡ coHomFun∙ 12 V.quotient z))
              → PT.∥ Σ[ w ∈ H 12 K.Cofiber ] (coHomFun∙ 12 Q.map w ≡ z) ∥₁
            step (t , p) = PT.map (λ { (w , eq) → w ,
              isInjective→isMono M.E⁺.quotient-pullback
                (restrict-inj v 11 (off 14 10 (<→≢ (3 , refl))))
                (Exact.Functor.compose ℤ/2 12 V.quotient Q.map w
                  ∙ Exact.Functor.homotopy ℤ/2 12 (Q.map ∘∙ V.quotient) (K.quotient ∘∙ q) (λ _ → refl) w
                  ∙ sym (Exact.Functor.compose ℤ/2 12 q K.quotient w)
                  ∙ cong (coHomFun∙ 12 q) eq ∙ p) })
              (Exact.Exact.kernel-to-image h ℤ/2 12 (A.S.up .fst t) (off 14 11 (<→≢ (2 , refl)) _))

      abstract
        lower : (y : H 10 V.Cofiber) → ¬ (y ≡ 0ₕ∙ 10) → ¬ (SqRed⁺ 10 2 y ≡ 0ₕ∙ 12)
        lower y nz zero = First.detects first (coHomFun∙ 10 V.quotient y)
          (λ p → nz (restrict-inj v 9 (off 14 8 (<→≢ (5 , refl))) y
            (restrict-inj η 9 (off 10 8 (<→≢ (1 , refl))) _ p)))
          (sym (SqRed⁺-natural 10 2 V.quotient y)
            ∙ cong (coHomFun∙ 12 V.quotient) zero ∙ IsGroupHom.pres1 (coHomHom∙ 12 V.quotient .snd))

        upper : (z : H 12 V.Cofiber) → ¬ (z ≡ 0ₕ∙ 12) → ¬ (SqRed⁺ 12 4 z ≡ 0ₕ∙ 16)
        upper z nz zero = PT.rec Empty.isProp⊥ (λ { (w , eq) →
          Second.detects second w
            (λ p → nz (sym eq ∙ cong (coHomFun∙ 12 Q.map)
              (restrict-inj h 11 (off 14 10 (<→≢ (3 , refl))) w p)
              ∙ IsGroupHom.pres1 (coHomHom∙ 12 Q.map .snd)))
            (top-inj (SqRed⁺ 12 4 w)
              (SqRed⁺-natural 12 4 Q.map w ∙ cong (SqRed⁺ 12 4) eq ∙ zero)) }) (middle-onto z)

        detects : (y : H 10 V.Cofiber) → ¬ (y ≡ 0ₕ∙ 10)
          → ¬ (SqRed⁺ 12 4 (SqRed⁺ 10 2 y) ≡ 0ₕ∙ 16)
        detects y nz = upper (SqRed⁺ 10 2 y) (lower y nz)

-- Compare the cone of a : C(Vh) → C(V) with the cone of Σh.
-- The two collapses give the vertical arrows of the comparison square.
-- Exactness suffices in degrees 16 and 20, so we do not need to choose
-- an equivalence of the two spaces.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; cofiber-map∙; connecting∙; connecting-natural∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import StemThree.QuaternionicSuspension using (literal-is-pointed)

private
  H : ℕ → Pointed₀ → Type₀
  H d X = coHomRed d ℤ/2 X

  Vanishes : ℕ → Pointed₀ → Type₀
  Vanishes d X = (x : H d X) → x ≡ 0ₕ∙ d

  off = Sphere.Initial.other-degree

open import FourCell using (module At)

module Compare {B : Pointed₀} (V : S₊∙ 15 →∙ B) (h : S₊∙ 18 →∙ S₊∙ 15) where
  private
    Vh = V ∘∙ h
    Σh = suspMap 17 h
    module X = PointedArrow Vh using (Cofiber; quotient)
    module Y = PointedArrow V using (Cofiber; quotient)
    module Z = PointedArrow Σh using (Cofiber; quotient)

  a : X.Cofiber →∙ Y.Cofiber
  a = cofiber-map∙ (fst Vh) (fst V) (fst h) (λ b → b) (λ _ → refl)

  private
    module A = PointedArrow a using (Cofiber; quotient)

    -- Below the new cells a acts by the identity on the common base B.
    over-base : (d : ℕ) (x : H d Y.Cofiber) →
      coHomFun∙ d X.quotient (coHomFun∙ d a x) ≡ coHomFun∙ d Y.quotient x
    over-base d x = Exact.Functor.compose ℤ/2 d X.quotient a x
      ∙ Exact.Functor.homotopy ℤ/2 d (a ∘∙ X.quotient) Y.quotient (λ _ → refl) x

    module Low (d : ℕ) (p : Vanishes d (S₊∙ 18)) (q : Vanishes (suc d) (S₊∙ 15)) where
      module L = LES.Sequence a ℤ/2 (suc d) using
        (connecting; connecting-restriction-zero; kernel-quotient-image-connecting; module E⁺)

      zero : (x : H (suc d) X.Cofiber) → fst L.connecting x ≡ 0ₕ∙ (suc (suc d))
      zero x = PT.rec (ST.squash₂ _ _)
        (λ { (y , eq) → sym (cong (fst L.connecting) (isInjective→isMono
          (coHomHom∙ (suc d) X.quotient) (At.restrict-inj Vh d p)
          (over-base (suc d) y ∙ eq))) ∙ L.connecting-restriction-zero y })
        (Exact.Exact.kernel-to-image V ℤ/2 (suc d) (coHomFun∙ (suc d) X.quotient x) (q _))

      gap : Vanishes (suc (suc d)) A.Cofiber
      gap x = PT.rec (ST.squash₂ _ _) (λ { (y , eq) → sym eq ∙ zero y })
        (L.kernel-quotient-image-connecting x
          (At.restrict-inj V (suc d) q _ (sym (over-base (suc (suc d)) _)
            ∙ cong (coHomFun∙ (suc (suc d)) X.quotient) (L.E⁺.composite-zero x)
            ∙ IsGroupHom.pres1 (coHomHom∙ (suc (suc d)) X.quotient .snd))))

  gap₁₁ : Vanishes 11 A.Cofiber
  gap₁₁ = Low.gap 9 (off 17 8 (<→≢ (8 , refl))) (off 14 9 (<→≢ (4 , refl)))

  gap₁₃ : Vanishes 13 A.Cofiber
  gap₁₃ = Low.gap 11 (off 17 10 (<→≢ (6 , refl))) (off 14 11 (<→≢ (2 , refl)))

  private
    qX = connecting∙ (fst Vh)
    qY = connecting∙ (fst V)

    square : qY ∘∙ a ≡ Σh ∘∙ qX
    square = connecting-natural∙ (fst Vh) (fst V) (fst h) (λ b → b) (λ _ → refl)
      ∙ cong (_∘∙ qX) (literal-is-pointed 17 h)

    module Q = Square.At a Σh qX qY (funExt⁻ (cong fst square)) using (map; module In)

    module High (high : (d : ℕ) → 13 ≤ d → Vanishes d B) where
      module L = LES.Sequence V ℤ/2 15 using (module S; connecting; kernel-quotient-image-connecting)
      module M = LES.Sequence Vh ℤ/2 18 using (module S; connecting)
      module N = LES.Sequence Σh ℤ/2 19 using (connecting; kernel-quotient-image-connecting)
      module P = LES.Sequence a ℤ/2 19 using (connecting)

      -- Above B the collapse is injective on the suspended sphere class.
      collapse-inj : isInjective (coHomHom∙ {G = ℤ/2} 19 qX)
      collapse-inj x p = sym (M.S.up-down x)
        ∙ cong (M.S.up .fst) (At.connect-inj Vh 18 (high 18 (5 , refl)) (M.S.down .fst x)
          (cong (coHomFun∙ 19 qX) (M.S.up-down x) ∙ p))
        ∙ IsGroupHom.pres1 (M.S.up .snd)

      top-inj : isInjective (coHomHom∙ {G = ℤ/2} 20 Q.map)
      top-inj z p = PT.rec (ST.squash₂ _ _)
        (λ { (x , eq) → sym eq ∙ cong (N.connecting .fst)
          (collapse-inj x (At.connect-inj a 19
            (At.gap V 18 (off 14 17 (λ r → <→≢ (2 , refl) (sym r))) (high 19 (6 , refl))) _
            (sym (Q.In.connecting-square ℤ/2 19 x) ∙ cong (coHomFun∙ 20 Q.map) eq ∙ p)))
          ∙ IsGroupHom.pres1 (N.connecting .snd) })
        (N.kernel-quotient-image-connecting z (off 15 19 (λ r → <→≢ (3 , refl) (sym r)) _))

      -- Restrict w to C(V), lift it along qY, then extend over Σh.
      onto : (w : H 16 A.Cofiber) →
        PT.∥ Σ[ z ∈ H 16 Z.Cofiber ] (coHomFun∙ 16 Q.map z ≡ w) ∥₁
      onto w = PT.rec PT.squash₁ step
        (L.kernel-quotient-image-connecting (coHomFun∙ 16 A.quotient w) (high 16 (3 , refl) _))
        where
        step : (Σ[ x ∈ H 15 (S₊∙ 15) ] (L.connecting .fst x ≡ coHomFun∙ 16 A.quotient w)) →
          PT.∥ Σ[ z ∈ H 16 Z.Cofiber ] (coHomFun∙ 16 Q.map z ≡ w) ∥₁
        step (x , eq) = PT.map (λ { (z , p) → z ,
          isInjective→isMono (coHomHom∙ 16 A.quotient)
            (At.restrict-inj a 15 (At.gap Vh 14 (off 17 13 (<→≢ (3 , refl))) (high 15 (2 , refl))))
            (Exact.Functor.compose ℤ/2 16 A.quotient Q.map z
              ∙ Exact.Functor.homotopy ℤ/2 16 (Q.map ∘∙ A.quotient) (Z.quotient ∘∙ qY) (λ _ → refl) z
              ∙ sym (Exact.Functor.compose ℤ/2 16 qY Z.quotient z)
              ∙ cong (coHomFun∙ 16 qY) p ∙ eq) })
          (Exact.Exact.kernel-to-image Σh ℤ/2 16 (L.S.up .fst x) (off 18 15 (<→≢ (2 , refl)) _))

  abstract
    detects : {k : 4 ≤ 16} → Witness Z.Cofiber 16 4 k →
      ((d : ℕ) → 13 ≤ d → Vanishes d B) → (w : H 16 A.Cofiber) →
      ¬ (coHomFun∙ 16 A.quotient w ≡ 0ₕ∙ 16) → ¬ (SqRed⁺ 16 4 w ≡ 0ₕ∙ 20)
    detects {k} witness high w nz zero = PT.rec isProp⊥ (λ { (z , eq) →
      D.detects witness z
        (λ p → nz (cong (coHomFun∙ 16 A.quotient) (sym eq
          ∙ cong (coHomFun∙ 16 Q.map) (At.restrict-inj Σh 15 (off 18 14 (<→≢ (3 , refl))) z p)
          ∙ IsGroupHom.pres1 (coHomHom∙ 16 Q.map .snd))
          ∙ IsGroupHom.pres1 (coHomHom∙ 16 A.quotient .snd)))
        (High.top-inj high (SqRed⁺ 16 4 z)
          (SqRed⁺-natural 16 4 Q.map z ∙ cong (SqRed⁺ 16 4) eq ∙ zero)) }) (High.onto high w)
      where module D = Detect.At 14 18 4 (3 , refl) k Σh using (detects)
