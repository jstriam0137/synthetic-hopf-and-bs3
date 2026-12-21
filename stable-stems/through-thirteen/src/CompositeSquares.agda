{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CompositeSquares where

-- Compare the cone of a : C(Vh) → C(V) with the cone of Σh.
-- These two collapses have the same effect on cohomology in the
-- dimensions needed to detect the top square, for any gap ≥ 2.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; <→≢; suc-≤-suc; ≤-trans)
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

module Compare (m n : ℕ) {B : Pointed₀} (V : S₊∙ (2 + m) →∙ B)
  (h : S₊∙ (suc n) →∙ S₊∙ (2 + m)) where
  private
    Vh = V ∘∙ h
    Σh = suspMap n h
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

    module Low (d : ℕ) (p : Vanishes d (S₊∙ (suc n))) (q : Vanishes (suc d) (S₊∙ (2 + m))) where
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

  abstract
    gap : (d : ℕ) → Vanishes d (S₊∙ (suc n)) → Vanishes (suc d) (S₊∙ (2 + m)) →
      Vanishes (2 + d) A.Cofiber
    gap = Low.gap

  private
    qX = connecting∙ (fst Vh)
    qY = connecting∙ (fst V)

    square : qY ∘∙ a ≡ Σh ∘∙ qX
    square = connecting-natural∙ (fst Vh) (fst V) (fst h) (λ b → b) (λ _ → refl)
      ∙ cong (_∘∙ qX) (literal-is-pointed n h)

    module Q = Square.At a Σh qX qY (funExt⁻ (cong fst square)) using (map; module In)

  module Above (r : 2 + m ≤ n)
    (low : Vanishes (2 + m) B) (low⁺ : Vanishes (3 + m) B)
    (high : Vanishes (suc n) B) (high⁺ : Vanishes (2 + n) B) where
    private
      r′ : suc m ≤ n
      r′ = ≤-trans (1 , refl) r

      module L = LES.Sequence V ℤ/2 (2 + m) using (module S; connecting; kernel-quotient-image-connecting)
      module M = LES.Sequence Vh ℤ/2 (suc n) using (module S; connecting)
      module N = LES.Sequence Σh ℤ/2 (2 + n) using (connecting; kernel-quotient-image-connecting)
      module P = LES.Sequence a ℤ/2 (2 + n) using (connecting)

      -- Above B the collapse is injective on the suspended sphere class.
      collapse-inj : isInjective (coHomHom∙ {G = ℤ/2} (2 + n) qX)
      collapse-inj x p = sym (M.S.up-down x)
        ∙ cong (M.S.up .fst) (At.connect-inj Vh (suc n) high (M.S.down .fst x)
          (cong (coHomFun∙ (2 + n) qX) (M.S.up-down x) ∙ p))
        ∙ IsGroupHom.pres1 (M.S.up .snd)

      top-inj : isInjective (coHomHom∙ {G = ℤ/2} (3 + n) Q.map)
      top-inj z p = PT.rec (ST.squash₂ _ _)
        (λ { (x , eq) → sym eq ∙ cong (N.connecting .fst)
          (collapse-inj x (At.connect-inj a (2 + n)
            (At.gap V (suc n) (off (suc m) n (λ p → <→≢ (suc-≤-suc r) (sym p))) high⁺) _
            (sym (Q.In.connecting-square ℤ/2 (2 + n) x) ∙ cong (coHomFun∙ (3 + n) Q.map) eq ∙ p)))
          ∙ IsGroupHom.pres1 (N.connecting .snd) })
        (N.kernel-quotient-image-connecting z (off (2 + m) (2 + n) (λ p → <→≢ (suc-≤-suc (suc-≤-suc (suc-≤-suc r′))) (sym p)) _))

      -- Restrict w to C(V), lift it along qY, then extend over Σh.
      onto : (w : H (3 + m) A.Cofiber) →
        PT.∥ Σ[ z ∈ H (3 + m) Z.Cofiber ] (coHomFun∙ (3 + m) Q.map z ≡ w) ∥₁
      onto w = PT.rec PT.squash₁ step
        (L.kernel-quotient-image-connecting (coHomFun∙ (3 + m) A.quotient w) (low⁺ _))
        where
        step : (Σ[ x ∈ H (2 + m) (S₊∙ (2 + m)) ] (L.connecting .fst x ≡ coHomFun∙ (3 + m) A.quotient w)) →
          PT.∥ Σ[ z ∈ H (3 + m) Z.Cofiber ] (coHomFun∙ (3 + m) Q.map z ≡ w) ∥₁
        step (x , eq) = PT.map (λ { (z , p) → z ,
          isInjective→isMono (coHomHom∙ (3 + m) A.quotient)
            (At.restrict-inj a (2 + m) (At.gap Vh (suc m) (off n m (<→≢ (suc-≤-suc r′))) low))
            (Exact.Functor.compose ℤ/2 (3 + m) A.quotient Q.map z
              ∙ Exact.Functor.homotopy ℤ/2 (3 + m) (Q.map ∘∙ A.quotient) (Z.quotient ∘∙ qY) (λ _ → refl) z
              ∙ sym (Exact.Functor.compose ℤ/2 (3 + m) qY Z.quotient z)
              ∙ cong (coHomFun∙ (3 + m) qY) p ∙ eq) })
          (Exact.Exact.kernel-to-image Σh ℤ/2 (3 + m) (L.S.up .fst x) (off (suc n) (2 + m) (<→≢ (suc-≤-suc (suc-≤-suc r))) _))

    abstract
      detects : (i : ℕ) {k : i ≤ 3 + m} → 3 + n ≡ (3 + m) + i → Witness Z.Cofiber (3 + m) i k →
        (w : H (3 + m) A.Cofiber) → ¬ (coHomFun∙ (3 + m) A.quotient w ≡ 0ₕ∙ (3 + m)) →
        ¬ (SqRed⁺ (3 + m) i w ≡ 0ₕ∙ ((3 + m) + i))
      detects i {k} height witness w nz zero = PT.rec isProp⊥ (λ { (z , eq) →
        D.detects witness z
          (λ p → nz (cong (coHomFun∙ (3 + m) A.quotient) (sym eq
            ∙ cong (coHomFun∙ (3 + m) Q.map) (At.restrict-inj Σh (2 + m)
              (off (suc n) (suc m) (<→≢ (suc-≤-suc (suc-≤-suc r′)))) z p)
            ∙ IsGroupHom.pres1 (coHomHom∙ (3 + m) Q.map .snd))
            ∙ IsGroupHom.pres1 (coHomHom∙ (3 + m) A.quotient .snd)))
          (inj (SqRed⁺ (3 + m) i z)
            (SqRed⁺-natural (3 + m) i Q.map z ∙ cong (SqRed⁺ (3 + m) i) eq ∙ zero)) }) (onto w)
        where
        module D = Detect.At (suc m) (suc n) i (suc-≤-suc (suc-≤-suc r′)) k Σh
        inj : isInjective (coHomHom∙ {G = ℤ/2} ((3 + m) + i) Q.map)
        inj = subst (λ d → isInjective (coHomHom∙ {G = ℤ/2} d Q.map)) height top-inj
