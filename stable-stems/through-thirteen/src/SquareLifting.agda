{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SquareLifting where

-- A lifting obstruction for maps detected by Sq². We use reduced
-- cohomology and require only a gap in degree 25.
-- No connectivity or upper dimension bound on X is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
import FourCell
open IsGroupHom using (pres1)
H : ℕ → Pointed₀ → Type₀
H n A = coHomRed n ℤ/2 A

-- Sq² Sq² = Sq³ Sq¹ = Sq¹ Sq² Sq¹. Thus the gap in degree 25
-- suffices, without a Bockstein calculation in degree 23.
abstract
  repeat-square : {X : Pointed₀} (x : H 22 X) → ((y : H 25 X) → y ≡ 0ₕ∙ 25) →
    SqRed⁺ 24 2 (SqRed⁺ 22 2 x) ≡ 0ₕ∙ 26
  repeat-square {X} x p = E.faithful 26 _ _
    (E.word-agrees 22 (2 ∷ 2 ∷ []) x ∙ sym (A.+IdR _)
    ∙ cong (C.value (2 ∷ 2 ∷ []) A.+_) (sym tail-zero)
    ∙ C.cancels 4 ((2 ∷ 2 ∷ []) ∷ (1 ∷ 2 ∷ 1 ∷ []) ∷ []) refl
    ∙ sym (pres1 (E.embed 26 .snd)))
    where
    module E = Reduced.At X
    module U = Total.Construction (typ X)
    module A = AbGroupStr (U.total .snd)
    module C = Check.At.With U.total (Adem.Construction.action (typ X))
      (Exp.At.double-zero (typ X)) (E.embed 22 .fst x)
    tail-zero : C.read ((1 ∷ 2 ∷ 1 ∷ []) ∷ []) ≡ A.0g
    tail-zero = A.+IdR _ ∙ sym (E.word-agrees 22 (1 ∷ 2 ∷ 1 ∷ []) x)
      ∙ cong (E.embed 26 .fst) (cong (SqRed⁺ 25 1) (p _)
        ∙ pres1 (SqRed⁺Hom {A = X} 25 1 .snd)) ∙ pres1 (E.embed 26 .snd)

module P = Parity.Sphere 22
unit : H 24 (S₊∙ 24)
unit = ST.∣ P.I.fundamental ∣₂

module Along {X : Pointed₀} (q : X →∙ S₊∙ 24)
  (x : H 22 X) (gap : (z : H 25 X) → z ≡ 0ₕ∙ 25)
  (second : SqRed⁺ 22 2 x ≡ coHomFun∙ 24 q unit) where
  module Over (v : S₊∙ 25 →∙ X) (a : S₊∙ 25 →∙ S₊∙ 24) (p : q ∘∙ v ≡ a) where
    private
      module Q = Square.At v a (idfun∙ (S₊∙ 25)) q (funExt⁻ (cong fst p))
      module V = PointedArrow v
      module A = PointedArrow a
      module L = LES.Sequence a ℤ/2 25
      module M = LES.Sequence v ℤ/2 25
      module D = Detect.At 22 24 2 (1 , refl) (22 , refl) a
      off = Sphere.Initial.other-degree
      mid = FourCell.At.restrict-inj v 23 (off 24 22 (λ r → <→≢ (1 , refl) r))

      abstract
        extend : T.∥ Σ[ t ∈ H 22 V.Cofiber ] coHomFun∙ 22 V.quotient t ≡ x ∥₁
        extend = Exact.Exact.kernel-to-image v ℤ/2 22 x (off 24 21 (λ r → <→≢ (2 , refl) r) _)
        extend-unit : T.∥ Σ[ y ∈ H 24 A.Cofiber ] coHomFun∙ 24 A.quotient y ≡ unit ∥₁
        extend-unit = Exact.Exact.kernel-to-image a ℤ/2 24 unit (off 24 23 (λ r → <→≢ (0 , refl) r) _)

        kills : (y : H 24 A.Cofiber) → coHomFun∙ 24 A.quotient y ≡ unit →
          (t : H 22 V.Cofiber) → coHomFun∙ 22 V.quotient t ≡ x →
          coHomFun∙ 26 Q.map (SqRed⁺ 24 2 y) ≡ 0ₕ∙ 26
        kills y hy t ht = SqRed⁺-natural 24 2 Q.map y
          ∙ cong (SqRed⁺ 24 2) equal ∙ repeat-square t (FourCell.At.gap v 24 (off 24 23 (λ r → <→≢ (0 , refl) r)) gap)
          where
          equal : coHomFun∙ 24 Q.map y ≡ SqRed⁺ 22 2 t
          equal = isInjective→isMono (coHomHom∙ {G = ℤ/2} 24 V.quotient) mid
            {coHomFun∙ 24 Q.map y} {SqRed⁺ 22 2 t}
            (Exact.Functor.compose ℤ/2 24 V.quotient Q.map y
              ∙ Exact.Functor.homotopy ℤ/2 24 (Q.map ∘∙ V.quotient) (A.quotient ∘∙ q) (λ _ → refl) y
              ∙ sym (Exact.Functor.compose ℤ/2 24 q A.quotient y)
              ∙ cong (coHomFun∙ 24 q) hy ∙ sym second ∙ cong (SqRed⁺ 22 2) (sym ht)
              ∙ sym (SqRed⁺-natural 22 2 V.quotient t))

    abstract
      impossible : Witness A.Cofiber 24 2 (22 , refl) → ⊥
      impossible w = T.rec2 isProp⊥ (λ { (t , ht) (y , hy) →
        D.detects w y (λ e → P.fundamental-nonzero (sym hy ∙ e))
          (inj _ (kills y hy t ht)) }) extend extend-unit
        where
        inj : isInjective (coHomHom∙ {G = ℤ/2} 26 Q.map)
        inj z null = T.rec (ST.squash₂ _ _) (λ { (b , eq) → sym eq ∙ cong (L.connecting .fst)
          (FourCell.At.connect-inj v 25 gap b (sym (cong (M.connecting .fst)
            (Exact.Functor.identity ℤ/2 25 (S₊∙ 25) b))
          ∙ sym (Q.In.connecting-square ℤ/2 25 b)
          ∙ cong (coHomFun∙ 26 Q.map) eq ∙ null)) ∙ pres1 (L.connecting .snd) })
          (L.kernel-quotient-image-connecting z (off 23 25 (λ r → <→≢ (1 , refl) (sym r)) _))
