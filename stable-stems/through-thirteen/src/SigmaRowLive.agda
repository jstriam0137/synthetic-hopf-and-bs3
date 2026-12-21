{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SigmaRowLive where

-- Compare the two σ-attachments to any extension of σ² over the
-- Moore space. Pullback to the relative cone leaves only Sq⁸ z₈.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-map∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares; pullback)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import LayerWords using (H; module A)
open import OperationSpan using (K; u)
open import KappaFirstLayer using (module Initial; module F; Gap; after; plus-zero)
open import KappaSigmaMoore using (σ₁₈; σ₂₅; square; M; j; b₁; b₂; first; second)
open import KappaResolution using (module E; e)
open import KappaSixteen using (S₁₆)
import CompositeSquares
import KappaSigmaComparison
import FourCell
open IsGroupHom

private
  module D = PointedArrow square
  module Z = PointedArrow σ₁₈
  module C = KappaSigmaComparison.Compare σ₁₈ σ₂₅
  module Q = PointedArrow C.a
  module B = Detect.At 16 24 8 (7 , refl) b₁ σ₁₈
  W = Q.Cofiber
  off = Sphere.Initial.other-degree
  abstract
    gap₂₂ : Gap W 22
    gap₂₂ = CompositeSquares.Compare.gap 23 31 σ₁₈ σ₂₅ 20
      (off 31 19 (<→≢ (11 , refl))) (off 24 20 (<→≢ (3 , refl)))

module At (m : M →∙ S₊∙ 18) (eq : m ∘∙ j ≡ square)
    (x : PointedArrow.Cofiber m →∙ K 18)
    (nz : ¬ (coHomFun∙ 18 (PointedArrow.quotient m) ∣ x ∣₂ ≡ 0ₕ∙ 18)) where
  private
    module X = PointedArrow m
    module I = Initial x
    k : D.Cofiber →∙ X.Cofiber
    k = cofiber-map∙ (fst square) (fst m) (fst j) (λ v → v) (funExt⁻ (cong fst (sym eq)))
    t = coHomFun∙ 18 X.quotient ∣ x ∣₂

    abstract
      square-on-base : (v : H 18 Z.Cofiber) → coHomFun∙ 18 Z.quotient v ≡ t →
        coHomFun∙ 18 C.a v ≡ coHomFun∙ 18 k ∣ x ∣₂
      square-on-base v p = isInjective→isMono (coHomHom∙ 18 D.quotient)
        (FourCell.At.restrict-inj square 17 (off 31 16 (<→≢ (14 , refl))))
        (F.compose 18 D.quotient C.a v
          ∙ F.homotopy 18 (C.a ∘∙ D.quotient) Z.quotient (λ _ → refl) v
          ∙ p
          ∙ sym (F.compose 18 D.quotient k ∣ x ∣₂
            ∙ F.homotopy 18 (k ∘∙ D.quotient) X.quotient (λ _ → refl) ∣ x ∣₂))

    module Pair (y : Z.Cofiber →∙ K 18) (p : coHomFun∙ 18 Z.quotient ∣ y ∣₂ ≡ t)
        (r : y ∘∙ C.a ≡ x ∘∙ k) (l : I.Choice) where
      b : W →∙ I.Z
      b = cofiber-map∙ (fst C.a) (fst x) (fst k) (fst y) (funExt⁻ (cong fst r))
      module J = I.At l
      z : E.Generators (CohomologySquares W)
      z i = coHomFun∙ (e i) b (J.z i)

      abstract
        restrict : coHomFun∙ 26 Q.quotient (z (4 , tt)) ≡ SqRed⁺ 18 8 ∣ y ∣₂
        restrict = F.compose 26 Q.quotient b (J.z (4 , tt))
          ∙ F.homotopy 26 (b ∘∙ Q.quotient) (I.j ∘∙ y) (λ _ → refl) (J.z (4 , tt))
          ∙ sym (F.compose 26 y I.j (J.z (4 , tt)))
          ∙ cong (coHomFun∙ 26 y) (snd (l (4 , tt)))
          ∙ SqRed⁺-natural 18 8 y u
          ∙ cong (SqRed⁺ 18 8) (cong ∣_∣₂ (∘∙-idʳ y))

        leading : E.evaluate (CohomologySquares W) z S₁₆ ≡ SqRed⁺ 26 8 (z (4 , tt))
        leading = cong (A._+_ W 34 (SqRed⁺ 26 8 (z (4 , tt))))
          (plus-zero (after 28 6 (C.gap₂₈ (SqRed⁺ 26 2 (z (4 , tt)))))
          (plus-zero (after 22 12 (gap₂₂ (z (2 , tt))))
          (plus-zero (after 21 13 (C.gap₂₁ (z (1 , tt))))
          (plus-zero (after 19 15 one)
          (plus-zero (after 21 13 (after 19 2 one)) (after 22 12 (after 19 3 one)))))))
          ∙ A.+IdR W 34 _
          where
          one : z (0 , tt) ≡ 0ₕ∙ 19
          one = C.gap₁₉ (z (0 , tt))

        obstruction : ¬ (J.eval S₁₆ ≡ 0ₕ∙ 34)
        obstruction q = C.detects {b₂} second (z (4 , tt))
          (λ s → B.detects first ∣ y ∣₂ (λ h → nz (sym p ∙ h)) (sym restrict ∙ s))
          (sym leading ∙ sym (E.map-evaluation (pullback b) J.z S₁₆)
            ∙ cong (coHomFun∙ 34 b) q ∙ pres1 (snd (coHomHom∙ 34 b)))

  abstract
    live : (l : I.Choice) → ¬ (I.At.eval l S₁₆ ≡ 0ₕ∙ 34)
    live l q = T.rec isProp⊥ (λ { (v , p) → rule v p })
      (Exact.Exact.kernel-to-image σ₁₈ ℤ/2 18 t (off 24 17 (<→≢ (6 , refl)) _))
      where
      rule : (v : H 18 Z.Cofiber) → coHomFun∙ 18 Z.quotient v ≡ t → ⊥
      rule = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isProp⊥)) λ y p →
        T.rec isProp⊥ (λ r → Pair.obstruction y p r l q)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = y ∘∙ C.a} {b = x ∘∙ k}) (square-on-base ∣ y ∣₂ p))
