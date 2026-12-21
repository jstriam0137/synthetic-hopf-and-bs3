{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaSigmaTest where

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

-- A Moore extension of σ² has a nonzero primary operation in
-- degree 34. Otherwise the relation in degree 17 kills the secondary
-- class detected by the two σ-attachments.
open import KappaSixteen using (S₁₆; closes₁₆; closes₁₇)

module At {X : Pointed₀} (x : X →∙ K 18) (l : Initial.Choice x)
  (early : Early X) (g₂₇ : Gap X 27) (g₂₈ : Gap X 28) (one : Inj X 33 1) where
  module B = Initial x
  module L = B.At l
  open B using (Z; j)
  open L using (eval; z; cycle)
  private
    module V = L.Kill early g₂₈ (λ v p → g₂₇ v)
      (Exact.Exact.surjective-quotient-zero-restriction x ℤ/2 31 L.V.onto₃₁)
    open V using (s₂; s₄; s₅; s₈; s₉; s₁₁)

    remove : {a b : H 35 Z} → A._+_ Z 35 a b ≡ 0ₕ∙ 35 → b ≡ 0ₕ∙ 35 → a ≡ 0ₕ∙ 35
    remove {a} p q = sym (A.+IdR Z 35 a) ∙ cong (A._+_ Z 35 a) (sym q) ∙ p
    abstract
      down : coHomFun∙ 34 j (eval S₁₆) ≡ 0ₕ∙ 34
      down = E.map-evaluation (pullback j) z S₁₆ ∙ E.generators-evaluation
        (CohomologySquares (K 18)) _ primary L.reads S₁₆ ∙ closes₁₆ (K 18) fund
      closed : SqRed⁺ 34 1 (eval S₁₆) ≡ 0ₕ∙ 35
      closed = remove (closes₁₇ Z z) (plus-zero (after 31 4 (after 29 2 s₁₁))
          (plus-zero (after 27 8 s₉)
          (plus-zero (after 29 6 (after 27 2 s₉))
          (plus-zero (after 29 6 (after 26 3 s₈))
          (plus-zero (after 23 12 s₅)
          (plus-zero (after 25 10 (after 23 2 s₅))
          (plus-zero (after 26 9 (after 23 3 s₅))
          (plus-zero (after 27 8 (after 23 4 s₅))
          (plus-zero (after 24 11 (after 22 2 s₄))
          (plus-zero (after 26 9 (after 22 4 s₄))
          (plus-zero (after 20 15 s₂)
          (plus-zero (after 22 13 (after 20 2 s₂))
          (after 23 12 (after 20 3 s₂))))))))))))))
  abstract
    visible : ¬ (eval S₁₆ ≡ 0ₕ∙ 34) → ¬ ((v : H 34 (K 18)) → coHomFun∙ 34 x v ≡ 0ₕ∙ 34)
    visible nz empty = nz (PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p
      ∙ cong (fst (Seq.connecting x 33)) (one v (Seq.connecting-injective-if-restriction-zero x 34 empty _
        (sym (Connecting.Sq-connecting x 33 1 v) ∙ cong (SqRed⁺ 34 1) p ∙ closed)))
      ∙ pres1 (snd (Seq.connecting x 33)) }) (Seq.kernel-quotient-image-connecting x 33 _ down))
