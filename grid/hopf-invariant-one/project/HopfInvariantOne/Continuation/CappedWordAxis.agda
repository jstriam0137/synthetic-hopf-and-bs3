{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedWordAxis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; isProp≤)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Bit
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tagged
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap
import HopfInvariantOne.Continuation.RightCapWordEvaluation as Value
import HopfInvariantOne.Continuation.RightCapReindex as Weight
open import HopfInvariantOne.Continuation.ProductWords as Typed using (Tape; weight; join; addition)

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst) (k K w : ℕ) (X : Pointed₀)
  (shift : (i : ℕ) → K + i ≡ k + (i + j)) (p : ℕ) where
  private
    module B = Bar.In range using (B)
    module W = Typed.At range using (cell)
    module V = Tagged.On X using (Total; tag; extract)
    H : ℕ → AbGroup ℓ-zero
    H n = coHomRedGr (suc n) ℤ/2 X
    zeroH : (n : ℕ) → H n .fst
    zeroH n = AbGroupStr.0g (H n .snd)
    cap : (i : ℕ) → AbGroupHom (B.B (i + j) (p + 1)) (B.B i p)
    cap i = Cap.At.reduced range i j β p
  module For (f : (d : ℕ) → d ≤ w → AbGroupHom (B.B d (p + 1)) (H (k + d)))
    (g : (i : ℕ) → i ≤ w → AbGroupHom (B.B i p) (H (K + i))) where
    Above = (i : ℕ) (b : i + j ≤ w) (c : i ≤ w) (z : B.B (i + j) (p + 1) .fst) →
      V.tag (k + (i + j)) (f (i + j) b .fst z) ≡ V.tag (K + i) (g i c .fst (cap i .fst z))
    Below = (d : ℕ) → ¬ j ≤ d → (b : d ≤ w) (z : B.B d (p + 1) .fst) →
      f d b .fst z ≡ zeroH (k + d)
    module On (above : Above) (below : Below) (u : Tape p) (v : Tape 1) where
      private
        h = weight u
        z = join u v
        cβ = Value.At.coefficient range h j β v
        x = Bit.Scalar.scale (B.B h p) cβ (W.cell u refl)
      abstract
        matched : weight v ≡ j → (d : ℕ) (t : weight z ≡ d) (b : d ≤ w) (c : h ≤ w) →
          V.tag (k + d) (f d b .fst (W.cell z t)) ≡ V.tag (K + h) (g h c .fst x)
        matched eq d t = J (λ d' q → (s : weight z ≡ d') (b : d' ≤ w) (c : h ≤ w) →
            V.tag (k + d') (f d' b .fst (W.cell z s)) ≡ V.tag (K + h) (g h c .fst x))
          (λ s b c → above h b c (W.cell z s) ∙ cong (λ y → V.tag (K + h) (g h c .fst y))
            (Value.At.Pair.selected range h j β u v s refl))
          (sym (addition u v ∙ cong (h +_) eq) ∙ t) t
        misses : ¬ (weight v ≡ j) → (d : ℕ) (t : weight z ≡ d) (b : d ≤ w) →
          f d b .fst (W.cell z t) ≡ zeroH (k + d)
        misses wrong = Weight.At.all j Goal high (λ d out t b → below d out b (W.cell z t))
          where
          Goal : ℕ → Type₀
          Goal d = (t : weight z ≡ d) (b : d ≤ w) → f d b .fst (W.cell z t) ≡ zeroH (k + d)
          high : (i : ℕ) → Goal (i + j)
          high i t b = V.extract (above i b c (W.cell z t)
            ∙ cong (λ y → V.tag (K + i) (g i c .fst y)) (Value.At.Pair.misses range i j β u v t outside)
            ∙ cong (V.tag (K + i)) (IsGroupHom.pres1 (g i c .snd))
            ∙ cong (λ n → V.tag n (zeroH n)) (shift i))
            where
            c : i ≤ w
            c = ≤-trans ≤SumLeft b
            outside : ¬ h ≡ i
            outside eq = wrong (inj-m+ {m = i} (sym (cong (_+ weight v) eq) ∙ sym (addition u v) ∙ t))
