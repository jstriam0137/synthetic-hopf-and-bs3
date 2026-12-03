{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeBarWordOnTape where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Bit
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarExtensionTaggedCoefficient as Axis
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tagged
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Operations
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
open import HopfInvariantOne.Continuation.ProductWords as Typed using (Tape; cons; profile; weight)

module At (range : G.Cutoffs) (p K w : ℕ) (large : w ≤ K) (X : Pointed₀) where
  private
    module B = Bar.In range using (B; positive-leading)
    module W = Typed.At range using (cell; labels)
    module V = Word.At range p K w large X
    module T = Tagged.On X using (H; Total; tag; apply)
  module From (v : V.Values) (a : ℕ) (θ : BasisWord (suc a)) (u : Tape p) (d : ℕ)
    (q : weight (cons a θ u) ≡ d) (b : d ≤ w) (c : weight u ≤ w) (stable : suc a < suc (K + weight u)) where
    private
      e = suc a
      h = weight u
      θ′ = Operations.At.Sum.basis e θ .fst true
      z = W.cell (cons a θ u) q
      x = W.cell u refl
      include = B.positive-leading d p
      ext = V.In.extension v d b
      act = Act.At.On.action (K + h) e stable θ′ X
      module A = Axis.At.In.Cell range p K w large X v d b (profile (cons a θ u) , q)
      align = cong (K +_) (sym q ∙ +-comm e h) ∙ +-assoc K h e
      zeroH : (n : ℕ) → T.H n
      zeroH n = AbGroupStr.0g (coHomRedGr (suc n) ℤ/2 X .snd)
      zero-grade : ∀ {i j} → i ≡ j → Path T.Total (i , zeroH i) (j , zeroH j)
      zero-grade s = cong (λ n → T.tag n (zeroH n)) s
    word : T.tag (K + d) (ext .fst (include .fst z)) ≡ T.apply (K + h) e stable θ′ (v h c .fst x)
    word = A.on-word θ (W.labels u) c stable
    scaled : (bit : Bool) →
      T.tag (K + d) (ext .fst (include .fst (Bit.Scalar.scale (B.B d (suc p)) bit z))) ≡
      T.apply (K + h) e stable θ′ (v h c .fst (Bit.Scalar.scale (B.B h p) bit x))
    scaled true = word
    scaled false = cong (T.tag (K + d))
        (cong (ext .fst) (IsGroupHom.pres1 (include .snd)) ∙ IsGroupHom.pres1 (ext .snd))
      ∙ zero-grade align
      ∙ sym (cong (T.tag ((K + h) + e))
        (cong (act .fst) (IsGroupHom.pres1 (v h c .snd)) ∙ IsGroupHom.pres1 (act .snd)))
    vanishes : v h c .fst x ≡ zeroH (K + h) → ext .fst (include .fst z) ≡ zeroH (K + d)
    vanishes eq = Tagged.On.extract X (word ∙ cong (T.tag ((K + h) + e))
      (cong (act .fst) eq ∙ IsGroupHom.pres1 (act .snd)) ∙ zero-grade (sym align))
