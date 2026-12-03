{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarExtensionTaggedCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (secEq)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc; isProp≤)
open import Cubical.Data.Bool using (true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Extend
import HopfInvariantOne.Geometry.BoundedBarCoefficientEvaluation as Coeff
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tag
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Free
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Alg
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module E = Extend.At range s k w ample X using (Values; module In)
  module In (values : E.Values) (r : ℕ) (b : r ≤ w) where
    private
      module P = Free.In range r using (positive-leading)
      module B = G.In.At range (suc s) r using (module P; lists; module Sum)
      module Ex = E.In values r b using (extension; module Cell)
      module V = Tag.On X using (H; Total; apply; cast; tag)
    module Cell (q : B.P.Profile) where
      private
        module D = Ex.Cell q using (e; t; tail-profile)
        module T = G.In.At range s D.t using (lists; module Sum)
        σ = G.In.slot range (q .fst F.zero)
        module U = Basis.Head.R.B σ using (equivalence)
        module C (l : Basis.Labels (T.lists D.tail-profile)) = Coeff.At.In.Cell.Tail range s k w ample X values r b q l using (computes)
        u = D.t
        d = D.e
        fits : u ≤ w
        fits = ≤-trans (subst (u ≤_) (q .snd) ≤SumRight) b
        stable : d < suc (k + u)
        stable = suc-≤-suc (≤-trans (subst (d ≤_) (q .snd) ≤SumLeft) (≤-trans b (≤-trans ample ≤SumLeft)))
        shift : (k + u) + d ≡ k + r
        shift = sym (+-assoc k u d) ∙ cong (k +_) (+-comm u d ∙ q .snd)
      tail : Basis.Labels (T.lists D.tail-profile) → T.Sum.Total .fst
      tail l = T.Sum.basis D.tail-profile .fst (Basis.axis (T.lists D.tail-profile) l)
      element : (β : Alg.Operations d .fst) → Basis.Labels (T.lists D.tail-profile) → Free.In.free-leading range r s .fst
      element β l = P.positive-leading s .fst (B.Sum.basis q .fst (U.equivalence .fst .fst β ⊗ Basis.axis (T.lists D.tail-profile) l))
      abstract
        evaluates : (β : Alg.Operations d .fst) (l : Basis.Labels (T.lists D.tail-profile)) (inside : u ≤ w) (small : d < suc (k + u)) →
          Path V.Total (k + r , Ex.extension .fst (element β l)) (V.apply (k + u) d small β (values u inside .fst (tail l)))
        evaluates β l inside small = cong (V.tag (k + r)) (C.computes l β) ∙ sym (V.cast shift (Act.At.On.action (k + u) d stable β X .fst (values u fits .fst (tail l))))
          ∙ cong₂ (λ st ok → V.apply (k + u) d st β (values u ok .fst (tail l))) (isProp≤ stable small) (isProp≤ fits inside)
        on-word : (β : BasisWord d) (l : Basis.Labels (T.lists D.tail-profile)) (inside : u ≤ w) (small : d < suc (k + u)) →
          let v = P.positive-leading s .fst (B.Sum.basis q .fst (Basis.axis (B.lists q) (β , l))) in
          Path V.Total (k + r , Ex.extension .fst v) (V.apply (k + u) d small (Op.At.Sum.basis d β .fst true) (values u inside .fst (tail l)))
        on-word β l inside small = cong (λ (y : Bar.Slot.R.H σ .fst) → V.tag (k + r) (Ex.extension .fst (P.positive-leading s .fst (B.Sum.basis q .fst (y ⊗ Basis.axis (T.lists D.tail-profile) l)))))
            (sym (cong (U.equivalence .fst .fst) (sym (Basis.Head.coordinate σ β)) ∙ secEq (U.equivalence .fst) _))
          ∙ evaluates (Op.At.Sum.basis d β .fst true) l inside small
