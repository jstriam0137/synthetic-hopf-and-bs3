{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarWordExtensionLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc; ≤-+ˡ)
open import Cubical.Data.Bool using (true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as Action
import HopfInvariantOne.Geometry.FreeBarPrefixEvaluation as Eval
import HopfInvariantOne.Geometry.FreeBarInitialFaceProduct as First
import HopfInvariantOne.Geometry.BarExtensionTaggedCoefficient as Tagged
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tag
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Alg
import HopfInvariantOne.Geometry.StableReducedOperationAction as Actual
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Params

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module E = Ext.At range s k w ample X using (Values; H; module In)
  module By (values : E.Values) (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) where
    private
      e = suc a
      r = e + t
      bθ = Op.At.Sum.basis e θ .fst true
      module T = Bar.In range r using (free-leading; positive-leading)
      module S = Bar.In range t using (free-leading; unit-leading; positive-leading)
      module Act = Action.At range a θ t using (action; on-unit; on-positive; merge)
      module O = Eval.At.In.InDegree range s k w ample X values a θ t ok using (operate; shift; stable; tail-fits)
      module L = E.In values t O.tail-fits using (extension; on-unit)
      module R = E.In values r ok using (extension)
      module V = Tag.On X using (H; Total; tag; apply; cast; extract; arguments; coefficients; composite)
      module B = G.In.At range (suc s) t using (module P; module Sum; lists)
      lhs = compGroupHom (Act.action s) R.extension
      rhs = compGroupHom L.extension O.operate
      module C = Test.At.Into range s t (E.H r) lhs rhs using (OnGenerators; OnPositive; complete; word)
      units : C.OnGenerators
      units z = cong (R.extension .fst) (Act.on-unit s z) ∙ Eval.At.In.computes range s k w ample X values a θ t ok z
        ∙ sym (cong (O.operate .fst) (L.on-unit z))
      module Cell (q : B.P.Profile) where
        private
          module P = Params.Cell s k w ample t O.tail-fits q using (t; e; fits; stable)
          f = P.e
          u = P.t
          module M = First.At.In.Cell range s t a θ q using (p; computes; module M; tail)
          module U = Tagged.At.In.Cell range s k w ample X values t O.tail-fits q using (tail; on-word)
          module D = Tagged.At.In.Cell range s k w ample X values r ok M.p using (evaluates)
          f≤t : f ≤ t
          f≤t = subst (f ≤_) (q .snd) ≤SumLeft
          total : f + e < suc (k + u)
          total = suc-≤-suc (≤-trans (subst (_≤ r) (sym (+-comm f e)) (≤-+ˡ {k = e} f≤t)) (≤-trans ok (≤-trans ample ≤SumLeft)))
          outer : e < suc ((k + u) + f)
          outer = suc-≤-suc (≤-trans ≤SumLeft (≤-trans ok (≤-trans ample (≤-trans ≤SumLeft ≤SumLeft))))
          combined : e + f < suc (k + u)
          combined = subst (_< suc (k + u)) (+-comm f e) total
        agrees : (β : BasisWord f) (l : Basis.Labels M.tail) → lhs .fst (S.positive-leading s .fst (C.word q (β , l))) ≡
          rhs .fst (S.positive-leading s .fst (C.word q (β , l)))
        agrees β l = V.extract (start ∙ sym finish)
          where
          z : Bar.In.B range t (suc s) .fst
          z = C.word q (β , l)
          bβ : Op.At.Free f .fst
          bβ = Op.At.Sum.basis f β .fst true
          v : E.H u .fst
          v = values u P.fits .fst (U.tail l)
          common : V.Total
          common = V.apply (k + u) (e + f) combined (M.M.coefficient θ β) v
          tagged : T.free-leading s .fst → V.Total
          tagged x = V.tag (k + r) (R.extension .fst x)
          start : Path V.Total (k + r , lhs .fst (S.positive-leading s .fst z)) common
          start = cong tagged (Act.on-positive s z ∙ cong (T.positive-leading s .fst) (M.computes β l))
            ∙ D.evaluates (M.M.coefficient θ β) l P.fits combined
          raised : V.H ((k + t) + e)
          raised = Actual.At.On.action (k + t) e O.stable bθ X .fst (L.extension .fst (S.positive-leading s .fst z))
          finish : Path V.Total (k + r , rhs .fst (S.positive-leading s .fst z)) common
          finish = sym (V.cast O.shift raised) ∙ V.arguments (U.on-word β l P.fits P.stable) e O.stable outer bθ
            ∙ V.composite (k + u) f e total P.stable outer bβ bθ v
            ∙ V.coefficients (+-comm f e) (k + u) total combined (Alg.At.compose f e bθ bβ) v
    abstract
      linear : (x : S.free-leading s .fst) → R.extension .fst (Act.action s .fst x) ≡ O.operate .fst (L.extension .fst x)
      linear = C.complete units (λ q l → Cell.agrees q (l .fst) (l .snd))
