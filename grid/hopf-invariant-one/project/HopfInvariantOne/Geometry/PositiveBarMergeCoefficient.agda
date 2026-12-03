{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PositiveBarMergeCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Bool using (true)
import Cubical.Data.List as L
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Eval
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Product
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Test
import HopfInvariantOne.Geometry.RepresentedOperationCategory as Category

-- Compare the bar's raw adjacent-word merge, including an inadmissible
-- concatenation, with multiplication in the stable operation algebra.
module At (k d e : ℕ) (inside : d + e < suc k) where
  private
    module R = Product.At.Realization d e k inside using (correct; output-rep; outer-rep; inner-rep; module K)
    module G = R.K.K using (small; next; agree-degree)
    module U = Eval.Universal (suc k) using (Space; fundamental; generator)
    module C = Eval.Construction U.Space using (Class; homogeneous-word; apply-square)
    module I = Stable.InWindow k d G.small using (on-word)
    module O = Stable.InWindow (k + d) e G.next using (on-word)
    module T = Test.At.Test U.Space (suc (k + d)) using (on-generator; graded)
  coefficient : BasisWord e → BasisWord d → Product.Operations (d + e) .fst
  coefficient a b = Product.At.compose d e (Op.At.Sum.basis e a .fst true) (Op.At.Sum.basis d b .fst true)
  private
    append : ∀ u v x → C.homogeneous-word u (C.homogeneous-word v x) ≡ C.homogeneous-word (u L.++ v) x
    append L.[] v x = refl
    append (h L.∷ u) v x = cong (C.apply-square h) (append u v x)
  output : Product.Operations (d + e) .fst → Category.Hom (suc k) (suc k + (d + e))
  output = R.output-rep
  private
    m = suc (k + d)
    t = m + e
    grade = suc k + (d + e)
    tag : (j : ℕ) → Category.Hom (suc k) j → C.Class
    tag j v = j , v
    uncast : {u j : ℕ} (p : u ≡ j) (v : Category.Hom (suc k) u) →
      Path C.Class (tag j (subst (Category.Hom (suc k)) p v)) (tag u v)
    uncast p v i = p (~ i) , subst-filler (Category.Hom (suc k)) p v (~ i)
    product : (a : Product.Operations e .fst) (b : Product.Operations d .fst) →
      Path C.Class (tag grade (output (Product.At.compose d e a b)))
        (tag t (Category.compose {n = suc k} {m = m} {t = t} (R.outer-rep a) (R.inner-rep b)))
    product a b = cong (tag grade) (R.correct a b)
      ∙ uncast G.agree-degree v
      where
      v : Category.Hom (suc k) t
      v = Category.compose {n = suc k} {m = m} {t = t} (R.outer-rep a) (R.inner-rep b)
    word : (a : BasisWord e) (v : Category.Hom (suc k) m) →
      Path C.Class (tag t (Category.compose {n = suc k} {m = m} {t = t} (R.outer-rep (Op.At.Sum.basis e a .fst true)) v))
        (C.homogeneous-word (a .fst) (tag m v))
    word a v = cong (T.graded v) (O.on-word a) ∙ T.on-generator v (a .fst)
  abstract
    represents : (a : BasisWord e) (b : BasisWord d) → Path C.Class
      (suc k + (d + e) , output (coefficient a b)) (U.generator (a .fst L.++ b .fst))
    represents a b = product (Op.At.Sum.basis e a .fst true) (Op.At.Sum.basis d b .fst true)
      ∙ word a (R.inner-rep (Op.At.Sum.basis d b .fst true))
      ∙ cong (C.homogeneous-word (a .fst)) (I.on-word b)
      ∙ append (a .fst) (b .fst) (suc k , U.fundamental)
