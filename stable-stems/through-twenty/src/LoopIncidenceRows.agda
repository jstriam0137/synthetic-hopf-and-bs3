{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopIncidenceRows where

-- Reading a full row of the Adams resolution on a chosen loop family.
-- This comparison works for arbitrary lists of homogeneous words.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-refl; ≤SumLeft)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
open import BinaryChainEvaluation using (module Sum; hom)
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsTerms using (H; module At)
import SteenrodShift as Shift
open import SteenrodTransport using (suspend)
import LoopIncidence

module Along {X L U : Pointed₀} (q : X →∙ L) (v : Susp∙ (typ U) →∙ L)
  (P : Profile) (b : ℕ)
  (x : (i : ℕ) → fst (H L (2 + b + shift P i)))
  (y : (i : ℕ) → fst (H U (suc b + shift P i))) where
  module A = LoopIncidence.Along {U = U} q v
  open A public using (j; module E; module D; module S)
  module B = At.Classes L P (suc b) x
  module C = At.Classes U P b y

  RowsAgree : Type
  RowsAgree = (i : ℕ) → i < count P → coHomFun∙ (2 + b + shift P i) v (x i)
    ≡ fst (S.up (suc b + shift P i) {A = U}) (y i)

  module Given (p : RowsAgree) (u : ℕ) where
    private
      d = suc b + u
      V = Susp∙ (typ U)
      module R = At V
      module P₀ = Shift.On {0} {suc d} {L} {V} (Shift.pull v (suc d)) using (word)
      module S₀ = Shift.On {1} {d} {U} {V} (suspend U d) using (word)
      pull = coHomHom∙ {G = ℤ/2} (suc d) v
      up = S.up d {A = U}

      abstract
        agrees : (t : Key) → True (good P u t) → fst pull (B.term u t) ≡ fst up (C.term u t)
        agrees (i # w) g = R.R.faithful (suc d) _ _
          (P₀.word (suc m) w ok′ (x i) (suc d) path′ ≤-refl (B.term u (i # w)) (B.actual u (i # w) wt)
            ∙ cong (R.R.Words.evaluate w) (cong (fst (R.R.embed (suc m))) (p i (fst (valid P u (i # w) g))))
            ∙ sym (S₀.word m w ok (y i) d path ≤-refl (C.term u (i # w)) (C.actual u (i # w) wt)))
          where
          m : ℕ
          m = suc b + shift P i
          wt : shift P i + degree w ≡ u
          wt = snd (valid P u (i # w) g)
          path : output m w ≡ d
          path = Stable.output-degree m w ∙ sym (+-assoc (suc b) (shift P i) (degree w))
            ∙ cong (suc b +_) wt
          path′ : output (suc m) w ≡ suc d
          path′ = Stable.output-degree (suc m) w ∙ sym (+-assoc (2 + b) (shift P i) (degree w))
            ∙ cong (2 + b +_) wt

          ok : m ≤ d
          ok = subst (m ≤_) (sym (Stable.output-degree m w) ∙ path) ≤SumLeft
          ok′ : suc m ≤ suc d
          ok′ = subst (suc m ≤_) (sym (Stable.output-degree (suc m) w) ∙ path′) ≤SumLeft

    abstract
      calculate : (r : Chain) → True (all (good P u) r)
        → fst pull (B.expression u r) ≡ fst up (C.expression u r)
      calculate r g = hom pull (B.term u) r
        ∙ Sum.on (H V (suc d)) _ _ (good P u) agrees r g
        ∙ sym (hom up (C.term u) r)

      reads : (z : fst (H (fiber∙ q) d)) (r : Chain) → True (all (good P u) r) →
        coHomFun∙ (suc d) E.evaluation (B.expression u r) ≡ fst (D.connecting d) z →
        coHomFun∙ d j z ≡ C.expression u r
      reads z r g eq = S.up-injective d {A = U} {x = coHomFun∙ d j z} {y = C.expression u r}
        (A.reads d z (B.expression u r) eq ∙ calculate r g)
