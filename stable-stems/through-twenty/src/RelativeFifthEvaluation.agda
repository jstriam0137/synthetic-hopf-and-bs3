{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module RelativeFifthEvaluation where

-- Interpret the cohomology class of the sixth row after pullback
-- along the map of cones determined by a lifted diagram.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import SteenrodChains using (Key; Chain; _#_)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import TwentyRelativeDomain using (Q; test)
open import TwentyRelativeStage using (module M)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import SteenrodShift as Move
import EvaluateLift
import RelativeFifthRow as Row
open IsGroupHom using (pres·; pres1)

module On {X : Pointed₀} (f : X →∙ M.L) where
  private module A = Row.On X using (Values; upper; values)
  pull : A.Values
  pull = A.values (coHomFun∙ 46 f (M.fundamental 0)) (coHomFun∙ 55 f (M.fundamental 2))
    (coHomFun∙ 60 f (M.fundamental 3)) (coHomFun∙ 63 f (M.fundamental 5))

  private
    h = coHomHom∙ {G = ℤ/2} 64 f
    module V = AbGroupStr (snd (H X 64))
    module N = Move.On {0} {64} {M.L} {X} (Move.pull f 64) using (word)
    module R = At.R X using (faithful; word-agrees)
    split : (k : Key) (l : Chain) {a b : fst (H X 64)} →
      fst h (M.term 22 k) ≡ a → fst h (M.expression 22 l) ≡ b → fst h (M.expression 22 (k ∷ l)) ≡ a V.+ b
    split k l p q = pres· (snd h) (M.term 22 k) (M.expression 22 l) ∙ cong₂ V._+_ p q

    final : (k : Key) {a : fst (H X 64)} → fst h (M.term 22 k) ≡ a → fst h (M.expression 22 (k ∷ [])) ≡ a
    final k p = split k [] p (pres1 (snd h)) ∙ V.+IdR _

    tail : Chain → Chain
    tail [] = []
    tail (_ ∷ l) = l

  abstract
    reads : fst h (M.expression 22 test) ≡ A.upper pull
    reads =
      split (5 # (1 ∷ [])) (tail test)
        (R.faithful 64 _ _ (N.word 63 (1 ∷ []) (1 , refl) (M.fundamental 5) 64 refl (0 , refl)
          (M.term 22 (5 # (1 ∷ []))) (M.C.actual 22 (5 # (1 ∷ [])) refl)
          ∙ sym (R.word-agrees 63 (1 ∷ []) (coHomFun∙ 63 f (M.fundamental 5)))))
      (split (3 # (4 ∷ [])) (tail (tail test))
        (R.faithful 64 _ _ (N.word 60 (4 ∷ []) (4 , refl) (M.fundamental 3) 64 refl (0 , refl)
          (M.term 22 (3 # (4 ∷ []))) (M.C.actual 22 (3 # (4 ∷ [])) refl)
          ∙ sym (R.word-agrees 60 (4 ∷ []) (coHomFun∙ 60 f (M.fundamental 3)))))
      (split (2 # (6 ∷ 2 ∷ 1 ∷ [])) (tail (tail (tail test)))
        (R.faithful 64 _ _ (N.word 55 (6 ∷ 2 ∷ 1 ∷ []) (9 , refl) (M.fundamental 2) 64 refl (0 , refl)
          (M.term 22 (2 # (6 ∷ 2 ∷ 1 ∷ []))) (M.C.actual 22 (2 # (6 ∷ 2 ∷ 1 ∷ [])) refl)
          ∙ sym (R.word-agrees 55 (6 ∷ 2 ∷ 1 ∷ []) (coHomFun∙ 55 f (M.fundamental 2)))))
      (split (2 # (8 ∷ 1 ∷ [])) (tail (tail (tail (tail test))))
        (R.faithful 64 _ _ (N.word 55 (8 ∷ 1 ∷ []) (9 , refl) (M.fundamental 2) 64 refl (0 , refl)
          (M.term 22 (2 # (8 ∷ 1 ∷ []))) (M.C.actual 22 (2 # (8 ∷ 1 ∷ [])) refl)
          ∙ sym (R.word-agrees 55 (8 ∷ 1 ∷ []) (coHomFun∙ 55 f (M.fundamental 2)))))
      (split (0 # (12 ∷ 6 ∷ [])) (tail (tail (tail (tail (tail test)))))
        (R.faithful 64 _ _ (N.word 46 (12 ∷ 6 ∷ []) (18 , refl) (M.fundamental 0) 64 refl (0 , refl)
          (M.term 22 (0 # (12 ∷ 6 ∷ []))) (M.C.actual 22 (0 # (12 ∷ 6 ∷ [])) refl)
          ∙ sym (R.word-agrees 46 (12 ∷ 6 ∷ []) (coHomFun∙ 46 f (M.fundamental 0)))))
      (final (0 # (15 ∷ 3 ∷ []))
        (R.faithful 64 _ _ (N.word 46 (15 ∷ 3 ∷ []) (18 , refl) (M.fundamental 0) 64 refl (0 , refl)
          (M.term 22 (0 # (15 ∷ 3 ∷ []))) (M.C.actual 22 (0 # (15 ∷ 3 ∷ [])) refl)
          ∙ sym (R.word-agrees 46 (15 ∷ 3 ∷ []) (coHomFun∙ 46 f (M.fundamental 0))))))))))

module Along {D Y : Pointed₀} (p : D →∙ Y) (θ : Y →∙ Y)
  (o : Spots Q 41 Y) (x : D →∙ State.S.next Q 41 Y o)
  (square : State.S.projection Q 41 Y o ∘∙ x ≡ θ ∘∙ p) where
  private
    module S = State.S Q 41 Y o using (q; projection; next)
    module E = EvaluateLift.At S.q
    module F = E.On p θ x square using (module B; evaluate; restrict)
    module G = Square.At p S.projection x θ (λ u → cong (λ z → fst z u) (sym square))

  values = On.pull F.evaluate

  abstract
    connecting : (e : fst (H S.next 63)) → E.Boundary 63 e (M.expression 22 test) →
      Row.On.upper F.B.Cofiber values ≡ fst (LES.Sequence.connecting p ℤ/2 63) (coHomFun∙ 63 x e)
    connecting e z = sym (On.reads F.evaluate)
      ∙ sym (Exact.Functor.compose ℤ/2 64 G.map E.E.evaluation (M.expression 22 test))
      ∙ cong (coHomFun∙ 64 G.map) z ∙ G.In.connecting-square ℤ/2 63 e

    restriction : (i : M.Idx) → coHomFun∙ (suc (M.m i)) F.B.quotient
      (coHomFun∙ (suc (M.m i)) F.evaluate (M.fundamental (fst i))) ≡ ∣ o i ∘∙ θ ∣₂
    restriction i = F.restrict (suc (M.m i)) (M.fundamental (fst i))
      ∙ cong (coHomFun∙ (suc (M.m i)) θ) (cong (coHomFun∙ (suc (M.m i)) S.q) (M.reads i))
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc (M.m i))) refl)
