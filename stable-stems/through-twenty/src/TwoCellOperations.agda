{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoCellOperations where

-- Restrict a homogeneous sum of Steenrod operations to any two-cell
-- cofiber in adjacent dimensions. Terms supported below its bottom
-- cell vanish. The finite check inspects the actual rows.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; Bool→Type×; _and_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _<ᵇ_; +-assoc; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (degree)
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
open import SteenrodChains
open import SteenrodBasisCoverage using (True; valid)
open import AdamsTerms using (H; module At)
open import FreeSteenrodLayer using (module Layer)
import SteenrodShift as Move
open IsGroupHom

module AtLayer (P : Profile) (b u : ℕ) where
  module E = Layer P (suc b) using (L; expression; term; fundamental; module C)
  k = b + u
  d = 2 + k
  test : Key → Bool
  test (i # w) = good P u (i # w) and (suc (shift P i) <ᵇ u)

  module Along (f : S₊∙ (suc k) →∙ S₊∙ (suc k)) (z : cofib∙ (fst f) →∙ E.L) where
    private
      C = cofib∙ (fst f)
      h = coHomHom∙ {G = ℤ/2} d z
      module U = Move.On {0} {d} {E.L} {C} (Move.pull z d)
      module R = At.R C
      module V = AbGroupStr (snd (H C d))

      input : (i : ℕ) → suc (shift P i) < u →
        coHomFun∙ (2 + (b + shift P i)) z (E.fundamental i) ≡ 0ₕ∙ _
      input i ok = Cells.At.vanishes k k f (b + shift P i)
        (<→≢ (≤-trans p ≤-sucℕ)) (<→≢ (suc-≤-suc p)) _
        where
        p : 2 + (b + shift P i) ≤ k
        p = subst (_≤ k) (+-suc b (suc (shift P i)) ∙ cong suc (+-suc b (shift P i))) (≤-+ˡ {k = b} ok)

      term : (t : Key) → True (test t) → fst h (E.term u t) ≡ V.0g
      term (i # w) yes = R.faithful d _ _
        (U.word m w (≤-+ˡ {k = 2 + b} (≤-trans ≤-sucℕ (≤-trans ≤-sucℕ ok)))
          (E.fundamental i) d path ≤-refl (E.term u (i # w)) (E.C.actual u (i # w) value)
         ∙ cong (R.Words.evaluate w)
           (cong (fst (R.embed m)) (input i ok) ∙ pres1 (snd (R.embed m)))
         ∙ At.A.unit C w ∙ sym (pres1 (snd (R.embed d))))
        where
        m = 2 + (b + shift P i)
        pair = Bool→Type× (good P u (i # w)) (suc (shift P i) <ᵇ u) yes
        ok : suc (shift P i) < u
        ok = <ᵗ→< (snd pair)
        value = snd (valid P u (i # w) (fst pair))
        path : Reduced.output m w ≡ d
        path = Stable.output-degree m w ∙ sym (+-assoc (2 + b) (shift P i) (degree w))
             ∙ cong (2 + b +_) value

    abstract
      vanishes : (l : Chain) → True (all test l) → fst h (E.expression u l) ≡ V.0g
      vanishes [] _ = pres1 (snd h)
      vanishes (t ∷ l) ok = pres· (snd h) _ _
        ∙ cong₂ V._+_ (term t (fst (Bool→Type× (test t) (all test l) ok)))
            (vanishes l (snd (Bool→Type× (test t) (all test l) ok))) ∙ V.+IdL _

      leading : (t : Key) (l : Chain) → True (all test l) →
        fst h (E.expression u (t ∷ l)) ≡ fst h (E.term u t)
      leading t l ok = pres· (snd h) _ _
        ∙ cong (fst h (E.term u t) V.+_) (vanishes l ok) ∙ V.+IdR _
