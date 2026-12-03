{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarKronecker where

-- The already constructed normalized-bar cohomology equivalence sends
-- every actual ordered primitive cocycle to exactly the Kronecker
-- function of its count vector. Canonical word representatives give
-- one actual class for each count vector, with diagonal one and all
-- off-diagonal coefficients zero.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (injSuc; isSetℕ)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorStepSelection as Steps
import HopfInvariantOne.Algebra.ExteriorWordCounts as Counts
import HopfInvariantOne.Algebra.ExteriorBarComparisonComputation as Comparison
import HopfInvariantOne.Algebra.ExteriorNormalizedCohomology as Cohomology

module Construction (n : ℕ) where
  module C = Comparison.Construction n
  module W = C.W
  module V = Counts.Construction n
  module H = Cohomology.Construction n

  expected-matches : (q : ℕ) (w : W.Word q) (a : C.Source.Index q)
    → C.expected q w a ≡ V.matches q w (a .fst)
  expected-matches zero tt a = sym (Counts.zero-degree n (a .fst) (a .snd))
  expected-matches (suc q) (i , w) a = descend (Steps.decrement n i (a .fst))
    ∙ cong (Counts.evaluate (V.matches q w)) (Counts.erase-decrement n i (a .fst))
    where
    descend : (m : Maybe (D.Step n (a .fst)))
      → C.gradedEvaluate q a (C.expected q w) m ≡ Counts.evaluate (V.matches q w) (Counts.erase m)
    descend nothing = refl
    descend (just s) = expected-matches q w (s .D.Step.destination , injSuc (s .D.Step.lowers ∙ a .snd))

  coordinate-matches : (q : ℕ) (w : W.Word q) (a : C.Source.Index q)
    → C.coordinate q w a ≡ V.matches q w (a .fst)
  coordinate-matches q w a = C.comparison-computation q w a ∙ expected-matches q w a

  coordinate-diagonal : (q : ℕ) (w : W.Word q) → C.coordinate q w (V.countIndex q w) ≡ true
  coordinate-diagonal q w = coordinate-matches q w (V.countIndex q w) ∙ V.matches-count q w

  coordinate-off-diagonal : (q : ℕ) (w : W.Word q) (a : C.Source.Index q)
    → ¬ a ≡ V.countIndex q w → C.coordinate q w a ≡ false
  coordinate-off-diagonal q w a unequal = coordinate-matches q w a ∙ cases (V.matches q w (a .fst)) refl
    where
    cases : (b : Bool) → V.matches q w (a .fst) ≡ b → V.matches q w (a .fst) ≡ false
    cases false same = same
    cases true same = Empty.rec (unequal (Σ≡Prop (λ x → isSetℕ _ _) (V.matches-sound q w (a .fst) same)))

  class-coordinate : (q : ℕ) (w : W.Word (suc q)) (a : C.Source.Index (suc q))
    → H.equivalence q .fst .fst (W.class q w) a ≡ C.coordinate (suc q) w a
  class-coordinate q w a = refl

  class-diagonal : (q : ℕ) (w : W.Word (suc q))
    → H.equivalence q .fst .fst (W.class q w) (V.countIndex (suc q) w) ≡ true
  class-diagonal q w = class-coordinate q w (V.countIndex (suc q) w) ∙ coordinate-diagonal (suc q) w

  class-off-diagonal : (q : ℕ) (w : W.Word (suc q)) (a : C.Source.Index (suc q))
    → ¬ a ≡ V.countIndex (suc q) w → H.equivalence q .fst .fst (W.class q w) a ≡ false
  class-off-diagonal q w a unequal = class-coordinate q w a ∙ coordinate-off-diagonal (suc q) w a unequal

  basisClass : (q : ℕ) → V.Index (suc q) → H.Cohomology q .fst
  basisClass q a = W.class q (V.representative (suc q) a .fst)

  basis-diagonal : (q : ℕ) (a : V.Index (suc q)) → H.equivalence q .fst .fst (basisClass q a) a ≡ true
  basis-diagonal q a = cong (H.equivalence q .fst .fst (basisClass q a)) (sym (V.represented-index (suc q) a))
    ∙ class-diagonal q (V.representative (suc q) a .fst)

  basis-off-diagonal : (q : ℕ) (a b : V.Index (suc q)) → ¬ a ≡ b
    → H.equivalence q .fst .fst (basisClass q a) b ≡ false
  basis-off-diagonal q a b unequal = class-off-diagonal q (V.representative (suc q) a .fst) b
    (λ same → unequal (sym (same ∙ V.represented-index (suc q) a)))
