{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySevenIntegral where

-- Integral stem-twenty charts on S⁷, S⁸ and S⁹, fixed by a single
-- choice of stable order-eight lift. The two suspensions preserve
-- the cyclic coordinate. The second axis on S⁸ is the James commutator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Fin.Base using (fone; fzero)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import TwentyEightNine using (pair; module Low; module High; E₇; E₈)
open IsGroupHom
open import ChosenCharts using (C; _⊕_)
open import TwentySeventhLong using (A₇; A₈; A₉; module From)
open import TwentyNinthFourth using (Fourth; high; exists)
import TwentyMiddleSizes as Upper
import TwentyCyclicFactors as F
import TwentySeventhTernary as T₇
import TwentyEighthTernary as T₈
import TwentyNinthTernary as T₉

module With (v : fst A₉) (p : Fourth (fst high v)) where
  module B = From v p
  module L = F.S₇ Upper.seven B.seven
  module M = F.S₈ Upper.eight B.eight
  module N = F.S₉ Upper.nine B.nine

  open L public using () renaming (chart to seven)
  open M public using () renaming (chart to eight)
  open N public using () renaming (chart to nine)

  abstract
    cubic-seven : fst (fst L.table) (fzero , fone) ≡ T₇.generator
    cubic-seven = L.three fone ∙ T₇.marked

    cubic-eight : fst (fst M.table) (fzero , fone , fzero) ≡ T₈.suspended
    cubic-eight = M.three (fone , fzero) ∙ T₈.first

    other-eight : fst (fst M.table) (fzero , fzero , fone) ≡ T₈.commutator
    other-eight = M.three (fzero , fone) ∙ T₈.second

    cubic-nine : fst (fst N.table) (fzero , fone) ≡ T₉.generator
    cubic-nine = N.three fone ∙ T₉.marked

  private
    module G = GroupStr (snd A₇)
    module H = GroupStr (snd A₈)
    module K = GroupStr (snd A₉)
    u = fst (fst B.nine) fone
    w = fst (fst B.eight) fone
    abstract
      link : fst E₇ B.generator ≡ fst w
      link = cong fst (sym (retEq (fst (High.step 3)) (fst (fst (Low.step 3))
        (fst (fst B.seven) fone))) ∙ cong (invEq (fst (High.step 3))) (secEq (fst (pair 3)) u))

  abstract
    first : fst (fst seven) fone ≡ B.generator G.· T₇.generator
    first = cong (fst (fst L.table)) F.CRT.at-one
      ∙ L.value fone fone ∙ cong (B.generator G.·_) T₇.marked

    middle : fst (fst eight) (fone , fzero) ≡ fst w H.· T₈.suspended
    middle = cong (λ z → fst (fst M.table) (fst z , snd z , fzero)) F.CRT.at-one
      ∙ M.value fone (fone , fzero) ∙ cong (fst w H.·_) T₈.first

    last : fst (fst nine) fone ≡ fst u K.· T₉.generator
    last = cong (fst (fst N.table)) F.CRT.at-one
      ∙ N.value fone fone ∙ cong (fst u K.·_) T₉.marked

    suspend-seven : fst E₇ (fst (fst seven) fone) ≡ fst (fst eight) (fone , fzero)
    suspend-seven = cong (fst E₇) first ∙ pres· (snd E₇) B.generator T₇.generator
      ∙ cong (H._· T₈.suspended) link ∙ sym middle

    suspend-eight : fst E₈ (fst (fst eight) (fone , fzero)) ≡ fst (fst nine) fone
    suspend-eight = cong (fst E₈) middle ∙ pres· (snd E₈) (fst w) T₈.suspended
      ∙ cong (K._· T₉.generator) (cong fst (secEq (fst (High.step 3)) u)) ∙ sym last

abstract
  -- These two intermediate existence results are used to detect the
  -- image of the Hopf map on S⁷ and bound the exponent on S⁹.
  twenty-seven-seven : T.∥ GroupEquiv (C 24) A₇ ∥₁
  twenty-seven-seven = T.map (λ { (v , p) → With.seven v p }) exists

  twenty-nine-nine : T.∥ GroupEquiv (C 24) A₉ ∥₁
  twenty-nine-nine = T.map (λ { (v , p) → With.nine v p }) exists
