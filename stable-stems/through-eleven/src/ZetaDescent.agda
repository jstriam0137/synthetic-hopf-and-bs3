{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ZetaDescent where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isSurjective; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compSurjective; isPropIsSurjective; GroupEquiv→GroupHom)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Third using (third-stem)
open import SuspensionComposition using (iterate)
open import TenthKernels using (module K₈; module K₉; module K₁₀)
open import TenthSuspensions using (module Eleven)
open import TenthDetection using (module Whitehead; extra)
open import ElevenHighKernel using (E₉; E₁₀; A₉; A₁₀; A₁₁)
open import ElevenSevenKernel using (E₈; seven; E₇; double; injective)
open import EleventhDescent using (E₆; onto-six)
open import OctonionicSquare using (module Tenth)
import JamesSuspension as James
import ZetaTail
open IsGroupHom

-- A full-order Whitehead column in one diagonal makes
-- the next diagonal surjective. No size hypothesis in stem 11.
private
  module Eight = James.Next 6 16
  module Nine = James.Next 7 17
  module Ten = James.Next 8 18
  module R₈ = Eight.InRange (4 , refl) (3 , refl)
  module R₉ = Nine.InRange (6 , refl) (5 , refl)
  module R₁₀ = Ten.InRange (8 , refl) (7 , refl)
  module P = Tenth.FullOrder extra
  module C = K₈.C
  module Second = Chart 1 _ (second-stem 13)
  module First = Chart 1 _ (first 16)

  abstract
    full : isInjective Eight.attaching
    full x p = sym (C.generates x) ∙ cong (λ (i : Fin 24) → pos (fst i) ℤ[ π'Gr 17 (S₊∙ 15) ]· C.generator)
      (P.Order.mono {x = invEq (fst (third-stem 10)) x} {y = 0 , tt}
        (sym (homPresℤ· Eight.attaching C.generator (pos (fst (invEq (fst (third-stem 10)) x))))
          ∙ cong (fst Eight.attaching) (C.generates x) ∙ p))

abstract
  onto-eight : isSurjective E₈
  onto-eight = R₈.onto full

  onto-nine : isSurjective E₉
  onto-nine = R₉.from-kernel Second.bound K₉.u (K₉.killed K₉.C.generator) Whitehead.nine-nonzero

  onto-ten : isSurjective E₁₀
  onto-ten = R₁₀.from-kernel First.bound K₁₀.u (K₁₀.killed K₁₀.C.generator) Whitehead.ten-nonzero

  onto-double : isSurjective double
  onto-double = compSurjective E₇ E₈
    (λ x → T.∣ invEq (fst seven) x , secEq (fst seven) x ∣₁) onto-eight

  onto-six-nine : isSurjective (iterate 16 5 3)
  onto-six-nine = compSurjective E₆ double onto-six onto-double

  onto-nine-eleven : isSurjective (iterate 19 8 2)
  onto-nine-eleven = compSurjective E₉ E₁₀ onto-nine onto-ten
