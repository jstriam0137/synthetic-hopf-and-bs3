{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenFifthMarked where

-- The two complements from the James comparison are specified
-- using the S⁴ coordinates. Test them directly on S⁵, so the James
-- equivalence is only needed to prove that one of them succeeds.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import StemSeven.FourthStem using (q)
open import OddSphereFiniteness using (module Odd)
open import EightFourComplement using (X; Success; module Select)
open import EightFourReduction using (Q)
open import SplitKernel using (Klein)
open import KleinByKlein using (Model)
open import FourteenSelected using (twenty-one-seven; twenty-three-nine)
open import SeventeenFiveComparison using (A₄; E₄)
open import SeventeenSixExact using (A₅)
open import SeventeenSuspension using (E₃; E²)
open import SeventeenLowMarked using (twenty-three; twenty-one-four)
import EightFourComplement as Exchange
import SeventeenFive as Five
import FiveJames
import FiveFibre
open IsGroupHom

private
  module C = GroupStr (snd A₄)
  post = π'∘∙Hom 20 q
  dec = isFinSet→Discrete (Odd.finite 1 16)
  binary : GroupHom X Q
  binary = (λ x → (fst x , fzero) , (snd x , fzero)) , makeIsGroupHom (λ _ _ → refl)
  project = compGroupHom (compGroupHom binary (GroupEquiv→GroupHom twenty-one-four)) E₄

  module At (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
    module V = Five.At.At.V h p twenty-one-four twenty-three-nine
    module Z = Exchange.At V.q Five.At.bound dec V.boundary V.cover
    success : Success project
    success = Z.success

  module Chosen = Select project Five.At.bound dec (T.map (λ { (h , p) → At.success h p }) FiveJames.extension)

twenty-two-five : GroupEquiv Model A₅
twenty-two-five = Chosen.chart

abstract
  plane : (v : fst Klein) → fst (fst twenty-two-five) (fzero , v) ≡
    fst E² (fst (fst twenty-three) ((fzero , v) , fzero))
  plane v = Chosen.plane v ∙ cong (fst E₄)
    (cong (C._· fst E₃ (fst (fst twenty-three) ((fzero , v) , fzero)))
      (cong (fst post) (pres1 (snd twenty-one-seven)) ∙ pres1 (snd post)) ∙ C.·IdL _)
