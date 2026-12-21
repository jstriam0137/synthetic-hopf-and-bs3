{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenRootChart where

-- Any sixth root of ω determines full charts on S⁵, S⁶ and the stable
-- stem, with corresponding generators. Conversely the S⁵ chart alone
-- suffices to select a root. Neither direction calls for a stable mark.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import EleventhDescent using (A; B; E₅)
open import ElevenStability using (Stable; stabilize)
open import ElevenCanonical using (candidate)
open import ElevenSixths using (ω; SixthRoot; roots₆; stable; stable-mark)
import ElevenComplete
import ElevenFive
import ElevenLowExponent
import SixthSplitting
import SixthChoice
import CyclicRoot
import MarkedLift

module From (r : SixthRoot) where
  z : fst A
  z = fst r

  private
    module C = CyclicRoot.Root (π'-comm 22 {A = S₊∙ 13}) 6 14 82 502 refl refl
      stable (fst stabilize z) (sym (homPresℤ· stabilize z (pos 6))
        ∙ cong (fst stabilize) (snd r) ∙ sym stable-mark)
    module D = C.Complete (T.map (ElevenComplete.chart candidate) ElevenComplete.roots)

  quotient : GroupEquiv (ℤGroup/ 504) Stable
  quotient = D.chart

  module Five = MarkedLift.Split (π'-comm 14 {A = S₊∙ 5}) stabilize
    ElevenFive.kernel 502 quotient z (ElevenLowExponent.five z) (sym D.mark)
  module Six = MarkedLift.Split (π'-comm 15 {A = S₊∙ 6}) SixthSplitting.up
    SixthChoice.Split.kernel 502 quotient (fst E₅ z) (ElevenLowExponent.six _) (sym D.mark)

  five : GroupEquiv ElevenFive.Factors A
  five = Five.chart

  six : GroupEquiv SixthSplitting.Factors B
  six = Six.chart

  mark : fst (fst quotient) fone ≡ fst stabilize z
  mark = D.mark

open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; idIso)
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Data.Sigma using (prodIso)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·; discreteFin)
open import Cubical.Relation.Nullary using (EquivPresDiscrete)

private
  labels : Iso (fst ElevenFive.Factors) (Fin 2016)
  labels = compIso (prodIso (Iso-Fin×Fin-Fin· {2} {2}) idIso) (Iso-Fin×Fin-Fin· {4} {504})

opaque
  from-chart : GroupEquiv ElevenFive.Factors A → SixthRoot
  from-chart e = SixthChoice.select {n = 2016}
    (compEquiv (invEquiv (isoToEquiv labels)) (fst e))
    (EquivPresDiscrete (compEquiv (invEquiv (isoToEquiv labels)) (fst e))
      (discreteFin {2016}))
    (pos 6 ℤ[ A ]·_) ω roots₆
