{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenSixths where

-- The two ambiguities in π₁₆(S⁵) disappear after multiplication by six.
-- Tripling fixes the cubic root, then doubling kills the entire kernel
-- of stabilization. This gives actual coordinates on both groups of
-- elements killed by 84, compatible with suspension on the cyclic axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import KleinKernel using (Klein)
open import EleventhDescent using (A; B; E₅)
open import ElevenStability using (Stable; stabilize; onto)
open import ElevenComplete using (Root; roots; generator)
open import ElevenCanonical using (candidate)
open import ElevenTriples using (diagonal; common)
import ElevenComplete
import ElevenFive
import ElevenLowExponent
import SixthSplitting
import SixthChoice
import CyclicSubgroup
import MarkedLift

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd Stable)
  ca = π'-comm 14 {A = S₊∙ 5}
  cb = π'-comm 15 {A = S₊∙ 6}
  cy = π'-comm 22 {A = S₊∙ 13}
  C = ℤGroup/_
  j : GroupHom Klein A
  fst j k = fst (fst (fst ElevenFive.kernel) k)
  snd j = makeIsGroupHom λ k l → cong fst (IsGroupHom.pres· (snd ElevenFive.kernel) k l)

  opaque
    two : (k : fst Klein) → Period 2 Klein k
    two ((0 , _) , (0 , _)) = refl
    two ((0 , _) , (1 , _)) = refl
    two ((1 , _) , (0 , _)) = refl
    two ((1 , _) , (1 , _)) = refl

    kill : (x : fst A) → isInKer stabilize x → Period 2 A x
    kill x p = cong (pos 2 ℤ[ A ]·_) (sym (cong fst (secEq (fst ElevenFive.kernel) (x , p))))
      ∙ send {n = 2} j (invEq (fst ElevenFive.kernel) (x , p)) (two _)

    klein : (k : fst Klein) → Period 84 Klein k
    klein k = multiply Klein k 42 2 ∙ cong (pos 42 ℤ[ Klein ]·_) (two k) ∙ rUnitℤ· Klein _

    four : (i : fst (C 4)) → Period 84 (C 4) i
    four i = multiply (C 4) i 21 4
      ∙ cong (pos 21 ℤ[ C 4 ]·_) (Chart.period 3 (C 4) idGroupEquiv i) ∙ rUnitℤ· (C 4) _

  module Double = MarkedLift.Descend stabilize onto (Torsion.scale A ca 2) kill

transfer : GroupHom Stable A
transfer = Double.hom

opaque
  doubles : (x : fst A) → fst transfer (fst stabilize x) ≡ pos 2 ℤ[ A ]· x
  doubles = Double.along

  projects : (y : fst Stable) → fst stabilize (fst transfer y) ≡ pos 2 ℤ[ Stable ]· y
  projects y = T.rec (Y.is-set _ _) (λ { (x , p) →
    cong (fst stabilize) (cong (fst transfer) (sym p) ∙ doubles x)
      ∙ homPresℤ· stabilize x (pos 2) ∙ cong (pos 2 ℤ[ Stable ]·_) p }) (onto y)

ω : fst A
ω = fst transfer diagonal

SixthRoot = Σ[ z ∈ fst A ] pos 6 ℤ[ A ]· z ≡ ω

opaque
  sixth : (w : Root) → (z : fst A) → fst stabilize z ≡ generator candidate w →
    pos 6 ℤ[ A ]· z ≡ ω
  sixth w z p = multiply A z 2 3 ∙ sym (doubles _)
    ∙ cong (fst transfer) (homPresℤ· stabilize z (pos 3)
      ∙ cong (pos 3 ℤ[ Stable ]·_) p ∙ common w)

  roots₆ : T.∥ SixthRoot ∥₁
  roots₆ = T.rec T.squash₁ (λ w → T.map (λ { (z , p) → z , sixth w z p })
    (onto (generator candidate w))) roots

  period : Period 84 A ω
  period = T.rec (X.is-set _ _) (λ { (z , p) → cong (pos 84 ℤ[ A ]·_) (sym p)
    ∙ sym (multiply A z 84 6) ∙ ElevenLowExponent.five z }) roots₆

private
  module Axis = CyclicSubgroup.Factor 82 5 503 refl Stable cy (fst stabilize ω)

  opaque
    extend : T.∥ Axis.Extension ∥₁
    extend = T.map (λ w → ElevenComplete.chart candidate w ,
      cong (pos 6 ℤ[ Stable ]·_) (ElevenComplete.one candidate w)
        ∙ multiply Stable (generator candidate w) 2 3
        ∙ cong (pos 2 ℤ[ Stable ]·_) (common w) ∙ sym (projects diagonal)) roots

  module S = Axis.Marked extend

module Five = Torsion A ca 84
module Six = Torsion B cb 84
module Quotient = Torsion Stable cy 84

stable : GroupEquiv (C 84) Quotient.group
stable = S.chart

stable-mark : fst (fst (fst stable) fone) ≡ fst stabilize ω
stable-mark = S.mark

private
  module U = MarkedLift.Restricted ca cy stabilize ElevenFive.kernel 82 klein
  module V = MarkedLift.Restricted cb cy SixthSplitting.up SixthChoice.Split.kernel 82 four

module OnFive = U.AtMark stable ω period (sym stable-mark)
module OnSix = V.AtMark stable (fst E₅ ω) (send {n = 84} E₅ ω period) (sym stable-mark)

five : GroupEquiv (DirProd Klein (C 84)) Five.group
five = OnFive.chart

six : GroupEquiv (DirProd (C 4) (C 84)) Six.group
six = OnSix.chart
