{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenBinaryChart where

-- The remaining input is the nonvanishing of 12σ′σ₁₄. We mark
-- the order-eight generator by 3σ′σ₁₄ and assemble the odd summand
-- separately, so the binary chart contains no hidden choice of sign.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import SevenRestriction using (encode; u; letter; one)
open import FourteenthSixDescent using (A₇)
open import FourteenthDescent using (A₈)
open import SevenBinaryBound
open import FourteenthHopfAxis using (axis)
open import MarkedSeventh using (seventh-stem)
import StemSeven.CoprimeSplit as CRT
import OctonionicSplitting
import JamesCupLift
import FourteenFifthBounds as F
import SevenThirdChart
import SevenBinaryHopf
import Cubical.Foundations.Equiv
import EighthClassification
import EightFourChart as C
open IsGroupHom

Live = ¬ Period 12 A₇ axis
binary : fst A₇ → fst Binary
binary x = pos 3 ℤ[ A₇ ]· x , sym (multiply A₇ x 8 3) ∙ exponent x
first = binary axis
G₇ = DirProd C.P.C (ℤGroup/ 3)
G₈ = DirProd (ℤGroup/ 240) G₇

private
  module A = GroupStr (snd Binary)
  module Cup = JamesCupLift.At 4 using (Agreement; James; extension)
  module Split = CRT.On A₇ (π'-comm 19 {A = S₊∙ 7})
  module Top = SevenThirdChart.At F.nine using (chart)

  abstract
    order : Period 8 Binary first
    order = kerGroup≡ Eight.scale (homPresℤ· include first (pos 8) ∙ snd first)
    live : Live → ¬ Period 4 Binary first
    live l t = l (multiply A₇ axis 4 3 ∙ sym (homPresℤ· include first (pos 4)) ∙ cong fst t)

  module AtHopf (h : Cup.James) (p : Cup.Agreement encode u h) where
    open At h p
    χ = compGroupHom include R.read
    abstract
      kernel : (x : fst Binary) → Period 2 Binary x → isInKer χ x
      kernel x t = cong fst (cong (Cubical.Foundations.Equiv.invEq (fst (EighthClassification.eighth-stem 3)))
        (SevenBinaryHopf.At.kernel h p (fst x) (sym (homPresℤ· include x (pos 2)) ∙ cong fst t)))
        ∙ cong fst (pres1 (snd (Cubical.Algebra.Group.MorphismProperties.invGroupEquiv
          (EighthClassification.eighth-stem 3))))

      dead : isInKer χ first
      dead = homPresℤ· R.read axis (pos 3)
        ∙ cong (pos 3 ℤ[ ℤGroup/ 2 ]·_) (cong fst R.axis)

      complete : Live → T.∥ C.Mark Binary first ∥₁
      complete l = T.rec T.squash₁ (λ { (v , t) →
        C.At.chart comm χ kernel bound small first order (live l) dead (binary v)
          (λ q → fzero≠fone {k = 0} (sym q ∙ homPresℤ· R.read v (pos 3)
            ∙ cong (pos 3 ℤ[ ℤGroup/ 2 ]·_) (cong fst t))) }) R.lift-first

abstract
  marked : Live → T.∥ C.Mark Binary first ∥₁
  marked l = T.rec T.squash₁ (λ { (h , p) → AtHopf.complete h p l }) (Cup.extension encode one u letter)

  seven : Live → T.∥ GroupEquiv G₇ A₇ ∥₁
  seven l = T.rec T.squash₁ (λ { (e , _) → T.map (λ d →
    compGroupEquiv (CRT.product e d)
      (compGroupEquiv (Split.Split.equivalence 8 3 (inverse 8 3 3 1 refl)) (Split.full 24 exponent)))
    Top.chart }) (marked l)

  eight : Live → T.∥ GroupEquiv G₈ A₈ ∥₁
  eight l = T.map (λ d → compGroupEquiv (CRT.product (seventh-stem 6) d)
    (OctonionicSplitting.splitting 20)) (seven l)
