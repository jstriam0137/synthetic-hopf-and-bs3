{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenThirteenChart where

-- The two James kernels each have to be nontrivial. Killing
-- either one would compress the four Hopf values to two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Data.Fin.Properties using (pigeonhole)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import ChosenCharts using (C; _⊕_)
open import EighthClassification using (eighth-stem; Klein)
open import MarkedSixth using (sixth-stem)
open import WhiteheadReadout using (module TwoCases)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Data.Int.Base using (pos)
open import MarkedSeventh using (seventh-stem)
open import FiniteKernelLift using (chart)
open import NineteenThirteenQuotient
open import NineteenMiddleColumns using (A₁₃; A₁₄; E₁₃; E₁₄; module Fourteen)
open import NineteenUpperSizes using (P₁₄; P₁₃; S; wσ; period; module X; module Seventh)
import NineteenTwelveHopf as Low
import NineteenSection as Sec
open IsGroupHom

Model = Klein ⊕ Sec.Model
thirty-two-thirteen : GroupEquiv Model A₁₃
thirty-two-thirteen = compGroupEquiv (GroupEquivDirProd (eighth-stem 11) (Sec.sphere 25))
  (invGroupEquiv Full.equiv)

module Bit = TwoCases (sixth-stem 19)
wν² = fst P₁₄ Bit.one

abstract
  stabilizes : (x : fst Model) → fst project (fst (fst thirty-two-thirteen) x) ≡ fst (fst (Sec.sphere 25)) (snd x)
  stabilizes x = cong snd (secEq (fst Full.equiv) _)

  reads : (x : fst Model) → fst Low.hopf (fst (fst thirty-two-thirteen) x) ≡ fst (fst (eighth-stem 11)) (fst x)
  reads x = cong fst (secEq (fst Full.equiv) _)

private
  module G = GroupStr (snd S)
  family = chart 2 2 (fst (eighth-stem 11))
  row : Fin 4 → fst A₁₃
  row i = invEq (fst Full.equiv) (fst family i , G.1g)

  abstract
    same : {i j : Fin 4} → row i ≡ row j → i ≡ j
    same {i} {j} p = snd family (cong fst
      (sym (secEq (fst Full.equiv) (fst family i , G.1g)) ∙ cong (fst (fst Full.equiv)) p
        ∙ secEq (fst Full.equiv) (fst family j , G.1g)))

    kernel : (i : Fin 4) → isInKer E₁₄ (fst E₁₃ (row i))
    kernel i = inner (row i) (cong snd (secEq (fst Full.equiv) (fst family i , G.1g)))

    collapse : isInKer P₁₄ Bit.one → isInjective E₁₄
    collapse t = Fourteen.mono (7 , refl) (6 , refl) λ x →
      Sum.rec (λ z → cong (fst P₁₄) z ∙ pres1 (snd P₁₄))
        (λ z → cong (fst P₁₄) z ∙ t) (Bit.cases x)

    collapse′ : isInKer P₁₃ Seventh.generator → isInjective E₁₃
    collapse′ t x p = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
      ∙ cong (fst P₁₃) (sym (Seventh.generates v))
      ∙ homPresℤ· P₁₃ Seventh.generator (pos (fst (invEq (fst (seventh-stem 16)) v)))
      ∙ cong (pos (fst (invEq (fst (seventh-stem 16)) v)) ℤ[ A₁₃ ]·_) t
      ∙ rUnitℤ· A₁₃ (pos (fst (invEq (fst (seventh-stem 16)) v))) })
      (X.Current.preimage (5 , refl) (4 , refl) x p)

abstract
  nonzero : ¬ isInKer P₁₄ Bit.one
  nonzero t = T.rec Empty.isProp⊥ (λ { (v , q) →
    let i , j , diff , r = pigeonhole (1 , refl) v
    in diff (same {i} {j} (cong fst (q i j r))) })
    (small₁₃ 4 (λ i → row i , collapse t _ (kernel i)))

  nonzero′ : ¬ isInKer P₁₃ Seventh.generator
  nonzero′ t = T.rec Empty.isProp⊥ (λ { (v , q) →
    let i , j , diff , r = pigeonhole (1 , refl) v
    in diff (same {i} {j} (isInjective→isMono E₁₃ (collapse′ t) (cong fst (q i j r)))) })
    (small₁₄ 4 (λ i → fst E₁₃ (row i) , kernel i))
