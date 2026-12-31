{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenMiddleCharts where

-- E² from S¹¹ to S¹³ is always onto. Injectivity is equivalent
-- to 12 W₁₂ν = 0. If so the intermediate extension splits by E.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send)
open import FourteenthCorrection
open import FourteenthLifts using (twelve)
open import FourteenTwelfthColumn
open import FourteenTwelfthSplit
open import CyclicTests using (module Test)
import SplitThroughKernel
import StemSeven.TorsionTransfer as TT
open IsGroupHom

abstract
  onto : isSurjective q
  onto y = T.rec T.squash₁ (λ { (x , e) → T.map
    (λ { (v , t) → v , t ∙ e }) (descend x) }) (twelve y)

  read-zero : isInKer H₁₂ (pos 12 ℤ[ A₁₂ ]· wν)
  read-zero = homPresℤ· H₁₂ wν (pos 12)
    ∙ cong (pos 12 ℤ[ J.Z ]·_) (sym (snd (even wν)))
    ∙ send {n = 12} (TT.Torsion.scale J.Z (π'-comm 22 {A = S₊∙ 21}) (fst (even wν)))
      twice-ν (sym (multiply J.Z C.generator 12 2) ∙ C.period _)

  necessary : isInjective q → Null
  necessary inj = T.rec (V.is-set _ _) (λ { (v , t) → sym t
    ∙ cong (fst E₁₁) (inj v (cong (fst E₁₂) t ∙ homPresℤ· E₁₂ wν (pos 12)
      ∙ cong (pos 12 ℤ[ A₁₃ ]·_) killed ∙ rUnitℤ· A₁₃ (pos 12)))
    ∙ pres1 (snd E₁₁) }) (J.exact _ read-zero)

  sufficient : Null → isInjective q
  sufficient h x p = eleven-inj x (T.rec (V.is-set _ _) (λ { (v , t) → sym t
    ∙ cong (pos 12 ℤ[ A₁₂ ]·_) (sym (snd (powers v)))
    ∙ send {n = 12} (Split.L.scale (fst (powers v))) wν h })
    (residual _ p (J.suspends x)))

module With (h : Null) where
  passage : GroupEquiv A₁₁ A₁₃
  passage = BijectionIsoToGroupEquiv (bijIso q (sufficient h) onto)

  section = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv passage)) E₁₁
  private module Power = Generated A₁₂ wν 11 h
  module Faithful = Test.For 11 (6 , tt) (4 , tt) tt Power.hom six-live four-live

  private
    abstract
      expand : (x : fst A₁₂) → isInKer E₁₂ x → isInIm Power.hom x
      expand x p = T.map (λ { (v , t) →
        let n , b = powers v
        in pos n ℤ[ ℤGroup/ 12 ]· (1 , tt) , homPresℤ· Power.hom (1 , tt) (pos n)
          ∙ cong (pos n ℤ[ A₁₂ ]·_) (V.·IdR wν) ∙ b ∙ t }) (kernel x p)

    module Coordinates = SplitThroughKernel.Split comm Power.hom E₁₂ section Faithful.mono
      (λ i → homPresℤ· E₁₂ wν (pos (fst i))
        ∙ cong (pos (fst i) ℤ[ A₁₃ ]·_) killed ∙ rUnitℤ· A₁₃ (pos (fst i)))
      expand (secEq (fst passage))

  twelve-equiv : GroupEquiv (DirProd (ℤGroup/ 12) A₁₃) A₁₂
  twelve-equiv = Coordinates.chart

  abstract
    marked : fst (fst twelve-equiv) ((1 , tt) , 1π' 27) ≡ wν
    marked = cong (Power.map (1 , tt) V.·_) (pres1 (snd section))
      ∙ V.·IdR _ ∙ V.·IdR _

  module Over (A : Cubical.Algebra.Group.Base.Group₀) (e : GroupEquiv A A₁₃) where
    eleven : GroupEquiv A A₁₁
    eleven = compGroupEquiv e (invGroupEquiv passage)

    ten : GroupEquiv A A₁₀
    ten = compGroupEquiv eleven (invGroupEquiv ten-equiv)

    middle : GroupEquiv (DirProd (ℤGroup/ 12) A) A₁₂
    middle = compGroupEquiv (GroupEquivDirProd idGroupEquiv e) twelve-equiv
