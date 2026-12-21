{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenLowerCharts where

-- Exact criteria for the two remaining unstable charts. No test
-- for the fifth-sphere Whitehead product is needed on S⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm; isInjective; GroupEquiv; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; BijectionIsoToGroupEquiv; invGroupEquiv; compGroupEquiv; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import StemThree.CyclicPower using (module Generated)
open import CyclicStabilization using (combine)
open import ThirteenFive using (A)
open import FifthBoundaryBinary using (E₅)
open import SixthReflection using (E₆)
open import ThirteenDeltaLift using (d₅; d₆; seven)
open import ThirteenSixCyclic using (extension)
open import ThirteenSeven using (A₇)
open import ThirteenOctonionic using (C₂; twenty-seven; module OnSeven)
open import ThirteenComplete using (C₃)
open import FifthKernelMark using (a)
import FifthKernelMark as K
import SixthReflection as S
import SixthKernelEpsilon as W
import ThirteenOddSpheres as Odd
import AlphaBetaFive
import ProductLift
open IsGroupHom

P = DirProd C₃ C₂
private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd S.A)
  module Z = GroupStr (snd A₇)
  double = compGroupHom E₅ E₆
  u v : fst P
  u = (1 , tt) , (0 , tt)
  v = (0 , tt) , (1 , tt)

module Six (zero : W.wε ≡ 1π' 19) where
  private
    e : GroupEquiv S.A A₇
    e = BijectionIsoToGroupEquiv (bijIso E₆ (W.injective zero) S.onto)

  nineteen-six : GroupEquiv P S.A
  nineteen-six = compGroupEquiv twenty-seven (invGroupEquiv e)

  abstract
    reads : (z : fst P) → fst E₆ (fst (fst nineteen-six) z) ≡ fst (fst twenty-seven) z
    reads z = secEq (fst e) (fst (fst twenty-seven) z)

    odd : fst (fst nineteen-six) u ≡ Odd.Six.generator
    odd = cong (invEq (fst e)) (OnSeven.odd ∙ sym (presinv (snd E₆) (fst E₅ AlphaBetaFive.second)))
      ∙ retEq (fst e) Odd.Six.generator

    binary : fst (fst nineteen-six) v ≡ d₆
    binary = cong (invEq (fst e)) (OnSeven.binary ∙ sym seven) ∙ retEq (fst e) d₆

module Five (twice : Period 2 A d₅) (live : ¬ (a ≡ 1π' 18)) where
  zero : W.wε ≡ 1π' 19
  zero = sym extension ∙ send {n = 2} E₅ d₅ twice

  module Up = Six zero

  private
    module Three = Generated A Odd.Five.generator 2 Odd.Five.three
    module Binary = Generated A d₅ 1 twice
    module Last = Generated A a 1 K.period
    comm = π'-comm 16 {A = S₊∙ 5}
    start = combine comm Three.hom Binary.hom
    forward = compGroupHom start double
    to-six = compGroupHom start E₅

    abstract
      compare : (z : fst P) → fst forward z ≡ fst (fst twenty-seven) z
      compare (i , j) = pres· (snd double) (Three.map i) (Binary.map j)
        ∙ cong₂ Z._·_
          (homPresℤ· double Odd.Five.generator (pos (fst i))
            ∙ cong (pos (fst i) ℤ[ A₇ ]·_) (presinv (snd double) AlphaBetaFive.second))
          (homPresℤ· double d₅ (pos (fst j))
            ∙ cong (pos (fst j) ℤ[ A₇ ]·_) seven)

      section : (z : fst P) → fst to-six z ≡ fst (fst Up.nineteen-six) z
      section z = isInjective→isMono E₆ (W.injective zero)
        {fst to-six z} {fst (fst Up.nineteen-six) z} (compare z ∙ sym (Up.reads z))

      mono : isInjective to-six
      mono z t = sym (retEq e z) ∙ cong (invEq e)
        (sym (section z) ∙ t ∙ sym (pres1 (snd Up.nineteen-six))) ∙ retEq e ((0 , tt) , (0 , tt))
        where
        e : fst P ≃ fst S.A
        e = fst Up.nineteen-six

      covers : (x : fst A) → isInIm to-six (fst E₅ x)
      covers x = let e = fst Up.nineteen-six
                     z = invEq e (fst E₅ x)
        in T.∣ z , section z ∙ secEq e (fst E₅ x) ∣₁

      last-mono : isInjective Last.hom
      last-mono = ℤ/2-elim {A = λ i → isInKer Last.hom i → i ≡ (0 , tt)}
        (λ _ → refl) (λ t → Empty.rec (live (sym (X.·IdR a) ∙ t)))

      killed : (i : fst C₂) → isInKer E₅ (Last.map i)
      killed i = homPresℤ· E₅ a (pos (fst i)) ∙ cong (pos (fst i) ℤ[ S.A ]·_) K.killed
        ∙ rUnitℤ· S.A (pos (fst i))

      kernel : (x : fst A) → isInKer E₅ x → isInIm Last.hom x
      kernel x t = T.map (Sum.rec (λ z → (0 , tt) , sym z)
        (λ z → (1 , tt) , X.·IdR a ∙ sym z)) (K.kernel x t)

    module Splitting = ProductLift.Split comm E₅ start Last.hom mono last-mono killed kernel covers

  eighteen-five : GroupEquiv (DirProd P C₂) A
  eighteen-five = Splitting.chart

  abstract
    suspend : (z : fst P) (i : fst C₂) →
      fst E₅ (fst (fst eighteen-five) (z , i)) ≡ fst (fst Up.nineteen-six) z
    suspend z i = pres· (snd E₅) (fst start z) (Last.map i)
      ∙ cong (fst to-six z Y.·_) (killed i) ∙ Y.·IdR _ ∙ section z

    odd : fst (fst eighteen-five) (u , (0 , tt)) ≡ Odd.Five.generator
    odd = X.·IdR _ ∙ X.·IdR _ ∙ X.·IdR Odd.Five.generator

    binary : fst (fst eighteen-five) (v , (0 , tt)) ≡ d₅
    binary = X.·IdR _ ∙ X.·IdL _ ∙ X.·IdR d₅

    whitehead : fst (fst eighteen-five) (((0 , tt) , (0 , tt)) , (1 , tt)) ≡ a
    whitehead = cong (X._· Last.map (1 , tt)) (pres1 (snd start)) ∙ X.·IdL _ ∙ X.·IdR a
