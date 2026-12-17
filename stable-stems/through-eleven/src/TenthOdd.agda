{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthOdd where

private
  module OddExact where
    -- The odd part on S⁷ is the quotient of the nine-torsion on S⁵
    -- by the kernel just computed on S⁶.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; Ker; isInIm; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; idGroupHom; isInjective→isMono)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import TenthSuspensions using (A)
    open import TenthDescent using (to-seven; E₅; E₆)
    open import TenthSplit using (Odd)
    import JamesOddLower

    open import NinthTorsion using (module Nine; B; forget; three)
    open import TenthCharts using (five-six)
    open import TenthDescent using (onto-seven)
    open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
    open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup)
    open import Cubical.Algebra.Group.Morphisms using (isSurjective)
    import OddTenth
    module Three = OddTenth.Odd 1

    private
      open IsGroupHom
      send = compGroupHom forget to-seven
      module G = GroupStr (snd (A 7))

    project : GroupHom B Odd
    fst project b = fst send b , three b
    snd project = makeIsGroupHom (λ x y → kerGroup≡ Three.Map.X.scale (pres· (snd send) x y))

    private
      K = kerGroup E₆
      L = kerGroup project

      abstract
        lift-period : (x : fst (A 5)) → pos 3 ℤ[ A 7 ]· fst to-seven x ≡ G.1g → isInKer Nine.scale x
        lift-period x h = multiply (A 5) x 3 3 ∙ JamesOddLower.triple-kernel _
          (homPresℤ· to-seven x (pos 3) ∙ h)

        to-kernel : (x : fst (A 5)) → isInKer to-seven x → isInKer Nine.scale x
        to-kernel x p = lift-period x (cong (pos 3 ℤ[ A 7 ]·_) p ∙ rUnitℤ· (A 7) (pos 3))

      forward : fst L → fst K
      forward ((x , _) , p) = fst E₅ x , cong fst p

      backward : fst K → fst L
      backward (x , p) = (y , to-kernel y q) , kerGroup≡ Three.Map.X.scale q
        where
        y = invEq (fst five-six) x
        q : isInKer to-seven y
        q = cong (fst E₆) (secEq (fst five-six) x) ∙ p

    abstract
      onto : isSurjective project
      onto (y , p) = T.map (λ { (x , e) → (x , lift-period x (cong (pos 3 ℤ[ A 7 ]·_) e ∙ p)) ,
        kerGroup≡ Three.Map.X.scale e }) (onto-seven y)

      kernel : GroupEquiv (kerGroup project) (kerGroup E₆)
      kernel = (forward , isoToIsEquiv (iso forward backward
        (λ x → kerGroup≡ E₆ (secEq (fst five-six) (fst x)))
        (λ x → kerGroup≡ project (kerGroup≡ Nine.scale (retEq (fst five-six) (fst (fst x)))))))
        , makeIsGroupHom (λ x y → kerGroup≡ E₆ (pres· (snd E₅) _ _))

private
  module OddFourthTest where
    -- A sufficient criterion at the second James fibre. The exponent
    -- need only be prime to three, and can depend on the input class.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; suc; ·-comm) renaming (_·_ to _*_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.Data.Empty using (isProp⊥)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import SmallTorsion using (module Powers)
    open import QuaternionicImage using (B; G)
    open import OddFourthReduction using (module Test)
    open OddFourthReduction.Coordinates using (top; module C; module U)
    open import FiveFibre using (James; Agreement)
    open import MarkedThirdProduct using (mark; three)
    open import FourthTest using (x₄; first; period₄; Survives)

    private
      open IsGroupHom
      module At (H : Group₀) (x : fst H) where
        module V = GroupStr (snd H)
        abstract
          cancel : (k : ℕ) → Powers.Period H x 3 → Powers.Period H x (suc (k * 3)) → x ≡ V.1g
          cancel k p r = sym (V.·IdR _) ∙ Powers.difference H x 1 (k * 3) r
            (Powers.multiple H x k 3 p)

          commute : (m n : ℕ) → Powers.Period H x n → Powers.Period H (pos m ℤ[ H ]· x) n
          commute m n p = sym (multiply H x n m) ∙ cong (λ j → pos j ℤ[ H ]· x) (·-comm n m)
            ∙ Powers.multiple H x m n p

    module On (h : James) (p : Agreement h) where
      open Test h p using (project; module J; obstruction)

      PrimeToThree : Type₀
      PrimeToThree = (a : fst J.B) → T.∥ Σ[ k ∈ ℕ ] Powers.Period G (fst project a) (suc (k * 3)) ∥₁

      private
        abstract
          upper : (u : fst G) (k : ℕ) → Powers.Period G u (suc (k * 3))
            → pos 40 ℤ[ B ]· fst top u ≡ U.1g
          upper u k t = At.cancel B (pos 40 ℤ[ B ]· fst top u) k
            (sym (multiply B (fst top u) 3 40) ∙ C.period _)
            (At.commute B (fst top u) 40 (suc (k * 3))
              (sym (homPresℤ· top u (pos (suc (k * 3)))) ∙ cong (fst top) t ∙ pres1 (snd top)))

      abstract
        survives : PrimeToThree → Survives
        survives test r = T.rec isProp⊥
          (λ { (inl (a , w)) → T.rec isProp⊥ (λ { (k , v) → first
                 (At.cancel G x₄ k period₄ (cong (pos (suc (k * 3)) ℤ[ G ]·_) (sym w) ∙ v)) }) (test a)
             ; (inr (a , f)) → T.rec isProp⊥ (λ { (k , v) → f (upper (fst project a) k v) }) (test a) })
          (obstruction mark three r)

-- The 3-primary comparison and its application to stable charts.
import OddOrder
import BetaLive
import ThirdSphereLower
import MarkedThirdProduct
import FourthTest
import JamesAxisCone
import JamesAxisSeparation
import JamesOddLower
import SixthExponent
import SixthCyclic
import SixthFibre
import SixthBoundary
import NinthTorsion
import LowerCharts
import BetaFive
import BetaTriple
import BetaResidue
import MooreTodaRaise
import DegreeReversal
import SuspendedWord

module Product where
  open MarkedThirdProduct public
module FirstSuspension where
  open FourthTest public
module FourthFibre where
  open OddFourthTest public
module Relative where
  open JamesAxisSeparation public
module Exponent where
  open SixthExponent public
module Cyclic where
  open SixthCyclic public
module Fibre where
  open SixthFibre public
module Boundary where
  open SixthBoundary public
module NineTorsion where
  open NinthTorsion public
module Exact where
  open OddExact public
module Lower where
  open LowerCharts public
module Toda where
  open BetaFive public
module Triple where
  open BetaTriple public
module Residue where
  open BetaResidue public
open BetaLive public using (live)
open OddOrder public using (module FromProduct; criterion)
