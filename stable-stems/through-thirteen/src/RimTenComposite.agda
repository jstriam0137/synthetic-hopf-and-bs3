{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimTenComposite where

-- Composites through S¹⁰ in π₁₇(S⁴) are killed by eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import StableStems.Third using (third-stem)
open import StableStems.Range using (module Stem)
open import TenthCharts using (five-six)
open import ThreeByThree using (send; Period)
open import TenthSuspensions using (A)
open import TenthDescent using (E₅)
import StemSeven.EtaPre as Pre
import BetaFive as Five
import TenthComplete as Ten
import NinthTorsion as N
open ST using (∣_∣₂)
open IsGroupHom


open import TenthDescent using (E₆)
open import TenthOddCriterion using (period)

open import HopfLiftDesuspension using (suspend-composite-at)
import HopfKernel.Brunerie as Whitehead

open import StemSeven.FourthStem using (q; chart)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Foundations.Equiv using (retEq)
import UnstableQuaternion
import ThirdSquareVanish
import RimSevenComposite

module J = UnstableQuaternion.Given q chart 8
G = π'Gr 16 (S₊∙ 4)
H = π'Gr 9 (S₊∙ 4)
private
  module X = GroupStr (snd G)
  s = fst (Stem.step 7 0)

  module At (z : S₊∙ 16 →∙ S₊∙ 9) where
    pre = Pre.With.At.by z (S₊∙ 4)
    high = Pre.With.At.by z (S₊∙ 7)
    h = π'∘∙Hom 16 q

    abstract
      first : (x : fst J.B) → fst pre (fst J.post x) ≡ fst h (fst high x)
      first = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (∘∙-assoc q u (suspMap 15 z))

      second : (v : π' 9 (S₊∙ 3)) → isInKer pre (fst (Cubical.Homotopy.Group.SuspensionMap.suspMapπ'Hom {A = S₊∙ 3} 8) v)
      second = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (sym (suspend-composite-at 8 15 u z))
        ∙ cong (fst E) (ThirdSquareVanish.zero u ∣ z ∣₂) ∙ pres1 (snd E)
        where
        E : GroupHom (π'Gr 15 (S₊∙ 3)) G
        E = Cubical.Homotopy.Group.SuspensionMap.suspMapπ'Hom {A = S₊∙ 3} 15

      eight : (x : fst H) → Period 8 G (fst pre x)
      eight x = let e = fst J.splitting
                    a , b = invEq e x in
        cong (pos 8 ℤ[ G ]·_) (cong (fst pre) (sym (secEq e x) ∙ J.formula a b)
          ∙ pres· (snd pre) _ _ ∙ cong₂ X._·_ (first a) (second b) ∙ X.·IdR _)
        ∙ send {n = 8} h _ (RimSevenComposite.composite z a)

abstract
  composite : (w : S₊∙ 10 →∙ S₊∙ 4) (x : π' 17 (S₊∙ 10)) →
    Period 8 G (fst (π'∘∙Hom 16 w) x)
  composite w x = subst (λ u → Period 8 G (fst (π'∘∙Hom 16 w) u)) (secEq s x)
    (test (invEq s x))
    where
    test : (z : π' 16 (S₊∙ 9)) → Period 8 G (fst (π'∘∙Hom 16 w) (fst s z))
    test = ST.elim (λ _ → ST.isSetPathImplicit) λ z → At.eight z ∣ w ∣₂
