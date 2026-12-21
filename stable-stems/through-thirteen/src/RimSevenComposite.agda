{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSevenComposite where

-- Composites through S¹⁰ in π₁₇(S⁷) are killed by eight.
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
open import StemSeven.TorsionTransfer using (eight)
open import HopfLiftDesuspension using (suspend-composite-at)
import HopfKernel.Brunerie as Whitehead

G = A 7
D = π'Gr 15 (S₊∙ 9)
L = π'Gr 8 (S₊∙ 6)
module Critical = Whitehead.Critical 6
private
  module X = GroupStr (snd (A 5))
  module Y = GroupStr (snd (A 6))
  f = GroupEquiv→GroupHom five-six
  g = GroupEquiv→GroupHom (invGroupEquiv five-six)
  s = fst (Stem.step 3 1)

  abstract
    divides : (c : Five.Candidate) (x : fst (A 5)) → pos 3 ℤ[ A 5 ]· x ≡ X.1g →
      Σ[ v ∈ fst (A 5) ] pos 3 ℤ[ A 5 ]· v ≡ x
    divides (v , m) x z = fst (fst r) , sym (homPresℤ· N.forget (fst r) (pos 3)) ∙ cong fst (snd r)
      where
      module C = Chart 8 N.B (Ten.Lower.At.chart v m)
      u : fst N.B
      u = x , multiply (A 5) x 3 3 ∙ cong (pos 3 ℤ[ A 5 ]·_) z ∙ rUnitℤ· (A 5) (pos 3)
      r : Σ[ t ∈ fst N.B ] pos 3 ℤ[ N.B ]· t ≡ u
      r = C.divide 2 3 refl u (kerGroup≡ N.Nine.scale (homPresℤ· N.forget u (pos 3) ∙ z))


    lift-six : (c : Five.Candidate) (x : fst (A 6)) → Period 3 (A 6) x →
      Σ[ v ∈ fst (A 6) ] pos 3 ℤ[ A 6 ]· v ≡ x
    lift-six c x p = let v , q = divides c (fst g x) (send {n = 3} g x p)
      in fst f v , sym (homPresℤ· f v (pos 3)) ∙ cong (fst f) q ∙ secEq (fst five-six) x

    killed : (x : fst (A 6)) → Period 3 (A 6) x → fst E₆ x ≡ 1π' 17
    killed x q = T.rec (ST.squash₂ _ _) (λ c → let v , t = lift-six c x q in
      sym (snd (eight 1) G (fst E₆ x) (send {n = 3} E₆ x q))
      ∙ cong (pos (fst (eight 1)) ℤ[ G ]·_) (cong (pos 8 ℤ[ G ]·_)
         (cong (fst E₆) (sym t) ∙ homPresℤ· E₆ v (pos 3))
         ∙ sym (multiply G (fst E₆ v) 8 3) ∙ period _)
      ∙ rUnitℤ· G (pos (fst (eight 1)))) Five.exists

    three : (w : S₊∙ 9 →∙ S₊∙ 6) (z : fst D) →
      Period 3 (A 6) (pos 8 ℤ[ A 6 ]· fst (π'∘∙Hom 15 w) z)
    three w z = T.rec (ST.squash₂ _ _) (λ { (v , t) → subst
      (λ a → Period 3 (A 6) (pos 8 ℤ[ A 6 ]· fst (π'∘∙Hom 15 w) a)) t (test v) })
      (Critical.suspension-onto z)
      where
      test : (v : π' 15 (S₊∙ 8)) →
        Period 3 (A 6) (pos 8 ℤ[ A 6 ]· fst (π'∘∙Hom 15 w) (fst Critical.E v))
      test = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        sym (multiply (A 6) _ 3 8)
        ∙ send {n = 24} (Pre.With.At.by u (S₊∙ 6)) ∣ w ∣₂ (Chart.period 23 _ (third-stem 1) _)

    test : (w : S₊∙ 9 →∙ S₊∙ 6) (z : S₊∙ 16 →∙ S₊∙ 9) →
      Period 8 G (fst E₆ ∣ w ∘∙ z ∣₂)
    test w z = sym (homPresℤ· E₆ _ (pos 8)) ∙ killed _ (three w ∣ z ∣₂)

    acts : (z : S₊∙ 16 →∙ S₊∙ 9) (x : fst L) →
      Period 8 G (fst (Pre.With.At.by z (S₊∙ 7)) (fst s x))
    acts z = ST.elim (λ _ → ST.isSetPathImplicit) λ w →
      cong (pos 8 ℤ[ G ]·_) (cong ∣_∣₂ (sym (suspend-composite-at 8 15 w z))) ∙ test w z

abstract
  composite : (z : S₊∙ 16 →∙ S₊∙ 9) (x : π' 10 (S₊∙ 7)) →
    Period 8 G (fst (Pre.With.At.by z (S₊∙ 7)) x)
  composite z x = subst (λ u → Period 8 G (fst (Pre.With.At.by z (S₊∙ 7)) u))
    (secEq s x) (acts z (invEq s x))
