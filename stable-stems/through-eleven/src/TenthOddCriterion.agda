{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthOddCriterion where

-- For the abstract group calculation one can test 8x on S⁷.
-- Identifying the Toda generator requires the test for the marked x.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupEquiv; idGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import TenthSuspensions using (A)
open import TenthSplit using (Odd; odd-bound)
open import TenthCharts using (P; seventeen-seven)
open import TenthDetection using (mu-eta; upper)
import TenthMarks as M
import CyclicTests
import SpectrumCharts as Spectrum
import OddTenth as O
import BetaSeven

private
  module G = GroupStr (snd (A 7))
  module H = GroupStr (snd (A 12))
  module Eight = Chart 7 (ℤGroup/ 8) idGroupEquiv
  module Two = Chart 1 (ℤGroup/ 2) idGroupEquiv
  module Three = O.Odd 1

  abstract
    paired : {U V : Group₀} (x : fst (DirProd U V)) →
      pos 24 ℤ[ U ]· fst x ≡ GroupStr.1g (snd U) →
      pos 24 ℤ[ V ]· snd x ≡ GroupStr.1g (snd V) →
      pos 24 ℤ[ DirProd U V ]· x ≡ GroupStr.1g (snd (DirProd U V))
    paired {U} {V} x a b = ≡-×
      (homPresℤ· left x (pos 24) ∙ a)
      (homPresℤ· right x (pos 24) ∙ b)
      where
      left : GroupHom (DirProd U V) U
      left = fst , makeIsGroupHom (λ _ _ → refl)
      right : GroupHom (DirProd U V) V
      right = snd , makeIsGroupHom (λ _ _ → refl)

    odd-period : (b : fst Odd) → pos 24 ℤ[ Odd ]· b ≡ GroupStr.1g (snd Odd)
    odd-period b = kerGroup≡ Three.Map.X.scale
      (homPresℤ· forget b (pos 24) ∙ multiply (A 7) (fst b) 8 3
        ∙ cong (pos 8 ℤ[ A 7 ]·_) (snd b) ∙ rUnitℤ· (A 7) (pos 8))
      where
      forget : GroupHom Odd (A 7)
      forget = fst , makeIsGroupHom (λ _ _ → refl)

    full : (u : fst P) → pos 24 ℤ[ P ]· u ≡ GroupStr.1g (snd P)
    full (i , j , b) = paired {ℤGroup/ 8} {DirProd (ℤGroup/ 2) Odd} (i , j , b)
      (multiply (ℤGroup/ 8) i 3 8 ∙ cong (pos 3 ℤ[ ℤGroup/ 8 ]·_) (Eight.period i)
       ∙ rUnitℤ· (ℤGroup/ 8) (pos 3))
      (paired {ℤGroup/ 2} {Odd} (j , b)
        (multiply (ℤGroup/ 2) j 12 2 ∙ cong (pos 12 ℤ[ ℤGroup/ 2 ]·_) (Two.period j)
         ∙ rUnitℤ· (ℤGroup/ 2) (pos 12)) (odd-period b))

abstract
  period : (x : fst (A 7)) → pos 24 ℤ[ A 7 ]· x ≡ G.1g
  period x = T.rec (G.is-set _ _) (λ e →
    sym (cong (pos 24 ℤ[ A 7 ]·_) (secEq (fst e) x))
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 24))
    ∙ cong (fst (fst e)) (full _) ∙ IsGroupHom.pres1 (snd e)) seventeen-seven

module Found (b : fst Odd) (nz : ¬ (fst b ≡ G.1g)) where
  private
    module C = Generated Odd b 2 (kerGroup≡ Three.Map.X.scale (snd b))
    nonzero : ¬ (C.map (1 , tt) ≡ GroupStr.1g (snd Odd))
    nonzero p = nz (sym (G.·IdR _) ∙ cong fst p)
    module Test = CyclicTests.Test.For 2 (1 , tt) (1 , tt) tt C.hom nonzero nonzero

  odd : GroupEquiv (ℤGroup/ 3) Odd
  odd = Test.chart odd-bound

  y = fst O.stable (fst b)
  abstract
    three : pos 3 ℤ[ A 12 ]· y ≡ H.1g
    three = snd (fst (fst Three.equivalence) b)

    survives : ¬ (y ≡ H.1g)
    survives p = nz (Three.reflect (fst b) (snd b) p)

  module Marks = CyclicTests.Six (A 12) (π'-comm 20 {A = S₊∙ 12}) M.μη y M.two three
  module Six = Marks.Detected mu-eta survives

  chart : GroupEquiv (ℤGroup/ 6) (A 12)
  chart = Six.chart upper

  stable : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Stem.G 10 k)
  stable k = compGroupEquiv chart (Stem.stabilize 10 k)

  spectrum : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Spectrum.G 10 k)
  spectrum k = compGroupEquiv chart (Spectrum.from-base 10 k)

module FromEight (x : fst (A 7)) (p : ¬ (pos 8 ℤ[ A 7 ]· x ≡ G.1g)) =
  Found (pos 8 ℤ[ A 7 ]· x , sym (multiply (A 7) x 3 8) ∙ period x) p

module Marked (p : ¬ (BetaSeven.β₁ ≡ G.1g)) where
  nonzero : ¬ (M.β₁ ≡ H.1g)
  nonzero q = p (transport (sym BetaSeven.criterion) q)
  open TenthDetection.Detected nonzero public
  module OddMark = Found (BetaSeven.β₁ , BetaSeven.three) p
