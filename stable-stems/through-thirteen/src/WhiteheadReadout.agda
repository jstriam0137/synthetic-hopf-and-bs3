{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
import StableStems.Range
import JamesInvariant
import JamesDifferential
import TwelfthUpper
import TwelfthStabilization as St
import TwelfthTen
import TwelfthStem
import ZetaTail
open TwelfthUpper.Diagram
open TwelfthUpper.Obstructions
open TwelfthTen.Columns using (eleven-mono)
open TwelfthStem.Bounds using (Nonzero)
open IsGroupHom

module TwoCases {Z : Group₀} (e : GroupEquiv (ℤGroup/ 2) Z) where
  module A = GroupStr (snd Z)
  module C = Chart 1 Z e
  one = fst (fst e) (1 , tt)
  abstract
    cases : (x : fst Z) → (x ≡ A.1g) ⊎ (x ≡ one)
    cases x = at (invEq (fst e) x) (secEq (fst e) _)
      where
      at : (i : Fin 2) → fst (fst e) i ≡ x → (x ≡ A.1g) ⊎ (x ≡ one)
      at (0 , _) q = inl (sym q ∙ pres1 (snd e))
      at (1 , _) q = inr (sym q)
      at (2 , ())
    live : ¬ (one ≡ A.1g)
    live p = snotz (C.detect 1 (A.·IdR _ ∙ p))

module Lower = TwoCases {Ten.Z} (second-stem 15)
module Upper = TwoCases {Eleven.Z} (first 18)
module M = JamesDifferential.Mono E₁₁ eleven-mono

-- The two columns have different targets. We do not need a choice
-- of preimages of W₁₃ or a choice of nullhomotopies.
private
  module C = Chart 1 (StableStems.Range.Stem.G 1 20) (first 20)
  abstract
    kills : (x : fst A₁₂) → isInKer E₁₂ x → isInKer H₁₂ x
    kills x p = T.rec (S.squash₂ _ _) (λ { (v , q) →
      cong (fst H₁₂) (sym q) ∙ ZetaTail.Column.zero
        (Cubical.Algebra.Group.MorphismProperties.compGroupHom Twelve.Current.attaching H₁₂)
        1 (first 20) (T.rec (S.squash₂ _ _) (λ { (y , t) →
          cong (fst H₁₂) (sym t) ∙ Eleven.suspends y }) TwelfthUpper.EtaLift.desuspend) v })
      (Twelve.Current.preimage (10 , refl) (9 , refl) x p)
module D = JamesDifferential.Along.Onto E₁₂ H₁₂ kills onto-E₁₂
β = fst (M.liftOnce W₁₂η TwelfthUpper.EtaLift.desuspend)
d₁₂ = fst H₁₁ β
d₁₃ = fst D.hom W₁₃

abstract
  suspends : fst E₁₁ β ≡ W₁₂η
  suspends = snd (M.liftOnce W₁₂η TwelfthUpper.EtaLift.desuspend)

  twice : Period 2 A₁₁ β
  twice = eleven-mono _ (homPresℤ· E₁₁ β (pos 2) ∙ cong (pos 2 ℤ[ A₁₂ ]·_) suspends
    ∙ Csend)
    where
    Csend : Period 2 A₁₂ W₁₂η
    Csend = sym (homPresℤ· Twelve.Current.attaching η₂₃ (pos 2))
      ∙ cong (fst Twelve.Current.attaching) (C.period η₂₃) ∙ pres1 (snd Twelve.Current.attaching)

  vanishes : d₁₂ ≡ 1π' 21 → W₁₂η ≡ 1π' 24
  vanishes p = sym suspends ∙ cong (fst E₁₁) (St.distinguish 1 β (1π' 23) twice
    (GroupStr.·IdL (snd A₁₁) _ ∙ GroupStr.·IdL (snd A₁₁) _)
    (p ∙ sym (pres1 (snd H₁₁)))) ∙ pres1 (snd E₁₁)

  detects : d₁₂ ≡ Lower.one → Nonzero
  detects h z = Lower.live (sym h ∙ cong (fst H₁₁) (eleven-mono β (suspends ∙ z)) ∙ pres1 (snd H₁₁))

  reads : Nonzero → d₁₂ ≡ Lower.one
  reads nz = Sum.rec (λ p → Empty.rec (nz (vanishes p))) (λ q → q) (Lower.cases d₁₂)

  top : Nonzero → d₁₃ ≡ Upper.one
  top nz = T.rec (S.squash₂ _ _) (λ { (x , q , p) →
    cong (fst D.hom) (sym q) ∙ D.triangle x ∙ p }) (mark-thirteen (St.With.separate-top nz))

  decision : Dec (W₁₂η ≡ 1π' 24)
  decision = Sum.rec (λ p → yes (vanishes p)) (λ q → no (detects q)) (Lower.cases d₁₂)

-- The next James map is defined one stem higher. Its image is
-- exactly the alternative to the desired Whitehead nonvanishing.
module Higher = JamesInvariant.James 10 22 (9 , refl) (8 , refl)
abstract
  obstruction : (W₁₂η ≡ 1π' 24) ≡ isInIm Higher.H η₂₃
  obstruction = hPropExt (S.squash₂ _ _) T.squash₁ (Higher.exact-P η₂₃)
    (T.rec (S.squash₂ _ _) λ { (v , p) →
      cong (fst Higher.P) (sym p) ∙ Higher.killed v })
