{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenPrimary where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (bijIso; IsGroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times; cancel; coprime)
open IsGroupHom

open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2)
open import ThirteenOddSurjection using (odd; period; coordinate; multiple)
open import ThirteenOdd using (sc)
open import ThirteenJames using (Stable)
open import ThirteenImage using (ν-action)
open import AlphaBetaSubgroup using (module StableAxis; αβ)
open import StableStems.Range using (module Stem)
open import ThirteenAlphaBeta using (three)
import MarkedPrimaryFactor
import BinaryExponent

C₃ = ℤGroup/ 3
module X = GroupStr (snd Stable)
module Odd = Torsion Stable sc 3
module Binary = Torsion Stable sc (2 ^ 15)
open StableAxis using (hom; one; injective)

private
  abstract
    exponent : (a : fst C₃) → Period 3 Stable (fst hom a)
    exponent a = times Stable (fst a) 3 αβ three

    contains : (x : fst Stable) → isInIm hom (pos (2 ^ 15) ℤ[ Stable ]· x)
    contains x = coordinate _ (multiple x)

  module P = MarkedPrimaryFactor.Split sc hom injective 3 (2 ^ 15)
    (inverse 3 (2 ^ 15) 2 21845 refl) exponent contains

  into : GroupHom C₃ Odd.group
  into = (λ a → fst hom a , exponent a) ,
    makeIsGroupHom (λ a b → kerGroup≡ Odd.scale (pres· (snd hom) a b))

  abstract
    mono : isInjective into
    mono a p = injective {a} {GroupStr.1g (snd C₃)} (cong fst p ∙ sym (pres1 (snd hom)))

    onto : isSurjective into
    onto (x , q) = T.map (λ { (a , t) → a , kerGroup≡ Odd.scale t })
      (coordinate x (odd 1 x q))

-- Every odd-order element belongs to this marked C₃. All equivalences
-- and the coordinate homomorphism are untruncated.
odd-chart : GroupEquiv C₃ Odd.group
odd-chart = BijectionIsoToGroupEquiv (bijIso into mono onto)

odd-mark : fst (fst (fst odd-chart) (1 , tt)) ≡ αβ
odd-mark = one

split : (k : ℕ) → GroupEquiv (DirProd C₃ Binary.group) (Stem.G 13 k)
split k = compGroupEquiv P.chart (Stem.stabilize 13 k)

projection : GroupHom Stable C₃
projection = P.projection

abstract
  marked : (k : ℕ) → fst (fst (split k)) ((1 , tt) , GroupStr.1g (snd Binary.group))
    ≡ fst (fst (Stem.stabilize 13 k)) αβ
  marked k = cong (fst (fst (Stem.stabilize 13 k))) (P.first (1 , tt) ∙ one)

  reads-one : fst projection αβ ≡ (1 , tt)
  reads-one = cong (fst projection) (sym one) ∙ P.retract (1 , tt)

NoInvolutions = (x : fst Stable) → Period 2 Stable x → x ≡ X.1g

abstract
  criterion : isSurjective ν-action ≡ NoInvolutions
  criterion = hPropExt (isPropΠ λ _ → T.squash₁)
    (isPropΠ2 λ _ _ → X.is-set _ _)
    (λ sur x t → coprime Stable 1 1 x (period x (sur x)) t)
    (λ h x → odd 1 x (cancel {G = Stable} h 15 _
      (BinaryExponent.commute Stable (2 ^ 15) 3 x ∙ period _ (multiple x))))
