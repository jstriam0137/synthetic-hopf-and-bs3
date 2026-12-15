{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.CompanionOrder where

-- Every member of <sigma_2,16,eta> is killed by two.  The shuffled
-- bracket <16,eta,2> lies in the known second stem. Its indeterminacy
-- vanishes, and postcomposition from <2,eta,2> supplies a zero value.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem)
open import HigherStems.ScalarComposition
  using (degree; pinchMultiple-class; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
import HigherStems.EtaCube as Cube
import HigherStems.Eleventh as Eleven
import HigherStems.EleventhEtaFactor as Factor
import HigherStems.Toda as Toda
import HigherStems.TodaShuffle as Shuffle
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation

private
  Second = π'Gr 21 (S₊∙ 20)
  module S = GroupStr (snd Second)
  module Range = Stem 2

  two-residue : (i : Fin 2) → pos 2 ℤ[ ℤGroup/ 2 ]· i ≡ (0 , tt)
  two-residue (0 , _) = toℕ-injective {k = 2} refl
  two-residue (1 , _) = toℕ-injective {k = 2} refl
  two-residue (suc (suc n) , ())

  abstract
    two-chart : (G : Group₀) (e : GroupEquiv (ℤGroup/ 2) G) (x : fst G) →
      pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
    two-chart G e x = cong (pos 2 ℤ[ G ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
      ∙ cong (fst (fst e)) (two-residue (invEq (fst e) x))
      ∙ IsGroupHom.pres1 (snd e)

    two-second : (x : fst Second) → pos 2 ℤ[ Second ]· x ≡ S.1g
    two-second = two-chart Second (second-stem 16)

    eight-second : (x : fst Second) → pos 8 ℤ[ Second ]· x ≡ S.1g
    eight-second x = multiply Second x 4 2
      ∙ cong (pos 4 ℤ[ Second ]·_) (two-second x) ∙ rUnitℤ· Second (pos 4)

    sixteen-second : (x : fst Second) → pos 16 ℤ[ Second ]· x ≡ S.1g
    sixteen-second x = multiply Second x 8 2
      ∙ cong (pos 8 ℤ[ Second ]·_) (two-second x) ∙ rUnitℤ· Second (pos 8)

    -- Freudenthal supplies a suspended representative for every class.
    -- Thus target-degree applies here without an unstable additivity claim.
    target-action : (k : ℕ) (u : S₊∙ 22 →∙ S₊∙ 20) →
      ST.∣ degree 19 k ∘∙ u ∣₂ ≡ pos k ℤ[ Second ]· ST.∣ u ∣₂
    target-action k u = subst P (secEq (fst E) ST.∣ u ∣₂)
      (suspended (invEq (fst E) ST.∣ u ∣₂))
      where
      E : GroupEquiv (Range.G 15) Second
      E = Range.step 15
      P : fst Second → Type₀
      P x = ST.map (degree 19 k ∘∙_) x ≡ pos k ℤ[ Second ]· x
      suspended : (x : fst (Range.G 15)) → P (fst (fst E) x)
      suspended = ST.elim (λ _ → ST.isSetPathImplicit) (λ v → target-degree v k)

    degrees-product : (n a b : ℕ) →
      ST.∣ degree n a ∘∙ degree n b ∣₂ ≡ ST.∣ degree n (b · a) ∣₂
    degrees-product n a b = source-degree n b (degree n a)
      ∙ cong (pos b ℤ[ π'Gr n (S₊∙ (suc n)) ]·_)
        (sym (pinchMultiple-class n a (idfun∙ _)))
      ∙ sym (multiply (π'Gr n (S₊∙ (suc n))) ST.∣ idfun∙ _ ∣₂ b a)
      ∙ pinchMultiple-class n (b · a) (idfun∙ _)

last : S₊∙ 21 →∙ S₊∙ 21
last = degree 20 2

module Shift = Shuffle.For Eleven.left Eleven.middle Factor.eta-right last
module Inner = Shift.Inner

private
  module Change = Variation.For Eleven.middle Factor.eta-right last
  module Small = Toda.Bracket (degree 19 2) Factor.eta-right last
  module Expanded = Natural.Post (degree 19 8) (degree 19 2) Factor.eta-right last
  module Rewrite = Variation.SameLeftClass
    (degree 19 8 ∘∙ degree 19 2) Eleven.middle Factor.eta-right last

  abstract
    last-zero : ST.∣ Factor.eta-right ∘∙ last ∣₂
      ≡ ST.∣ const∙ (S₊∙ 21) (S₊∙ 20) ∣₂
    last-zero = source-degree 20 2 Factor.eta-right ∙ Cube.two-eta 15

    small-left-zero : ST.∣ degree 19 2 ∘∙ Factor.eta-right ∣₂
      ≡ ST.∣ const∙ (S₊∙ 21) (S₊∙ 20) ∣₂
    small-left-zero = target-degree (Cube.eta 14) 2 ∙ Cube.two-eta 15

    independent : Inner.Independent
    independent = Change.independent
      (λ u → ordinary-source-degree 20 2 u ∙ two-second ST.∣ u ∣₂)
      (λ v → target-action 16 v ∙ sixteen-second ST.∣ v ∣₂)

    expanded-zero : (x : Small.Classes) → Expanded.class-map x ≡ S.1g
    expanded-zero = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ u → target-action 8 u ∙ eight-second ST.∣ u ∣₂)

    zero-member : Inner.Member S.1g
    zero-member = PT.rec PT.squash₁
      (λ c → subst Inner.Member (expanded-zero (fst c))
        (Rewrite.member (degrees-product 19 8 2) (Expanded.class-map (fst c))
          (Expanded.member (fst c) (snd c))))
      (Small.from-null-classes small-left-zero last-zero)

  last-null : PT.∥ Inner.RightNull ∥₁
  last-null = Iso.fun ST.PathIdTrunc₀Iso last-zero

abstract
  -- The complete shifted bracket is zero, not just one chosen value.
  shifted-zero : (p : Inner.LeftNull) (q : Inner.RightNull) →
    Inner.value (p , q) ≡ ST.∣ const∙ (S₊∙ 22) (S₊∙ 20) ∣₂
  shifted-zero p q = PT.rec (ST.squash₂ _ _)
    (λ { (c , e) → independent (p , q) c ∙ e }) zero-member

  two-representative : (p : Factor.Companion.LeftNull) (q : Factor.Companion.RightNull) →
    pos 2 ℤ[ Stem.G 9 2 ]· ST.∣ Factor.companion-representative p q ∣₂
      ≡ GroupStr.1g (snd (Stem.G 9 2))
  two-representative p q = sym (ordinary-source-degree 20 2 (Factor.companion-representative p q))
    ∙ PT.rec (ST.squash₂ _ _)
      (λ r → Shift.vanishing-classes p q r (shifted-zero q r)) last-null

  two-member : (x : Factor.Companion.Classes) → Factor.Companion.Member x →
    pos 2 ℤ[ Stem.G 9 2 ]· x ≡ GroupStr.1g (snd (Stem.G 9 2))
  two-member x = PT.rec (ST.squash₂ _ _)
    (λ { ((p , q) , path) → cong (pos 2 ℤ[ Stem.G 9 2 ]·_) (sym path)
      ∙ two-representative p q })

  two : (c : Factor.Companion.Candidate) →
    pos 2 ℤ[ Stem.G 9 2 ]· fst c ≡ GroupStr.1g (snd (Stem.G 9 2))
  two c = two-member (fst c) (snd c)
