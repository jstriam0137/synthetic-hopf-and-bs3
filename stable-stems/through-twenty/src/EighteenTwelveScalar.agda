{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveScalar where

-- Evaluate H after W₁₂ on the next diagonal. Its scalar already
-- annihilates ν², so it kills both involutions in the eighth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Nat using (ℕ; suc; snotz; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one; ν²)
open import EighteenTwelveDouble using (module Critical)
open import EighteenTenBound using (two)
import JamesInvariant
import JamesGap
import TwelveNuSquare
import HopfKernel.Brunerie as Whitehead
import StemSeven.EtaPre as Pre
import InvolutionScalar
open ST using (∣_∣₂)
open IsGroupHom

module Next = JamesInvariant.James 9 27 (1 , refl) (0 , refl)
module G = JamesGap.At 10 28
private module W = Whitehead.Critical 10
private
  e = degree-basis 20
  z = invEq (fst e) (fst Critical.H W.square)
  module Six = Chart 1 (Stem.G 6 13) (sixth-stem 13) using (detect; generator; period)
  β₀ = Stem.suspend 6 ν² 12

  abstract
    coordinate : z ℤ[ Critical.Z ]· ∣ idfun∙ (S₊∙ 21) ∣₂ ≡ fst Critical.H W.square
    coordinate = cong (z ℤ[ Critical.Z ]·_) (sym (degree-basis-at-one 20))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (pos 1) z)
      ∙ cong (fst (fst e)) (rUnitℤ·ℤ z) ∙ secEq (fst e) _

  module At (m : ℕ) (β : S₊∙ (suc m) →∙ S₊∙ 20) where
    g = Pre.With.At.by β (S₊∙ 21)
    abstract
      value : fst g (fst Critical.H W.square) ≡ z ℤ[ π'Gr (suc m) (S₊∙ 21) ]· ∣ suspMap m β ∣₂
      value = cong (fst g) (sym coordinate) ∙ homPresℤ· g _ z
        ∙ cong (z ℤ[ π'Gr (suc m) (S₊∙ 21) ]·_) (cong ∣_∣₂ (∘∙-idˡ (suspMap m β)))

  module At₆ = JamesInvariant.With 9 19 (9 , refl) (8 , refl) β₀ (3 , refl) (2 , refl)
    using (module B; natural)
  module X = At 25 β₀ using (value)
  V = Stem.G 6 13

  abstract
    kills : z ℤ[ V ]· Six.generator ≡ 1π' 27
    kills = cong (z ℤ[ V ]·_) (sixth-stem-at-one 13)
      ∙ sym (At₆.natural W.square ∙ X.value)
      ∙ cong (fst At₆.B.H) (TwelveNuSquare.zero ∣ Stem.suspend 6 ν² 15 ∣₂)
      ∙ pres1 (snd At₆.B.H)

    scalar : (β : S₊∙ 28 →∙ S₊∙ 20) → z ℤ[ Next.Z ]· ∣ suspMap 27 β ∣₂ ≡ 1π' 29
    scalar β = InvolutionScalar.At.With.transfer {V} {Next.Z} Six.generator ∣ suspMap 27 β ∣₂
      (λ p → snotz (Six.detect 1 (Cubical.Algebra.Group.Base.GroupStr.·IdR (snd V) _ ∙ p)))
      (Six.period _) (two _) z kills

  triple = compGroupEquiv (Stem.step 8 10)
    (compGroupEquiv (Stem.step 8 11) (Stem.step 8 12))

  abstract
    suspended : (x : fst (Stem.G 8 10)) → isInKer Next.H (fst G.Current.attaching (fst (fst triple) x))
    suspended = ST.elim (λ _ → ST.isSetPathImplicit) λ β →
      JamesInvariant.With.natural 9 19 (9 , refl) (8 , refl) β (1 , refl) (0 , refl) W.square
      ∙ At.value 27 β ∙ scalar β

    zero : (x : fst (Stem.G 8 13)) → isInKer Next.H (fst G.Current.attaching x)
    zero x = cong (fst Next.H) (cong (fst G.Current.attaching) (sym (secEq (fst triple) x)))
      ∙ suspended (invEq (fst triple) x)

abstract
  vanishes : (x : fst Next.Y) → isInKer G.E x → isInKer Next.H x
  vanishes x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst Next.H) (sym t) ∙ zero v })
    (G.Current.preimage (3 , refl) (2 , refl) x p)
