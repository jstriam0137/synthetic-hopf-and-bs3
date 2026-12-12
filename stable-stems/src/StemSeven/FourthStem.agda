{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FourthStem where

open import Cubical.Foundations.Prelude

private
  module TripleSuspension where
    -- The suspension π₆ S² → π₇ S³ vanishes.  The suspended Hopf map
    -- after a suspension is detected by the Hopf invariant modulo two.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎)
    open import Cubical.Data.Nat.Mod using (<→mod≡id)
    open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
    open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; rUnitℤ·; ℤ·-negsuc; distrℤ·)
    open import HopfLiftDesuspension using (lift-over-sphere; suspend-composite-at)
    import HopfKernel.WhiteheadSquare as Squares
    open Squares.Four using (whitehead-invariant)
    open import FiveSphereFactor using (five-four-square)
    open import SuspendedEtaChain using (η₃; η₄)
    open import StemSeven.JamesFibre using (Map; Chart)
    open import StemSeven.TripleTop using (Triples)
    import StemSeven.TripleNormal as Normal
    open import StemSeven.JamesEta using (module W₄)
    import StemSeven.JamesCoordinates as C
    import StemSeven.EtaPre as Pre
    import StemSeven.JamesSuspension as S

    private
      open IsGroupHom
      U = W₄.G
      V = W₄.GΣ
      T = π'Gr 7 (S₊∙ 4)
      module G = GroupStr (snd U)
      module R = GroupStr (snd V)
      module K = GroupStr (snd T)
      H = GroupHom-HopfInvariant-π' 2
      measure = compGroupHom W₄.E (π'∘∙Hom 7 η₄)

      module Involution (x : fst T) (twice : x K.· x ≡ K.1g) where
        unit : (k : ℤ) → abs k ≡ 1 → k ℤ[ T ]· x ≡ x
        unit k p with abs→⊎ k 1 p
        ... | inl r = cong (_ℤ[ T ]· x) r ∙ K.·IdR _
        ... | inr r = cong (_ℤ[ T ]· x) r ∙ GroupTheory.·CancelL T x (K.·InvR x ∙ sym twice)

        two : (k : ℤ) → abs k ≡ 2 → k ℤ[ T ]· x ≡ K.1g
        two k p with abs→⊎ k 2 p
        ... | inl r = cong (_ℤ[ T ]· x) r ∙ cong (x K.·_) (K.·IdR _) ∙ twice
        ... | inr r = cong (_ℤ[ T ]· x) r ∙ ℤ·-negsuc T 1 x
          ∙ cong K.inv (cong (x K.·_) (K.·IdR x) ∙ twice) ∙ GroupTheory.inv1g T

    module On (q : Map) (s : Chart q) (cover : Triples (pos 3 ℤ[ V ]· fst W₄.E ST.∣ q ∣₂)) where
      private
        Q = ST.∣ q ∣₂
        x = fst measure Q
        pre = Pre.With.At.by q (S₊∙ 4)
        twice : x K.· x ≡ K.1g
        twice = sym (pres· (snd pre) ST.∣ η₄ ∣₂ ST.∣ η₄ ∣₂)
          ∙ cong (fst pre) (five-four-square ST.∣ η₄ ∣₂) ∙ pres1 (snd pre)
        module Power = Involution x twice
        χ : GroupHom ℤGroup T
        χ = (_ℤ[ T ]· x) , makeIsGroupHom (distrℤ· T x)
        value = compGroupHom H χ
        module D = C.On q s 6

        on-q : fst measure Q ≡ fst value Q
        on-q = sym (Power.unit (fst H Q) (S.unit q s))

        on-w : fst measure W₄.square ≡ fst value W₄.square
        on-w = cong (fst (π'∘∙Hom 7 η₄)) W₄.square-suspends-to-zero
          ∙ pres1 (snd (π'∘∙Hom 7 η₄))
          ∙ sym (Power.two (fst H W₄.square) whitehead-invariant)

        module N = Normal.At U V W₄.E Q W₄.square W₄.kernel→multiple cover
        module Read = N.Compare T measure value on-w on-q
        order : (z : fst U) → fst measure z K.· fst measure z ≡ K.1g
        order = ST.elim (λ _ → isProp→isSet (K.is-set _ _)) λ g →
          sym (pres· (snd (Pre.With.At.by g (S₊∙ 4))) ST.∣ η₄ ∣₂ ST.∣ η₄ ∣₂)
          ∙ cong (fst (Pre.With.At.by g (S₊∙ 4))) (five-four-square ST.∣ η₄ ∣₂)
          ∙ pres1 (snd (Pre.With.At.by g (S₊∙ 4)))

        agree : (z : fst U) → fst H z ≡ pos 0 → fst measure z ≡ K.1g
        agree z p = sym (K.·IdR y) ∙ cong (y K.·_) (sym (cong (y K.·_) (K.·IdR y) ∙ order z))
          ∙ sym (homPresℤ· measure z (pos 3)) ∙ Read.agree z ∙ homPresℤ· value z (pos 3)
          ∙ cong (pos 3 ℤ[ T ]·_) (cong (fst χ) p ∙ pres1 (snd χ)) ∙ rUnitℤ· T (pos 3)
          where y = fst measure z

        kill : (f : S₊∙ 6 →∙ S₊∙ 3) →
          ST.∣ η₃ ∘∙ suspMap 5 f ∣₂ ≡ 1π' 7
        kill f = D.injective _ (cong (fst D.∂)
          (cong ST.∣_∣₂ (suspend-composite-at 3 6 η₃ (suspMap 5 f))
            ∙ agree ST.∣ suspMap 5 f ∣₂ (S.first-invariant ST.∣ f ∣₂)) ∙ pres1 (snd D.∂))

      vanishes : (f : S₊∙ 6 →∙ S₊∙ 2) → ST.∣ suspMap 5 f ∣₂ ≡ 1π' 7
      vanishes f = cong ST.∣_∣₂ (cong (suspMap 5) (sym (snd pair))
        ∙ suspend-composite-at 2 5 HopfMap (fst pair)) ∙ kill (fst pair)
        where pair = lift-over-sphere 3 f

-- No octonionic map and no third-stem chart are parameters here.
-- Tripling preserves every exponent-two readout used in the argument.
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')
open import StemSeven.JamesHalfEta using (Bottom)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.JamesTop using (FibreDescent)
open import StemSeven.JamesResidual using (TwoCosets)
open import StemSeven.JamesThirdCell using (Nonzero; descent)
open import StemSeven.JamesExplicitThree using (degree-three)
open import StemSeven.ThirdPrimary public using (q; chart)
open import StemSeven.ThirdPrimary using (a; covers)
import StemSeven.JamesEtaOnto as Onto

import StemSeven.TripleBoundary as B
import StemSeven.TripleTop as Top

abstract
  suspension-zero : Bottom
  suspension-zero = TripleSuspension.On.vanishes q chart covers

  eta-onto : EtaOnto
  eta-onto = Onto.from-bottom q chart suspension-zero

  fourth-stem : isContr (π' 11 (S₊∙ 7))
  fourth-stem = B.On.fourth-stem q chart covers eta-onto

  two-cosets : Nonzero → TwoCosets
  two-cosets nz = Top.two a covers (descent nz degree-three)
