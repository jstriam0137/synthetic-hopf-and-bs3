{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthInvolution where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import LowProducts using (η)
open import SuspensionComposition using (iterate)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class; suspended-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
open IsGroupHom

-- Desuspend the marked octonionic involution to the five-sphere.
-- There its two neighbours in ⟨2,u,η⟩ are already null composites.
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import UnstableClient using (double-injective; thirteen-six; fourteen-seven)
open import LowClassification using (thirteen-five)
open import StemSeven.Projection using (D₇)
open import MuProduct using (module Right)
open import OctonionicInvolution using (a; twice; live)
import PrimaryEpsilon as P
import StemSeven.JamesDescent as D
import UnstableFiveMono

A = π'Gr 11 (S₊∙ 5)
B = π'Gr 12 (S₊∙ 6)
E = suspMapπ'Hom {A = S₊∙ 5} 11

private
  module C = Chart 119 D₇ fourteen-seven
  module L = Chart 59 B thirteen-six
  opaque
    preimage : Σ[ x ∈ fst A ] fst D.double x ≡ ∣ a ∣₂
    preimage = T.rec (λ u v → Σ≡Prop (λ _ → S.squash₂ _ _)
      (isInjective→isMono D.double double-injective {fst u} {fst v} (snd u ∙ sym (snd v))))
      (λ { (v , t) → v , t ∙ snd r }) (D.descend (fst r))
      where
      r : Σ[ z ∈ fst D₇ ] pos 4 ℤ[ D₇ ]· z ≡ ∣ a ∣₂
      r = C.divide 29 4 refl ∣ a ∣₂ (multiply D₇ ∣ a ∣₂ 15 2
        ∙ cong (pos 15 ℤ[ D₇ ]·_) twice ∙ rUnitℤ· D₇ _)

    mono : isInjective P.E₅
    mono x p = decide (invEq e x) (secEq e x)
      where
      e : Fin 2 ≃ π' 13 (S₊∙ 5)
      e = fst thirteen-five
      decide : (i : Fin 2) → fst e i ≡ x → x ≡ 1π' 13
      decide = ℤ/2-elim {A = λ i → fst e i ≡ x → x ≡ 1π' 13}
        (λ q → sym q ∙ pres1 (snd thirteen-five))
        (λ q → Empty.rec (P.nonzero
          (cong (fst P.read) (cong (fst P.E₅) q ∙ p) ∙ pres1 (snd P.read))))

u : fst A
u = fst preimage

degree₂ = degree 4 2
Rep = Σ[ g ∈ (S₊∙ 12 →∙ S₊∙ 5) ] ∣ g ∣₂ ≡ u
Null : Rep → Type₀
Null (g , _) = degree₂ ∘∙ g ≡ const∙ _ _

opaque
  marked : fst D.double u ≡ ∣ a ∣₂
  marked = snd preimage

  nonzero : ¬ (u ≡ 1π' 12)
  nonzero p = live (sym marked ∙ cong (fst D.double) p ∙ pres1 (snd D.double))

  order : Period 2 A u
  order = double-injective _ (homPresℤ· D.double u (pos 2)
    ∙ cong (pos 2 ℤ[ D₇ ]·_) marked ∙ twice)

  last : (v : Rep) → ∣ fst v ∘∙ η 9 ∣₂ ≡ 1π' 13
  last (g , p) = mono _ (cong ∣_∣₂ (suspend-composite-at 11 12 g (η 9))
    ∙ cong (fst h) (cong (fst E) p ∙ sym (snd r)) ∙ homPresℤ· h (fst r) (pos 2)
    ∙ Right.twice (S₊∙ 6) 10 (fst r))
    where
    h : Cubical.Algebra.Group.Morphisms.GroupHom B (π'Gr 13 (S₊∙ 6))
    h = Right.by-η (S₊∙ 6) 10
    r : Σ[ z ∈ fst B ] pos 2 ℤ[ B ]· z ≡ fst E u
    r = L.divide 29 2 refl (fst E u) (multiply B (fst E u) 15 2
      ∙ cong (pos 15 ℤ[ B ]·_) (send {n = 2} E u order) ∙ rUnitℤ· B _)

  first : (v : Rep) → ∣ degree₂ ∘∙ fst v ∣₂ ≡ 1π' 12
  first (g , p) = UnstableFiveMono.injective _ (cong ∣_∣₂ (suspend-composite-at 4 11 degree₂ g)
    ∙ cong (S.map (_∘∙ suspMap 11 g)) (suspended-degree-class 4 2)
    ∙ target-degree g 2 ∙ cong (pos 2 ℤ[ B ]·_) (cong (fst E) p)
    ∙ send {n = 2} E u order)
