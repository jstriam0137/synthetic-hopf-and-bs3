{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaStarCone where

-- The two nullhomotopies of ⟨σ,2σ,η⟩ at S⁴⁶. The bottom target
-- can be replaced by a stage of a resolution carrying σ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
import DoubledCone
open ST using (∣_∣₂)

module Level = DoubledCone.LevelAt 58
open Level public using (two; Twice; module M)
private
  module A = Stem 1
  module R = GroupStr (snd (A.G 57))

  abstract
    desuspend : (h : S₊∙ 61 →∙ S₊∙ 60) →
      PT.∥ Σ[ b ∈ (S₊∙ 60 →∙ S₊∙ 59) ] suspMap 59 b ≡ h ∥₁
    desuspend h = descend (invEq e ∣ h ∣₂) (secEq e ∣ h ∣₂)
      where
      e : fst (A.G 56) Cubical.Foundations.Equiv.≃ fst (A.G 57)
      e = fst (A.step 56)
      descend : (x : fst (A.G 56)) → fst e x ≡ ∣ h ∣₂ →
        PT.∥ Σ[ b ∈ (S₊∙ 60 →∙ S₊∙ 59) ] suspMap 59 b ≡ h ∥₁
      descend = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁))
        λ b p → PT.map (λ q → b , q) (Iso.fun ST.PathIdTrunc₀Iso p)

    binary : (x : fst (A.G 57)) → (x R.· x) ≡ 1π' 61
    binary x = cong (x R.·_) (sym (R.·IdR x)) ∙ Chart.period 1 _ (first 57) x

module At {X : Pointed₀} (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53)
  (h : S₊∙ 61 →∙ S₊∙ 60) where
  module D = Level.At u a h
  open D public using (g; module Cone; C; Moore; Left; Right; extension; coextension;
    projection; T; triangle; extends; restricts; projects; left; module Character)

  abstract
    right : PT.∥ Right ∥₁
    right = PT.rec PT.squash₁ (λ { (b , e) → D.Suspended.right b e (binary ∣ h ∣₂) })
      (desuspend h)

    bracket : Twice {X} ∣ u ∘∙ a ∣₂ ≡ 1π' 60 → PT.∥ Left × Right ∥₁
    bracket p = PT.map2 _,_ (left p) right
