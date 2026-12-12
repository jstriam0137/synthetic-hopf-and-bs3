{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module BS3Cross where

-- A section over the complex fourth stage forced by a vanishing
-- multiple of the specified stable octonionic projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Stable using (K; stabilize; bridge; comparison-path)
open import StemSeven.Projection using (G)
open import StemSeven.FourthStem using (eta-onto)
open import BS3OctonionicProjection using (projection)
open import BS3LoopClass using (loop-projection; stable)
import CrossProjection
import BS3Diagonal as D

module B = D.B
module P = CrossProjection.On B.BS3∙ B.sphere-to-loops B.connected
module A = P.At D.t D.base D.over-three
open A public using (HS; HT; Maps; Result; marked)

private
  σ = stabilize projection
  x = ST.∣ suspMap 14 loop-projection ∣₂

  lift-null : (k : ℕ) → pos k ℤ[ K ]· σ ≡ GroupStr.1g (snd K) → P.Power.Null k
  lift-null k h = sym (retEq (fst bridge) _)
    ∙ cong (invEq (fst bridge)) (homPresℤ· (GroupEquiv→GroupHom bridge) x (pos k)
      ∙ cong (pos k ℤ[ K ]·_) (comparison-path loop-projection ∙ sym stable)
      ∙ h ∙ sym (IsGroupHom.pres1 (snd bridge)))
    ∙ retEq (fst bridge) (GroupStr.1g (snd G))

abstract
  diagonal : (k : ℕ) → pos k ℤ[ K ]· σ ≡ GroupStr.1g (snd K) → T.∥ Result (16 · k) ∥₁
  diagonal k h = T.rec T.squash₁ (A.extend eta-onto k)
    (P.Power.null→extension k (lift-null k h))

  five : pos 48 ℤ[ K ]· σ ≡ GroupStr.1g (snd K) → T.∥ Result 768 ∥₁
  five = diagonal 48

  three : pos 80 ℤ[ K ]· σ ≡ GroupStr.1g (snd K) → T.∥ Result 1280 ∥₁
  three = diagonal 80
