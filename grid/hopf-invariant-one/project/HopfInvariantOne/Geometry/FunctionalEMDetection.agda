{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FunctionalEMDetection where

-- Positive Sq^i on a two-cell cofiber is detected by a cohomology
-- class on the ACTUAL first EM fiber. Its pullback along a pointed
-- lift of the attaching map is nonzero, in degree N+i-1.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM; Iso-EM-ΩEM+1-gen)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHomFun; 0ₕ; 0ₕ∙)



import HopfInvariantOne.Geometry.CofiberBottomGenerator as Bottom
import HopfInvariantOne.Geometry.FunctionalCofiberOperation as Operation
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.PointedInitialLiftRealization as Real

module Sphere (k a d : ℕ) (above : 2 + k ≤ suc a) (off : ¬ (suc d ≡ 2 + k))
  (θ : EM∙ ℤ/2 (2 + k) →∙ EM∙ ℤ/2 (suc d))
  (f : S₊∙ (suc a) →∙ S₊∙ (2 + k)) where
  module B = Bottom.Sphere k
  module I = B.P.I
  A = S₊∙ (suc a)
  X = S₊∙ (2 + k)
  N = 2 + k
  F = I.S.next
  C = cofib∙ (f .fst)
  module R = Real.Sphere k a d f
  open R public using (LiftData; Result; Obs; realize)

  module Representative (z : C →∙ EM∙ ℤ/2 N)
    (nz : ¬ (ST.∣ θ ∘∙ z ∣₂ ≡ 0ₕ∙ (suc d))) where
    module BZ = B.Cone a above f z
    module O = Operation.Cone (f .fst) (z .fst) (θ .fst)
    private
      apex = cong (θ .fst) (z .snd) ∙ θ .snd
      not-null : ¬ ((c : typ C) → θ .fst (z .fst c) ≡ O.v₀)
      not-null h = nz (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc d))
        (funExt λ c → h c ∙ apex)))
      generator : BZ.restriction ≡ I.fundamental
      generator = BZ.bottom-generator (λ h → not-null (λ c → cong (θ .fst) (h c)))

      null-on-sphere : PT.∥ ((b : typ X) → θ .fst (O.q b) ≡ O.v₀) ∥₁
      null-on-sphere = PT.map (λ p b → (λ i → p i .fst b) ∙ sym apex)
        (Iso.fun ST.PathIdTrunc₀Iso (I.other-degree d off ST.∣ θ ∘∙ BZ.restriction ∣₂))

      raw : ((b : typ X) → θ .fst (O.q b) ≡ O.v₀) → Obs O.q O.k₀
      raw H = (λ a → O.lifted a .snd) , (λ x → Iso.inv e (D.operation x)) , detected
        where
        module D = O.Null H
        e = Iso-EM-ΩEM+1-gen {G = ℤ/2} d O.v₀
        detected : ¬ (ST.∣ (λ v → Iso.inv e (D.operation (O.lifted v))) ∣₂ ≡ 0ₕ d)
        detected p = PT.rec (λ ()) (λ h → D.detects not-null (Iso.fun e (0ₖ d) ,
          λ a → sym (Iso.sec e _) ∙ cong (Iso.fun e) (funExt⁻ h a))) (Iso.fun ST.PathIdTrunc₀Iso p)

      into-stage : Obs O.q O.k₀ → Obs (I.fundamental .fst) (0ₖ N)
      into-stage = transport (λ i → Obs (generator i .fst) (z .snd i))

    detection : PT.∥ Result ∥₁
    detection = PT.rec PT.squash₁ (λ H → realize (into-stage (raw H))) null-on-sphere

