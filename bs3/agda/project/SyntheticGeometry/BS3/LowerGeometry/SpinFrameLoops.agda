{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.SpinFrameLoops where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.AxisFrames as I
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
import SyntheticGeometry.BS3.LowerGeometry.SpinFrameModel as M
import SyntheticGeometry.Cellular.LowerOrbit.CharacterRealization as R

pi-equiv-at : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
  (e : X ≃ Y) (x : X) → πGr 0 (X , x) .fst ≃ πGr 0 (Y , e .fst x) .fst
pi-equiv-at e x = isoToEquiv
  (ST.setTruncIso (equivToIso (congEquiv {x = x} {y = x} e)))

module Sphere (V : Type₀) (anti : V → V) (connected : isConnected 3 V)
  (degree : Tr.∥ (V → K.K) ∥ 2)
  (charts : PT.∥ Σ[ e ∈ V ≃ S₊ 2 ] degree ≡ Tr.∣ Tr.∣_∣ₕ ∘ e .fst ∣ₕ ∥₁) where
  module S = M.Sphere V anti connected degree charts using (norm; zero; module Data)

  module Produced (norm-component : Tr.map S.norm degree ≡ Tr.∣ S.zero ∣ₕ) where
    module D = S.Data norm-component using
      (Lifts; Hopf; Total; lifts-groupoid; lifts-loops; projection-connected; frames-equivalence)
    module F = I.Intrinsic anti using (Frames)

    total-one-type : Tr.∥ D.Total ∥ 3 ≃ D.Lifts
    total-one-type = compEquiv
      (isoToEquiv (connectedTruncIso 3 (fst {B = D.Hopf})
        (isConnectedFunSubtr 3 1 fst D.projection-connected)))
      (Tr.truncIdempotent≃ 3 D.lifts-groupoid)

    abstract
      total-pi-two : (t : D.Total) → PT.∥ πGr 0 (D.Total , t) .fst ≃ Bool ∥₁
      total-pi-two t = PT.map
        (compEquiv (compEquiv
          (isoToEquiv (R.truncation-loop-iso (D.Total , t) .fst))
          (congEquiv {x = Tr.∣ t ∣ₕ} {y = Tr.∣ t ∣ₕ} total-one-type)))
        (D.lifts-loops (t .fst))

    abstract
      frame-pi-two : (t : F.Frames) → PT.∥ πGr 0 (F.Frames , t) .fst ≃ Bool ∥₁
      frame-pi-two t = subst
        (λ t → PT.∥ πGr 0 (F.Frames , t) .fst ≃ Bool ∥₁)
        (secEq D.frames-equivalence t)
        (PT.map
          (compEquiv (invEquiv (pi-equiv-at D.frames-equivalence (invEq D.frames-equivalence t))))
          (total-pi-two (invEq D.frames-equivalence t)))
