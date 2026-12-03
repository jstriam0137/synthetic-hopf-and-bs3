{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PointedInitialLiftRealization where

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

import HopfInvariantOne.Geometry.CofiberCounit as Cone

module Sphere (k a d : ℕ)
  (f : S₊∙ (suc a) →∙ S₊∙ (2 + k)) where
  module B = Bottom.Sphere k
  module I = B.P.I
  A = S₊∙ (suc a)
  X = S₊∙ (2 + k)
  N = 2 + k
  F = I.S.next
  C = cofib∙ (f .fst)
  LiftData = Σ[ u ∈ (A →∙ F) ] (I.S.projection ∘∙ u ≡ f)
  Result = Σ[ w ∈ LiftData ] Σ[ χ ∈ (typ F → EM ℤ/2 d) ]
    ¬ (coHomFun d (w .fst .fst) ST.∣ χ ∣₂ ≡ 0ₕ d)

  private
    K = EM ℤ/2 N
  Obs : (q : typ X → K) (k₀ : K) → Type₀
  Obs q k₀ = Σ[ h ∈ ((v : typ A) → q (f .fst v) ≡ k₀) ]
      Σ[ χ ∈ (fiber q k₀ → EM ℤ/2 d) ]
      ¬ (ST.∣ (λ v → χ (f .fst v , h v)) ∣₂ ≡ 0ₕ d)

  realize : Obs (I.fundamental .fst) (0ₖ N) → PT.∥ Result ∥₁
  realize (h , χ , nz) = PT.map make fillers
    where
    U : typ A → typ F
    U v = f .fst v , funExt λ _ → h v
    G : typ X → Type₀
    G x = I.fundamental .fst x ≡ 0ₖ N
    P : Type₀
    P = PathP (λ i → G (f .snd i)) (h (pt A)) (I.fundamental .snd)
    connected : isConnected 3 K
    connected = isConnectedSubtr 3 k (subst (λ d → isConnected d K) (+-comm 3 k) (isConnectedEM N))
    G₀ = G (pt X)
    left : G₀
    left = transport (cong G (f .snd)) (h (pt A))
    right : G₀
    right = I.fundamental .snd
    cap : isConnected 2 G₀
    cap = isConnectedPath 2 connected (I.fundamental .fst (pt X)) (0ₖ N)
    eqs : T.hLevelTrunc 1 (left ≡ right)
    eqs = isConnectedPath 1 cap left right .fst
    lift-path : left ≡ right → P
    lift-path = toPathP {A = λ i → G (f .snd i)}
    fillers : PT.∥ P ∥₁
    fillers = T.rec PT.squash₁ (λ p → PT.∣ lift-path p ∣₁)
      eqs

    make : P → Result
    make p = (u , ΣPathP (refl , sym (rUnit (f .snd)))) ,
      (λ z → χ (z .fst , cong (λ q → q fzero) (z .snd))) , nz
      where
      u : A →∙ F
      u = U , ΣPathP (f .snd , (λ i t b → p i t))

