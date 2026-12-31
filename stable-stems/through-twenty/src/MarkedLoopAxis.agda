{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedLoopAxis where

-- The three-variable loop family lies on the high tail.  Its lift
-- through the two lowest observations is natural in the source.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop∙; cup-loop-zero)
open import MarkedSecondLayer using (K; O; L; H; pad; trim; module Projection)
open import MarkedAdjointBoundary using (boundary; adj)
open import LoopFiberBoundary using (proj)
import LoopFamilyReadout as F
import LoopIncidence
import ProjectiveAxisSupport

module Axis (U : Pointed₀) (x v : U →∙ K 51) (w : U →∙ K 61) where
  module A = ProjectiveAxisSupport.On U x v w
  module T = F.At U A.entry
  open A public using (entry)

  a : U →∙ Ω L
  fst a u j i = cup-loop (F.d (fst i)) (fst (entry (fst i)) u) j
  snd a t j i = snd (cup-loop∙ (F.d (fst i)) ∘∙ entry (fst i)) t j

  high : U →∙ Ω H
  high = trim ∘∙ a

  private
    adjoint : T.v ≡ Iso.fun ΩSuspAdjointIso a
    fst (adjoint i) north = pt L
    fst (adjoint i) south = pt L
    fst (adjoint i) (merid u j) = fst a u j
    snd (adjoint i) = refl

    at : (u : typ U) (i : Fin 11) →
      Path (pt L i ≡ pt L i) (λ j → fst pad (fst high u) j i) (λ j → fst a u j i)
    at u (0 , tt) = sym (cup-loop-zero 45)
    at u (1 , tt) = sym (cup-loop-zero 47)
    at u (2 , tt) = sym (cup-loop-zero 48)
    at u (suc (suc (suc i)) , _) = refl

  abstract
    reads : pad ∘∙ high ≡ adj T.v
    reads = →∙Homogeneous≡ {f∙ = pad ∘∙ high} {g∙ = a} (isHomogeneousPath _ _)
      (funExt λ u i j k → at u k i j)
      ∙ sym (cong adj adjoint ∙ Iso.ret ΩSuspAdjointIso a)

module On {X : Pointed₀} (p : X →∙ L) (o : fiber∙ p →∙ O)
  (U : Pointed₀) (x v : U →∙ K 51) (w : U →∙ K 61) where
  module A = Axis U x v w
  module J = Projection p o
  open A public using (high)
  open LoopIncidence.Along {U = U} p A.T.v public using (j)

  k : U →∙ fiber∙ o
  k = J.letter ∘∙ high

  abstract
    projects : proj o ∘∙ k ≡ j
    projects = sym (∘∙-assoc (proj o) J.letter high) ∙ cong (_∘∙ high) J.reads
      ∙ ∘∙-assoc (boundary p) pad high ∙ cong (boundary p ∘∙_) A.reads

  module Pull {V : Pointed₀} (g : V →∙ U) where
    private module B = Axis V (x ∘∙ g) (v ∘∙ g) (w ∘∙ g)
    private
      read : (u : typ V) (i : Fin 8) →
        Path (pt H i ≡ pt H i) (λ j → fst B.high u j i) (λ j → fst high (fst g u) j i)
      read _ (0 , _) = refl
      read _ (1 , _) = refl
      read _ (2 , _) = refl
      read _ (3 , _) = refl
      read _ (4 , _) = refl
      read _ (5 , _) = refl
      read _ (6 , _) = refl
      read _ (7 , _) = refl

    abstract
      natural : B.high ≡ high ∘∙ g
      natural = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ u i j a → read u a i j)

  abstract
    along : {V : Pointed₀} (g : V →∙ U) →
      J.letter ∘∙ Axis.high V (x ∘∙ g) (v ∘∙ g) (w ∘∙ g) ≡ k ∘∙ g
    along g = cong (J.letter ∘∙_) (Pull.natural g) ∙ sym (∘∙-assoc J.letter high g)
