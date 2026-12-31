{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontIdentity where

-- Read the fourth incidence as an equation of actual functions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

private module ProbeFrontWord where
  -- Project the incidence onto the first three factors of the front.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.HITs.Susp.Base using (north; south; merid)
  open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop∙; cup-loop-zero)
  open import MarkedSecondLayer using (K; O; L; H; pad; module Projection)
  open import MarkedAdjointBoundary using (boundary; adj)
  open import LoopFiberBoundary using (proj)
  import LoopFamilyReadout as F
  import LoopIncidence
  open import ProbeFrontCore using (module At-point; high) renaming (L to D)
  import ProbeTopMismatch as T
  open import ProbeFrontRow using (entry)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)

  module R = F.At D entry

  reset : typ D → typ T.A → typ D
  reset (x , y , z , b , _) t = x , y , z , b , t
  short : D →∙ Ω H
  short = (λ s → fst high (reset s (pt T.A))) , snd high
  private
    a : D →∙ Ω L
    fst a u j i = cup-loop (F.d (fst i)) (fst (entry (fst i)) u) j
    snd a t j i = snd (cup-loop∙ (F.d (fst i)) ∘∙ entry (fst i)) t j

    adjoint : R.v ≡ Iso.fun ΩSuspAdjointIso a
    fst (adjoint i) north = pt L
    fst (adjoint i) south = pt L
    fst (adjoint i) (merid u j) = fst a u j
    snd (adjoint i) = refl

    at : (u : typ D) (i : Fin 11) →
      Path (pt L i ≡ pt L i) (λ j → fst pad (fst short u) j i) (λ j → fst a u j i)
    at u (0 , tt) = sym (cup-loop-zero 45)
    at u (1 , tt) = sym (cup-loop-zero 47)
    at u (2 , tt) = sym (cup-loop-zero 48)
    at u (3 , tt) = refl
    at u (4 , tt) = refl
    at u (5 , tt) = refl
    at u (6 , tt) = refl
    at u (7 , tt) = sym (cup-loop-zero 60)
    at u (8 , tt) = sym (cup-loop-zero 61)
    at u (9 , tt) = sym (cup-loop-zero 63)
    at u (10 , tt) = sym (cup-loop-zero 75)
    abstract
      reads : pad ∘∙ short ≡ adj R.v
      reads = →∙Homogeneous≡ {f∙ = pad ∘∙ short} {g∙ = a} (isHomogeneousPath _ _)
        (funExt λ u i j k → at u k i j)
        ∙ sym (cong adj adjoint ∙ Iso.ret ΩSuspAdjointIso a)

      thin : (f : typ T.A → typ (K 55)) → (x : typ T.A) → f x ≡ f (pt T.A)
      thin f x = cong (λ j → fst j x)
        (isConnected→∙ {A = T.A} {B = typ (K 55) , f (pt T.A)} 57 0
          (isConnectedSubtr 57 4 T.connected) (hLevelEM ℤ/2 55) (f , refl) (const∙ _ _))

  module On {X : Pointed₀} (p : X →∙ L) (o : fiber∙ p →∙ O) where
    module J = Projection p o using (letter; reads)
    open LoopIncidence.Along {U = D} p R.v using (j)
    k = J.letter ∘∙ high
    private
      abstract
        projects : proj o ∘∙ (J.letter ∘∙ short) ≡ j
        projects = sym (∘∙-assoc (proj o) J.letter short) ∙ cong (_∘∙ short) J.reads
          ∙ ∘∙-assoc (boundary p) pad short ∙ cong (boundary p ∘∙_) reads

    abstract
      compare : (f : fiber∙ p →∙ K 55) → f ∘∙ (proj o ∘∙ k) ≡ f ∘∙ j
      compare f = →∙Homogeneous≡ {g∙ = f ∘∙ (proj o ∘∙ (J.letter ∘∙ short))}
        (isHomogeneousEM {G = ℤ/2} 55)
        (funExt λ u → thin (λ z → fst f (fst (fst k (reset u z)))) (At-point.rest u))
        ∙ cong (f ∘∙_) projects

open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import ProbeFrontCore using (L; module At-point)
open import StableProfiles using (P2)
import LoopFamilyReadout as F
open import PointwiseAdem using (E; add)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import Cubical.Foundations.Isomorphism using (Iso)

import ProbeFrontRow
import FreeSteenrodLayer
import StableTimeline
open import StableTower using (T₁₂)
import MarkedLowStage

part : E 51 → E 52 → E 55
part x y = add 55 (Sq⁺ 52 3 y) (Sq⁺ 51 4 x)
word : typ L → E 55
word l = add 55 (Sq⁺ 53 2 (At-point.a5 l)) (part (At-point.a3 l) (At-point.a4 l))
module Over (tower : T₁₂) where
  open StableTimeline.Over tower using (t₃; X₃; o₃; module R₃′; module B₂)
  open MarkedLowStage.Over X₃ o₃ using (low)
  private
    module A = ProbeFrontWord.On B₂.S.q low using (compare; k)
    module Layer = FreeSteenrodLayer.Layer P2 43 using (fundamental; reads)
    module S = ProbeFrontWord.R.On B₂.S.q Layer.fundamental Layer.reads using (reads)
    f = o₃ (4 , tt)
    g : L →∙ K 55
    g = f ∘∙ ((fst , refl) ∘∙ A.k)
    open ProbeFrontRow using (entry; module V)
    h = SqRed⁺ 53 2 ∣ entry 5 ∣₂ V.+ (SqRed⁺ 52 3 ∣ entry 4 ∣₂ V.+ SqRed⁺ 51 4 ∣ entry 3 ∣₂)
    abstract
      reads : ∣ g ∣₂ ≡ h
      reads = cong ∣_∣₂ (A.compare f)
        ∙ S.reads (4 , tt) ∣ f ∣₂ (R₃′.incidence (snd t₃) (4 , tt)) ∙ ProbeFrontRow.reads

  Identity = (l : typ L) → fst f (fst (fst A.k l)) ≡ word l
  abstract
    possible : T.∥ Identity ∥₁
    possible = T.map (λ e l → cong (λ j → fst j l) e) (Iso.fun ST.PathIdTrunc₀Iso reads)
