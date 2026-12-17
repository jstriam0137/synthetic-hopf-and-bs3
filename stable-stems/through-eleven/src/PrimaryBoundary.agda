{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryBoundary where

-- The bottom part of δ : π₁₇(S⁹) → π₁₅(F) is covered by the
-- composites of w₄ with suspensions of maps from S¹⁴ to S⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.ClassicalLow using (first; module H)
open import SuspendedEtaChain using (η₃)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfLiftDesuspension using (suspend-composite-at)
open import HopfKernel.Brunerie using (module Quaternionic)
open import SevenFibreHopf using (module Adj)
open import FiveFibre using (James; Agreement)
open import EtaEvenLift using (Two; module Along)
import StemSeven.EtaPre as P
import FiveFibre
import SevenAlgebra
import SevenDescent as D
import EightDescent as L
import MuClassification as M
import EtaAdjointBoundary
import EtaFourFibre
open IsGroupHom
open import PrimaryProjection using (term; Input)
module W = Quaternionic

A = π'Gr 14 (S₊∙ 4)
E = suspMapπ'Hom {A = S₊∙ 4} 14
η₁₃ = H.suspend η₃ 10
η₁₄ = H.suspend η₃ 11

private
  module A = GroupStr (snd A)
  module X = Adj (S₊∙ 4) 6
  module R = Adj (S₊∙ 4) 14
  abstract
    period : {Y : Pointed₀} {n : ℕ} (β : S₊∙ 14 →∙ S₊∙ (suc n)) →
      Two (π'Gr 14 (S₊∙ (suc (suc n)))) → (v : π' (suc (suc n)) Y) →
      isInKer (P.With.At.by β Y) (pos 2 ℤ[ π'Gr (suc n) Y ]· v)
    period {Y} β two v = homPresℤ· (P.With.At.by β Y) v (pos 2)
      ∙ S.elim (λ z → S.isSetPathImplicit {x = pos 2 ℤ[ π'Gr 14 Y ]· fst (P.With.At.by β Y) z}
        {y = 1π' 15}) (λ f → sym (homPresℤ· (π'∘∙Hom 14 f) S.∣ suspMap 13 β ∣₂ (pos 2))
          ∙ cong (fst (π'∘∙Hom 14 f)) (two _) ∙ pres1 (snd (π'∘∙Hom 14 f))) v

Composite : fst A → Type₀
Composite a = Σ[ v ∈ Input ] Σ[ k ∈ ℤ ] k ℤ[ A ]· term v ≡ a

module On (h : James) (p : Agreement h) where
  module V = EtaFourFibre.On h p
  open V using (module F; module G; include)
  open FiveFibre.On h p using (j)
  module B = EtaAdjointBoundary.On {X = S₊∙ 9} h
  private
    K = π'Gr 14 F.fib
    module K = GroupStr (snd K)
    g = F.fib→A 6
    i = G.A→B 6
  d = B.δ 14

  Good : fst L.A₉ → Type₀
  Good x = T.∥ Σ[ a ∈ fst A ] Composite a × (fst include a ≡ fst d x) ∥₁

  private
    abstract
      compare : (x : fst W.G) → fst W.E x ≡ fst X.up (fst g (fst i x))
      compare = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 6 u)
        ∙ cong (fst X.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      onto : isSurjective (compGroupHom i g)
      onto y = T.map (λ { (v , q) → v , isoFunInjective (fst X.adj) _ _ (sym (compare v) ∙ q) })
        (W.suspension-onto (fst X.up y))

  abstract
    primary : (v : π' 14 (S₊∙ 6)) → Good (fst D.lower v)
    primary = S.elim (λ _ → isProp→isSet T.squash₁) λ v →
      let u = S.∣ idfun∙ (S₊∙ 9) ∣₂
          b = P.With.At.by v (S₊∙ 4)
      in T.rec T.squash₁ (λ { (a , z , r) → T.map
        (λ { (k , path) → fst b a ,
            (v , k , sym (cong (fst b) (sym path) ∙ homPresℤ· b W.square k)) ,
            (P.With.commute v j a ∙ r ∙ sym (B.natural v u)
              ∙ cong (fst d) (cong S.∣_∣₂ (∘∙-idˡ (suspMap 15 (suspMap 14 (suspMap 13 v)))))) })
        (W.kernel→multiple a (compare a ∙ cong (fst X.up) z ∙ pres1 (snd X.up))) })
        (Along.At.relative j 5 (Chart.period 1 _ (second-stem 0)) V.halves₆
          (P.With.At.by v F.fib) (period v SevenAlgebra.source) g onto
          (fst (B.δ 6) u) (B.zero 6 u))

    compare-large : (x : fst A) → fst E x ≡ fst R.up (fst V.project (fst include x))
    compare-large = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 14 u)
      ∙ cong (fst R.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

    boundary : (x : fst A) → isInKer E x → isInIm d (fst include x)
    boundary x e = B.exact 14 (fst include x)
      (isoFunInjective (fst R.adj) _ _ (sym (compare-large x) ∙ e ∙ sym (pres1 (snd R.up))))
