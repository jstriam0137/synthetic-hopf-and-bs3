{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthFourthTest where

-- Two tests for a homomorphism to descend through the suspension on
-- π₁₆(S⁴). The exceptional boundary is itself a right η multiple of
-- a boundary in degree fifteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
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
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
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
import FiveClassification
import SixClassification as Six
import SevenFibre
import HopfCoordinates as Charts
import SevenLiftDeath as D
import NineKernel
import NineWhitehead
import CriticalSuspension
import TwelfthLower
open TwelfthLower.AtFive using (module Through)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import FibreCohomology using (fibre)
open import LoopDetection using (Mod)
import NineJamesDetection as Detection
import FiveFibreCore
import FiveRestriction as Restr
import FiveColumns
import JamesSixteen
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import ThreeByThree using (send)

import EightDescent as L
import MuClassification as M
import EtaAdjointBoundary
import EtaFourFibre
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import SevenClassification
open IsGroupHom
module W = Quaternionic

A = π'Gr 15 (S₊∙ 4)
E = suspMapπ'Hom {A = S₊∙ 4} 15
η₁₃ = H.suspend η₃ 10
η₁₄ = H.suspend η₃ 11

module Values where
  module A = GroupStr (snd A)
  module X = Adj (S₊∙ 4) 6
  module R = Adj (S₊∙ 4) 15
  up = compGroupHom SevenFibre.E₆ D.upper
  abstract
    binary : Two (π'Gr 15 (S₊∙ 7))
    binary v = T.rec (S.squash₂ _ _) (λ c →
      let e = SevenClassification.at-seven c in
      subst (λ z → pos 2 ℤ[ π'Gr 15 (S₊∙ 7) ]· z ≡ 1π' 16) (secEq (fst e) v)
        (send {n = 2} (GroupEquiv→GroupHom e) (invEq (fst e) v) (small _))) M.exists
      where
      two : Two M.C₂
      two = ℤ/2-elim {A = λ i → pos 2 ℤ[ M.C₂ ]· i ≡ GroupStr.1g (snd M.C₂)} refl refl
      small : Two SevenClassification.Q
      small ((a , b , c) , d) = ≡-× (≡-× (two a) (≡-× (two b) (two c))) (two d)

    period : {Y : Pointed₀} {n : ℕ} (β : S₊∙ 15 →∙ S₊∙ (suc n)) →
      Two (π'Gr 15 (S₊∙ (suc (suc n)))) → (v : π' (suc (suc n)) Y) →
      isInKer (P.With.At.by β Y) (pos 2 ℤ[ π'Gr (suc n) Y ]· v)
    period {Y} β two v = homPresℤ· (P.With.At.by β Y) v (pos 2)
      ∙ S.elim (λ z → S.isSetPathImplicit {x = pos 2 ℤ[ π'Gr 15 Y ]· fst (P.With.At.by β Y) z}
        {y = 1π' 16}) (λ f → sym (homPresℤ· (π'∘∙Hom 15 f) S.∣ suspMap 14 β ∣₂ (pos 2))
          ∙ cong (fst (π'∘∙Hom 15 f)) (two _) ∙ pres1 (snd (π'∘∙Hom 15 f))) v

open Values

module Test {C : Group₀} (f : GroupHom A C)
  (two : (x : fst A) → isInKer f (pos 2 ℤ[ A ]· x))
  (square : (v : S₊∙ 15 →∙ S₊∙ 6) → isInKer f (fst (P.With.At.by v (S₊∙ 4)) W.square))
  (eta : (v : π' 15 (S₊∙ 4)) → isInKer (suspMapπ'Hom {A = S₊∙ 4} 14) v → isInKer f (fst (P.With.At.by η₁₄ (S₊∙ 4)) v)) where
  private module C = GroupStr (snd C)

  module On (h : James) (p : Agreement h) where
    module V = EtaFourFibre.On h p
    open V using (module F; module G)
    include = G.A→B 15
    open FiveFibre.On h p using (j)
    module B = EtaAdjointBoundary.On {X = S₊∙ 9} h
    private
      K = π'Gr 15 F.fib
      module K = GroupStr (snd K)
      g = F.fib→A 6
      i = G.A→B 6
      d = B.δ 15
      Good : fst NineKernel.A₉ → Type₀
      Good x = T.∥ Σ[ a ∈ fst A ] isInKer f a × (fst include a ≡ fst d x) ∥₁

      abstract
        compare : (x : fst W.G) → fst W.E x ≡ fst X.up (fst g (fst i x))
        compare = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 6 u)
          ∙ cong (fst X.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

        onto : isSurjective (compGroupHom i g)
        onto y = T.map (λ { (v , q) → v , isoFunInjective (fst X.adj) _ _ (sym (compare v) ∙ q) })
          (W.suspension-onto (fst X.up y))

        primary : (v : π' 15 (S₊∙ 6)) → Good (fst up v)
        primary = S.elim (λ _ → isProp→isSet T.squash₁) λ v →
          let u = S.∣ idfun∙ (S₊∙ 9) ∣₂
              b = P.With.At.by v (S₊∙ 4)
              l = compGroupHom b f
          in T.rec T.squash₁ (λ { (a , z , r) → T.map
            (λ { (k , path) → fst b a ,
                (cong (fst l) (sym path) ∙ homPresℤ· l W.square k
                  ∙ cong (k ℤ[ C ]·_) (square v) ∙ rUnitℤ· C k) ,
                (P.With.commute v j a ∙ r ∙ sym (B.natural v u)
                  ∙ cong (fst d) (cong S.∣_∣₂ (∘∙-idˡ (suspMap 16 (suspMap 15 (suspMap 14 v)))))) })
            (W.kernel→multiple a (compare a ∙ cong (fst X.up) z ∙ pres1 (snd X.up))) })
            (Along.At.relative j 5 (Chart.period 1 _ (second-stem 0)) V.halves₆
              (P.With.At.by v F.fib) (period v binary) g onto
              (fst (B.δ 6) u) (B.zero 6 u))

        exceptional : Good (fst D.E₈ Charts.ση²)
        exceptional = subst Good (sym NineWhitehead.marked) (T.map build
          (Along.At.lift j 12 M.Five.source V.halves₁₃
            (P.With.At.by η₁₃ F.fib) (earlier η₁₃ (Chart.period 1 _ (first 11)))
            (fst (B.δ 13) S.∣ suspMap 14 L.σ₈ ∣₂)))
          where
          earlier : (v : S₊∙ 14 →∙ S₊∙ 13) → Two (π'Gr 14 (S₊∙ 14)) →
            (a : π' 14 F.fib) → isInKer (P.With.At.by v F.fib) (pos 2 ℤ[ π'Gr 13 F.fib ]· a)
          earlier v two a = homPresℤ· (P.With.At.by v F.fib) a (pos 2)
            ∙ S.elim (λ z → S.isSetPathImplicit {x = pos 2 ℤ[ π'Gr 14 F.fib ]· fst (P.With.At.by v F.fib) z}
              {y = 1π' 15}) (λ f → sym (homPresℤ· (π'∘∙Hom 14 f) S.∣ suspMap 13 v ∣₂ (pos 2))
              ∙ cong (fst (π'∘∙Hom 14 f)) (two _) ∙ pres1 (snd (π'∘∙Hom 14 f))) a

          build : (Σ[ a ∈ π' 14 (S₊∙ 4) ] fst (P.With.At.by η₁₃ F.fib) (fst (G.A→B 13) a)
            ≡ fst (P.With.At.by η₁₃ F.fib) (fst (B.δ 13) S.∣ suspMap 14 L.σ₈ ∣₂)) →
            Σ[ y ∈ fst A ] isInKer f y × (fst include y ≡ fst d (fst NineKernel.right CriticalSuspension.Lifts.ση))
          build (a , r) = fst (P.With.At.by η₁₄ (S₊∙ 4)) v , eta v killed ,
            (P.With.commute η₁₄ j v ∙ cong (fst (P.With.At.by η₁₄ F.fib)) pre
              ∙ sym (B.natural η₁₄ CriticalSuspension.Lifts.ση))
            where
            module U = Adj (S₊∙ 4) 14
            v : π' 15 (S₊∙ 4)
            v = fst (P.With.At.by η₁₃ (S₊∙ 4)) a
            pre : fst V.include v ≡ fst (B.δ 14) CriticalSuspension.Lifts.ση
            pre = P.With.commute η₁₃ j a ∙ r ∙ sym (B.natural η₁₃ S.∣ suspMap 14 L.σ₈ ∣₂)
            compare₁₄ : (x : π' 15 (S₊∙ 4)) → fst V.E x ≡ fst U.up (fst V.project (fst V.include x))
            compare₁₄ = S.elim (λ _ → S.isSetPathImplicit) λ u →
              cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 14 u)
              ∙ cong (fst U.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))
            killed : isInKer V.E v
            killed = compare₁₄ v ∙ cong (fst U.up) (cong (fst V.project) pre
              ∙ B.zero 14 CriticalSuspension.Lifts.ση) ∙ pres1 (snd U.up)

        sum : (x y : fst NineKernel.A₉) → Good x → Good y → Good (GroupStr._·_ (snd NineKernel.A₉) x y)
        sum x y = T.rec2 T.squash₁ (λ { (a , s , r) (b , t , u) →
          T.∣ a A.· b , (pres· (snd f) a b ∙ cong₂ C._·_ s t ∙ C.·IdR _) ,
            (pres· (snd include) a b ∙ cong₂ K._·_ r u ∙ sym (pres· (snd d) x y)) ∣₁ })

        both : (x : fst NineKernel.A₉) → Good x
        both x = T.rec T.squash₁ (λ c → subst Good (secEq (fst (Charts.at-nine c)) x)
          (all c (invEq (fst (Charts.at-nine c)) x))) M.exists
          where
          all : (c : M.Candidate) (z : fst Charts.V) → Good (fst (fst (Charts.at-nine c)) z)
          all c ((0 , _) , y) = subst Good (sym (Charts.from-six c y)) (primary (fst (fst (Six.at-six c)) y))
          all c ((1 , _) , y) = subst Good (sym (pres· (snd (Charts.at-nine c)) ((1 , tt) , GroupStr.1g (snd Six.P))
              ((0 , tt) , y)) ∙ cong (fst (fst (Charts.at-nine c)))
                (≡-× refl (GroupStr.·IdL (snd Six.P) y)))
            (sum _ _ (subst Good (sym (Charts.first c)) exceptional)
              (all0 c y))
            where
            all0 : (c : M.Candidate) (y : fst Six.P) → Good (fst (fst (Charts.at-nine c)) ((0 , tt) , y))
            all0 c y = subst Good (sym (Charts.from-six c y)) (primary (fst (fst (Six.at-six c)) y))
          all c ((2 , ()) , y)

        compare-large : (x : fst A) → fst E x ≡ fst R.up (fst (F.fib→A 15) (fst include x))
        compare-large = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 15 u)
          ∙ cong (fst R.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

        acyclic : Mod 2 G.fib 16
        acyclic Z two = fibre (fst j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 16
          (isEquiv→isEmbedding (Restr.restriction (fst h) refl (fst j) (λ _ → refl) Z 17
            (Through.embedding (fst h) Z (FiveColumns.On.eight h p Z two)
              (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)))) (pt F.fib)


    abstract
      divide : (x : fst A) → isInKer include x →
        T.∥ Σ[ y ∈ fst A ] isInKer include y × (pos 2 ℤ[ A ]· y ≡ x) ∥₁
      divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (u , w) → fst (G.fib→A 15) u , G.Im-fib→A⊂Ker-A→B 15 _ T.∣ u , refl ∣₁ ,
          sym (homPresℤ· (G.fib→A 15) u (pos 2)) ∙ cong (fst (G.fib→A 15)) w ∙ t })
          (Detection.For.halves G.fib (isConnectedSubtr 4 3 (FiveFibre.On.connected h p)) 13 acyclic v) })
          (G.Ker-A→B⊂Im-fib→A 15 x r)

      boundary : (x : fst A) → isInKer E x → isInIm d (fst include x)
      boundary x e = B.exact 15 (fst include x)
        (isoFunInjective (fst R.adj) _ _ (sym (compare-large x) ∙ e ∙ sym (pres1 (snd R.up))))

      null : (v : S₊∙ 15 →∙ S₊∙ 6) → isInKer (P.With.At.by v (S₊∙ 4)) W.square →
        isInKer d (fst up S.∣ v ∣₂)
      null v t =
        let u = S.∣ idfun∙ (S₊∙ 9) ∣₂
            b = P.With.At.by v (S₊∙ 4)
        in T.rec (K.is-set _ _) (λ { (a , z , r) → T.rec (K.is-set _ _)
          (λ { (k , path) → sym (P.With.commute v j a ∙ r ∙ sym (B.natural v u)
              ∙ cong (fst d) (cong S.∣_∣₂ (∘∙-idˡ (suspMap 16 (suspMap 15 (suspMap 14 v))))))
            ∙ cong (fst include) (cong (fst b) (sym path) ∙ homPresℤ· b W.square k
              ∙ cong (k ℤ[ A ]·_) t ∙ rUnitℤ· A k) ∙ pres1 (snd include) })
          (W.kernel→multiple a (compare a ∙ cong (fst X.up) z ∙ pres1 (snd X.up))) })
          (Along.At.relative j 5 (Chart.period 1 _ (second-stem 0)) V.halves₆
            (P.With.At.by v F.fib) (period v binary) g onto
            (fst (B.δ 6) u) (B.zero 6 u))

      forget : (x : fst A) → isInKer include x → isInKer f x
      forget x u = T.rec (C.is-set _ _) (λ { (y , _ , r) →
          cong (fst f) (sym r) ∙ two y }) (divide x u)

      kills : (x : fst A) → isInKer E x → isInKer f x
      kills x e = T.rec (C.is-set _ _) (λ { (z , r) → T.rec (C.is-set _ _) (λ { (y , s , q) →
        sym (C.·IdR _)
          ∙ sym (cong (fst f x C.·_) (presinv (snd f) y
              ∙ cong C.inv s ∙ GroupTheory.inv1g C))
          ∙ sym (pres· (snd f) x (A.inv y))
          ∙ forget _ (pres· (snd include) x (A.inv y)
              ∙ cong₂ K._·_ (sym r ∙ sym q) (presinv (snd include) y) ∙ K.·InvR _) })
        (both z) }) (boundary x e)
