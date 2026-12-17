{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryImage where

private
  module EtaExceptional where
    -- The exceptional boundary is the projection of a class with
    -- nonzero quaternionic top. Multiplication by 15 only intervenes
    -- before precomposition by η, after which all terms are binary.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.TorsionTransfer using (inverse)
    open import ThreeByThree using (send; Period)
    open import HopfLiftDesuspension using (suspend-composite-at)
    open import FiveFibre using (James; Agreement)
    open import QuaternionicImage using (G)
    open import MarkedSeventh using (seventh-stem-at-one)
    open import EtaKernelTests using (A; η₁₃)
    open import EtaEvenTest using (σ; right)
    import FiveFibre
    import StemSeven.EtaPre as P
    import EightDescent as L
    import EtaAdjointBoundary
    import EtaEvenTest
    import EtaEvenImage
    import EtaOddLift
    import EtaFourFibre
    import EtaTop
    open IsGroupHom

    module On (h : James) (p : Agreement h) where
      module V = EtaFourFibre.On h p
      module B = EtaAdjointBoundary.On {X = S₊∙ 9} h
      private
        module A₁ = EtaOddLift.On h p
        open FiveFibre.On h p using (j)
        ResultGroup = π'Gr 14 V.F.fib
        shift = P.With.At.by η₁₃ V.F.fib
        d = B.δ 14
        y = fst d (fst L.E₈ L.ση₈)
        Represents : fst G → Type₀
        Represents a = fst A₁.i a ≡ pos 15 ℤ[ A₁.K ]· fst A₁.d σ
        abstract
          nonzero : (a : fst G) → Represents a → ¬ isInKer EtaTop.top (fst right a)
          nonzero a t q = T.rec isProp⊥ (λ { (v , e , b , u , w) → D.impossible v e b u w })
            (EtaEvenImage.On.witness h p)
            where
            module D = EtaEvenTest.Detect (π'-comm 12 {A = V.F.fib}) A₁.i A₁.d A₁.kernel a t q

          twice : Period 2 ResultGroup y
          twice = send {n = 2} (compGroupHom L.E₈ d) L.ση₈ L.Product.twice

          transport-σ : fst shift (fst A₁.d σ) ≡ y
          transport-σ = cong (fst (compGroupHom A₁.d shift)) (seventh-stem-at-one 0)
              ∙ sym (B.natural η₁₃ S.∣ suspMap 14 L.σ₈ ∣₂)
              ∙ cong (fst d) (cong S.∣_∣₂ (sym (suspend-composite-at 14 15 L.σ₈ L.η₁₅)))

          identify : (a : fst G) → Represents a → fst V.include (fst right a) ≡ y
          identify a t = P.With.commute η₁₃ j a ∙ cong (fst shift) t
            ∙ homPresℤ· shift (fst A₁.d σ) (pos 15)
            ∙ cong (pos 15 ℤ[ ResultGroup ]·_) (transport-σ ∙ sym (GroupStr.·IdR (snd ResultGroup) y))
            ∙ snd (inverse 2 1 15 7 refl) ResultGroup y twice

      abstract
        exceptional : T.∥ Σ[ a ∈ fst A ] (¬ isInKer EtaTop.top a) ×
          (fst V.include a ≡ fst (B.δ 14) (fst L.E₈ L.ση₈)) ∥₁
        exceptional = T.map (λ { (a , t) → fst right a , nonzero a t , identify a t })
          A₁.lift₁₅

-- The two-primary kernel of E² from π₁₄(S³). Both the unboundedly
-- divisible comparison error and the exceptional James term disappear.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import HopfLiftDesuspension using (suspend-composite-at)
open import EtaTop using (B; top; E₃; post)
open import PrimaryProjection using (Source; term; lower; on-susp; section; square)
open import PrimaryBoundary using (A; E; Composite; module W)
open import UnstableClient using (quaternionic)
import FiveJames
import FiveFibre
import StemSeven.EtaPre as P
import PrimaryKernel
import SevenAlgebra
import ThirdExponent
open IsGroupHom

V = π'Gr 13 (S₊∙ 6)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 13
E² = compGroupHom E₃ E
whitehead = compGroupHom E₆ (π'∘∙Hom 14 W.w)
primary = compGroupHom whitehead lower

private
  module A = GroupStr (snd A)
  module M = GroupStr (snd Source)
  scale = Torsion.scale Source (π'-comm 12 {A = S₊∙ 3}) 2

abstract
  binary : (v : fst V) → Period 2 Source (fst primary v)
  binary v = send {n = 2} (compGroupHom (π'∘∙Hom 14 W.w) lower) _ (SevenAlgebra.source (fst E₆ v))

  lifts : (v : fst V) → fst E₃ (fst primary v) ≡ fst whitehead v
  lifts = S.elim (λ _ → S.isSetPathImplicit) λ u →
    let x = term u
        i = fst (quaternionic 13)
    in sym (cong (A._· fst E₃ (fst lower x)) (pres1 (snd post)) ∙ A.·IdL _)
      ∙ cong (A._· fst E₃ (fst lower x)) (cong (fst post) (sym (square u)))
      ∙ secEq i x

  killed : (v : fst V) → isInKer E² (fst primary v)
  killed = S.elim (λ _ → S.isSetPathImplicit) λ u →
    cong (fst E) (lifts S.∣ u ∣₂)
      ∙ cong S.∣_∣₂ (suspend-composite-at 6 14 W.w (suspMap 13 u))
      ∙ cong (fst (P.With.At.by (suspMap 13 u) (S₊∙ 5))) W.square-suspends-to-zero
      ∙ pres1 (snd (P.With.At.by (suspMap 13 u) (S₊∙ 5)))

  image : (x : fst Source) → Period 2 Source x → isInKer E² x → isInIm primary x
  image x two p = T.rec T.squash₁ (λ { (h , r) → On.result h r }) FiveJames.extension
    where
    module On (h : FiveFibre.James) (r : FiveFibre.Agreement h) where
      module K = PrimaryKernel.On h r

      vanish : (a : fst A) → Composite a → fst K.V.include a ≡ fst K.V.include (fst E₃ x) → fst lower a ≡ x
      vanish a (v , k , t) q =
        let u = fst lower a
            b = x M.· M.inv u
            e = cong (fst lower) (sym t) ∙ homPresℤ· lower (term v) k
            small : Period 2 Source u
            small = cong (fst scale) e ∙ homPresℤ· scale (fst primary S.∣ v ∣₂) k
              ∙ cong (k ℤ[ Source ]·_) (binary S.∣ v ∣₂) ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· Source k
            zero : Period 2 Source b
            zero = pres· (snd scale) x (M.inv u) ∙ cong₂ M._·_ two (presinv (snd scale) u
              ∙ cong M.inv small ∙ GroupTheory.inv1g Source) ∙ M.·IdR _
        in GroupTheory.·CancelR Source (M.inv u) (M.·InvR u ∙ sym
          (T.rec (M.is-set _ _) (λ { (w , eq) → sym eq ∙ ThirdExponent.eight 4 w
            (multiply Source w 2 8 ∙ cong (fst scale) eq ∙ zero) }) (K.residual x a q 3)))

      result : isInIm primary x
      result = T.map (λ { (a , (v , k , t) , q) → k ℤ[ V ]· S.∣ v ∣₂ ,
        homPresℤ· primary S.∣ v ∣₂ k ∙ sym (homPresℤ· lower (term v) k)
          ∙ cong (fst lower) t ∙ vanish a (v , k , t) q })
        (K.primary (EtaExceptional.On.exceptional h r) x p)

  exact : (x : fst Source) → Period 2 Source x → isInKer E² x ≡ isInIm primary x
  exact x p = hPropExt (S.squash₂ _ _) T.squash₁ (image x p)
    (T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst E²) (sym t) ∙ killed v }))
