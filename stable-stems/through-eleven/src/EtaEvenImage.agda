{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaEvenImage where

private
  module EtaEvenSquare where
    -- Use the relation 2 E q = E² ν′ directly. Its image under right
    -- composition by E σ″ has top coordinate 4σ′ with no sign convention.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (retEq)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms using (isInKer; IsGroupHom; GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.FourthStem using (q)
    open import HopfLiftDesuspension using (suspend-composite-at)
    open import HopfKernel.Brunerie using (module Quaternionic)
    open import UnstableClient using (thirteen-six; thirteen-six-suspension)
    open import QuaternionicImage using (B; G; E₃; twice)
    import OddFourthReduction
    open OddFourthReduction.Coordinates using (top; module C; module A; e; module U; tail; module Y)
    import StemSeven.EtaPre as P
    import StemSeven.JamesSuspension as J
    import StemSeven.JamesDescent as Jd
    open IsGroupHom

    module W = Quaternionic
    Z = S₊∙ 13 →∙ S₊∙ 6
    R = π'Gr 12 (S₊∙ 6)
    module Six = Chart 59 R thirteen-six

    module Subtract {A B C : Group₀} (f : GroupHom A B) (g : GroupHom A C) where
      private
        module AA = GroupStr (snd A)
        module BB = GroupStr (snd B)
        module CC = GroupStr (snd C)
      abstract
        build : (x y : fst A) (z : fst C) → fst f y ≡ pos 2 ℤ[ B ]· fst f x →
          fst g x ≡ pos 2 ℤ[ C ]· z → isInKer g y →
          Σ[ w ∈ fst A ] isInKer f w × (fst g w ≡ pos 4 ℤ[ C ]· z)
        build x y z u high low = let a = pos 2 ℤ[ A ]· x in (a AA.· AA.inv y) ,
          (pres· (snd f) a (AA.inv y) ∙ cong₂ BB._·_ (homPresℤ· f x (pos 2) ∙ sym u)
            (presinv (snd f) y) ∙ BB.·InvR _) ,
          (pres· (snd g) a (AA.inv y) ∙ cong₂ CC._·_ (homPresℤ· g x (pos 2)
            ∙ cong (pos 2 ℤ[ C ]·_) high ∙ sym (multiply C z 2 2))
            (presinv (snd g) y ∙ cong CC.inv low ∙ GroupTheory.inv1g C)
            ∙ CC.·IdR _)

    private
      module M = GroupStr (snd W.G)
      module N = GroupStr (snd W.GΣ)
      module D = GroupStr (snd G)
      Q = S.∣ q ∣₂
      E = suspMapπ'Hom {A = S₊∙ 6} 12
      fallback : (v : fst R) → T.∥ Σ[ β ∈ Z ] S.∣ β ∣₂ ≡ v ∥₁
      fallback = S.elim (λ _ → isProp→isSet T.squash₁) λ f → T.∣ f , refl ∣₁

      abstract
        first : (b : fst B) → fst top (fst A.post b) ≡ b
        first b = cong (fst top) (sym (A.formula b Y.1g
            ∙ cong (D._·_ (fst A.post b)) (pres1 (snd E₃)) ∙ D.·IdR _))
            ∙ cong fst (retEq e (b , Y.1g))

      module At (β : Z) (p : fst E S.∣ β ∣₂ ≡ pos 2 ℤ[ B ]· C.generator) where
        r = compGroupHom (P.With.At.by β (S₊∙ 4)) top

        abstract
          high : fst r Q ≡ pos 2 ℤ[ B ]· C.generator
          high = first (fst E S.∣ β ∣₂) ∙ p
          low : (v : π' 6 (S₊∙ 3)) → isInKer r (fst J.first v)
          low = S.elim (λ _ → S.isSetPathImplicit) λ u →
            cong (fst top) (sym (cong S.∣_∣₂ (suspend-composite-at 5 12 u β)))
              ∙ cong fst (tail S.∣ u ∘∙ β ∣₂)

          build : (v : π' 6 (S₊∙ 3)) → fst W.E (fst J.first v) ≡ pos 2 ℤ[ W.GΣ ]· fst W.E Q →
            Σ[ x ∈ fst W.G ] isInKer W.E x × (fst r x ≡ pos 4 ℤ[ B ]· C.generator)
          build v u = Subtract.build W.E r Q (fst J.first v) C.generator u high (low v)

    Result : Type₀
    Result = Σ[ β ∈ Z ] Σ[ x ∈ fst W.G ] isInKer W.E x ×
        (fst top (fst (P.With.At.by β (S₊∙ 4)) x) ≡ pos 4 ℤ[ B ]· C.generator)

    abstract
      marked : (β : Z) → fst E S.∣ β ∣₂ ≡ pos 2 ℤ[ B ]· C.generator → T.∥ Result ∥₁
      marked β p = T.map (λ { (v , t) → β , At.build β p v t }) twice

      produce : (x : fst R) → fst E x ≡ pos 2 ℤ[ B ]· C.generator → T.∥ Result ∥₁
      produce x p = T.rec T.squash₁ (λ { (β , q) → marked β (cong (fst E) q ∙ p) }) (fallback x)

      exists : T.∥ Result ∥₁
      exists = T.rec T.squash₁ (λ { (u , k) → produce u k }) (Jd.ToSeven.twice C.generator)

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
open EtaEvenSquare using (module W; Z; R; module Six; Result; exists)
open import QuaternionicImage using (B; G)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (send; Period)
import EtaAdjointBoundary
import EtaOddLift
import FiveFibre
import StemSeven.EtaPre as P
import OddFourthReduction
open OddFourthReduction.Coordinates using (top; module C)
open IsGroupHom

Y = π'Gr 15 (S₊∙ 9)
L = π'Gr 8 (S₊∙ 9)
module X = Adj (S₊∙ 4) 6

module On (h : James) (p : Agreement h) where
  module A = EtaOddLift.On h p
  module F = A.J.F
  module D = EtaAdjointBoundary.On {X = S₊∙ 9} h
  open FiveFibre.On h p using (j)

  Witness : Type₀
  Witness = Σ[ v ∈ fst G ] (fst top v ≡ pos 4 ℤ[ B ]· C.generator) ×
    (Σ[ b ∈ fst Y ] (Period 60 Y b) × (fst A.i v ≡ fst A.d b))
  private
    g = F.fib→A 6
    i = A.J.G.A→B 6
    d = D.δ 6
    abstract
      compare : (x : fst W.G) → fst W.E x ≡ fst X.up (fst g (fst i x))
      compare = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 6 u)
        ∙ cong (fst X.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      incoming : (x : fst W.G) → isInKer W.E x → isInIm d (fst i x)
      incoming x k = D.exact 6 (fst i x)
        (isoFunInjective (fst X.adj) _ _ (sym (compare x) ∙ k ∙ sym (pres1 (snd X.up))))

      period : (β : Z) (r : fst L) →
        Period 60 Y (S.map (_∘∙ suspMap 14 (suspMap 13 (suspMap 12 β))) r)
      period β = S.elim (λ _ → S.isSetPathImplicit) λ f →
        send {n = 60} (compGroupHom (iterate 12 5 3) (π'∘∙Hom 15 f)) S.∣ β ∣₂ (Six.period S.∣ β ∣₂)

      build : (β : Z) (x : fst W.G) →
        fst top (fst (P.With.At.by β (S₊∙ 4)) x) ≡ pos 4 ℤ[ B ]· C.generator →
        (r : fst L) → fst d r ≡ fst i x → Witness
      build β x q r t = fst (P.With.At.by β (S₊∙ 4)) x , q ,
        S.map (_∘∙ suspMap 14 (suspMap 13 (suspMap 12 β))) r , period β r ,
        P.With.commute β j x ∙ cong (fst (P.With.At.by β F.fib)) (sym t) ∙ sym (D.natural β r)

  abstract
    witness : T.∥ Witness ∥₁
    witness = T.rec T.squash₁ (λ { (β , x , k , q) → T.map
      (λ { (r , t) → build β x q r t }) (incoming x k) }) exists
