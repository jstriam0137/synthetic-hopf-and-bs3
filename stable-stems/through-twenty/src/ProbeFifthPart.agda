{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeFifthPart where

-- Choose the same integral correction for fifth observations differing
-- by a first square. The residual first square can then be cancelled
-- by changing the fifth nullhomotopy alone.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as T

private module ProbeClosed where
  -- H^63(U;F₂) closed for the first Bockstein, modulo first Bocksteins,
  -- has canonical coordinates on the suspended pair of projective spaces.

  private module ProbeBocksteinSection where
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Data.Sigma using (Σ≡Prop; Σ-syntax)
    open IsGroupHom

    module On (X P D₀ : AbGroup ℓ-zero) (i : AbGroupHom P X) (d : AbGroupHom D₀ X)
        (two : (x : fst X) → AbGroupStr._+_ (snd X) x x ≡ AbGroupStr.0g (snd X))
        (even : (x : fst P) → AbGroupStr._+_ (snd P) x x ≡ AbGroupStr.0g (snd P))
        (kernel : (b : fst P) (z : fst D₀) → fst i b ≡ fst d z → b ≡ AbGroupStr.0g (snd P)) where
      private
        module F = AbGroupStr (snd X)
        module D = AbGroupStr (snd P)
        module Z = AbGroupStr (snd D₀)
      Part : (x : fst X) → fst P → Type
      Part x b = T.∥ Σ[ z ∈ fst D₀ ] (x F.+ fst i b) ≡ fst d z ∥₁

      abstract
        unique : (x y : fst X) (a b : fst P) → Part x a → Part y b →
          (u : fst D₀) → (x F.+ y) ≡ fst d u → a ≡ b
        unique x y a b r s u t = T.rec (D.is-set _ _) (λ { (z , p) → T.rec (D.is-set _ _)
          (λ { (w , q) → sym (D.+IdR a)
            ∙ cong (a D.+_) (sym (even b)) ∙ D.+Assoc a b b
            ∙ cong (D._+ b) (kernel (a D.+ b) ((z Z.+ u) Z.+ w)
              (pres· (snd i) a b ∙ expand
                ∙ cong₂ F._+_ (cong₂ F._+_ p t) q
                ∙ cong (F._+ fst d w) (sym (pres· (snd d) z u))
                ∙ sym (pres· (snd d) (z Z.+ u) w)))
            ∙ D.+IdL b }) s }) r
          where
          h k : fst X
          h = fst i a
          k = fst i b
          expand : (h F.+ k) ≡ ((x F.+ h) F.+ (x F.+ y)) F.+ (y F.+ k)
          expand = sym (cong₂ F._+_
              (F.+Assoc (x F.+ h) x y ∙ cong (F._+ y)
                (cong (F._+ x) (F.+Comm x h) ∙ sym (F.+Assoc h x x)
                  ∙ cong (h F.+_) (two x) ∙ F.+IdR h)) refl
            ∙ F.+Assoc (h F.+ y) y k ∙ cong (F._+ k)
              (sym (F.+Assoc h y y) ∙ cong (h F.+_) (two y) ∙ F.+IdR h))

        decompose : (x : fst X) → T.∥ Σ[ b ∈ fst P ] Part x b ∥₁ →
          Σ[ b ∈ fst P ] Part x b
        decompose x = T.rec one (λ z → z)
          where
          one : isProp (Σ[ b ∈ fst P ] Part x b)
          one (a , r) (b , s) = Σ≡Prop (λ _ → T.squash₁)
            (unique x x a b r s (Z.0g) (two x ∙ sym (pres1 (snd d))))

  private module ProbeClosedSplit where
    -- Only the projective factor contributes to Bockstein homology in
    -- degree 63 on the product. The other summands have explicit primitives.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
    open import AdamsTerms using (H; module At)
    open import SuspendedProjectiveClass using (K)
    open IsGroupHom

    open import Cubical.Data.Sigma using (Σ-syntax)
    open import TowerProbeEquations using (module I; module C; module From)
    open import TowerProbe using (P)
    open import TowerProbeFibres using (V′; U₀; j)
    open import TowerProbeFibreReadings using (injective64)
    open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
    import ProbeFibreBockstein
    import SingleEMBasis

    open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedZero; isConnectedSusp)
    open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
    open import TowerProbe using (module L)
    import ProbeFirstContraction as Primitive
    import StablePrimitiveClass
    import TowerProbeRange

    R = Product∙ V′ (K 48)
    left : U₀ →∙ P
    left = fst , refl
    l : P →∙ U₀
    l = (λ y → y , pt R) , refl
    private
      module A = Primitive.On48 (SingleEMBasis.Window.generate 47 15 (32 , refl))
        (SingleEMBasis.Window.extend 47 15 (32 , refl))
        (SingleEMBasis.Window.extend 47 16 (31 , refl)) using (module F; fill)
      module B = Primitive.On51 (SingleEMBasis.Window.generate 50 12 (38 , refl))
        (SingleEMBasis.Window.extend 50 12 (38 , refl))
        (SingleEMBasis.Window.extend 50 13 (37 , refl)) using (module F; fill)
      module N (d : ℕ) = AbGroupStr (snd (H R d))
      module M = AbGroupStr (snd (H U₀ 63))
      module F = StablePrimitiveClass.Split ℤ/2 63 50 47 {A = V′} {B = K 48}
        TowerProbeRange.S.connected (isConnectedEM 48) (34 , refl)
      abstract
        rising : (n : ℕ) → isConnected n (typ (L.U n))
        rising zero = isConnectedZero _
        rising (suc n) = isConnectedSusp n (rising n)

        connected : isConnected 42 (typ R)
        connected = connected-sigma {A = typ V′} {B = λ _ → typ (K 48)} 42
          (isConnectedSubtr 42 10 TowerProbeRange.S.connected)
          (λ _ → isConnectedSubtr 42 7 (isConnectedEM 48))

      module Z = StablePrimitiveClass.Split ℤ/2 63 41 40 {A = P} {B = R}
        (rising 43) connected (18 , refl) using (combine; q; r)

      bound : {X Y : Pointed₀} (f : X →∙ Y) (z : fst (H Y 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
        SqRed⁺ 63 1 (coHomFun∙ 63 f z) ≡ 0ₕ∙ 64
      bound f z q = sym (SqRed⁺-natural 63 1 f z) ∙ cong (coHomFun∙ 64 f) q ∙ pres1 (snd (coHomHom∙ 64 f))

      abstract
        at-v : (z : fst (H V′ 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
          T.∥ Σ[ b ∈ fst (H V′ 62) ] SqRed⁺ 62 1 b ≡ z ∥₁
        at-v z q = T.map (λ { (a , t) → coHomFun∙ 62 j (fst B.F.m a) ,
            sym (SqRed⁺-natural 62 1 j (fst B.F.m a)) ∙ cong (coHomFun∙ 63 j)
              (B.fill a (injective64 (SqRed⁺ 63 1 a) (SqRed⁺-natural 63 1 j a ∙ cong (SqRed⁺ 63 1) t ∙ q))) ∙ t })
          (ProbeFibreBockstein.antecedent (SingleEMBasis.Window.generate 61 2 (59 , refl))
            (SingleEMBasis.Window.extend 61 3 (58 , refl)) z (0ₕ∙ 64)
            (q ∙ sym (pres1 (snd (coHomHom∙ 64 j)))))

        at-r : (z : fst (H R 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
          T.∥ Σ[ b ∈ fst (H R 62) ] SqRed⁺ 62 1 b ≡ z ∥₁
        at-r z q = T.map (λ { (a , t) →
          N._+_ 62 (coHomFun∙ 62 F.p a) (coHomFun∙ 62 F.q b) ,
          pres· (snd (SqRed⁺Hom {A = R} 62 1)) (coHomFun∙ 62 F.p a) (coHomFun∙ 62 F.q b)
          ∙ cong₂ (N._+_ 63)
            (sym (SqRed⁺-natural 62 1 F.p a) ∙ cong (coHomFun∙ 63 F.p) t)
            (sym (SqRed⁺-natural 62 1 F.q b) ∙ cong (coHomFun∙ 63 F.q)
              (A.fill (coHomFun∙ 63 F.r z) (bound F.r z q)))
          ∙ sym (F.combine z (coHomFun∙ 63 F.l z) (coHomFun∙ 63 F.r z) refl refl) })
          (at-v (coHomFun∙ 63 F.l z) (bound F.l z q))
          where
          b : fst (H (K 48) 62)
          b = fst A.F.m (coHomFun∙ 63 F.r z)

    abstract
      split : (z : fst (H U₀ 63)) → SqRed⁺ 63 1 z ≡ 0ₕ∙ 64 →
        T.∥ Σ[ b ∈ fst (H U₀ 62) ]
          z ≡ AbGroupStr._+_ (snd (H U₀ 63)) (coHomFun∙ 63 left (coHomFun∙ 63 l z)) (SqRed⁺ 62 1 b) ∥₁
      split z q = T.map (λ { (b , t) → coHomFun∙ 62 Z.q b ,
        Z.combine z (coHomFun∙ 63 l z) (coHomFun∙ 63 Z.r z) refl refl
          ∙ cong (coHomFun∙ 63 left (coHomFun∙ 63 l z) M.+_)
            (cong (coHomFun∙ 63 Z.q) (sym t) ∙ SqRed⁺-natural 62 1 Z.q b) })
        (at-r (coHomFun∙ 63 Z.r z) (bound Z.r z q))

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
  open import AdamsTerms using (H; module At)
  open import SuspendedProjectiveClass using (K)
  open IsGroupHom

  open import Cubical.Data.Sigma using (Σ-syntax)
  open import TowerProbeEquations using (module I; module C; module From)
  open import TowerProbe using (G; P)
  open import TowerProbeFibres using (U₀)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  import ProbeHighRestriction
  import ProbeHighRestriction

  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  import ProjectiveOverlap
  module S = ProbeClosedSplit
  import ProbeClosedLift

  import TowerProbeLines
  import RelativeFifthSquares

  abstract
    gap64 : (x : fst (H P 64)) → x ≡ 0ₕ∙ 64
    gap64 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (ProjectiveOverlap.clear 43 10 (K 64) (isConnectedEM 64) (hLevelEM ℤ/2 64) f)

  module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open From c
    proj : U →∙ P
    proj = S.left ∘∙ p₀
    private
      module A = ProbeHighRestriction.Over c e using (pull62)
      module L = ProbeClosedLift.Over c e using (kernel; closed)
      module N = Functor ℤ/2 63 using (compose; homotopy; identity)
      module B = AbGroupStr (snd (H U₀ 63))
      module E = AbGroupStr (snd (H U₀ 64))
      module F = AbGroupStr (snd (H U 63))
      module D = AbGroupStr (snd (H P 63))
      module Z = AbGroupStr (snd (H U 62))

      abstract
        vanishing : (b : fst (H P 63)) (w : fst (H U₀ 62)) →
          coHomFun∙ 63 proj b ≡ SqRed⁺ 62 1 (coHomFun∙ 62 p₀ w) → b ≡ 0ₕ∙ 63
        vanishing b w t = sym read ∙ cong (coHomFun∙ 63 S.l) (L.kernel x r q)
          ∙ pres1 (snd (coHomHom∙ 63 S.l))
          where
          u v x : fst (H U₀ 63)
          u = coHomFun∙ 63 S.left b
          v = SqRed⁺ 62 1 w
          x = u B.+ v
          r : coHomFun∙ 63 p₀ x ≡ 0ₕ∙ 63
          r = pres· (snd (coHomHom∙ 63 p₀)) u v
            ∙ cong₂ F._+_ (N.compose p₀ S.left b ∙ t) (SqRed⁺-natural 62 1 p₀ w)
            ∙ At.red-two U 63 _
          q : SqRed⁺ 63 1 x ≡ 0ₕ∙ 64
          q = pres· (snd (SqRed⁺Hom {A = U₀} 63 1)) u v
            ∙ cong₂ E._+_ (sym (SqRed⁺-natural 63 1 S.left b)
              ∙ cong (coHomFun∙ 64 S.left) (gap64 (SqRed⁺ 63 1 b))
              ∙ pres1 (snd (coHomHom∙ 64 S.left))) (RelativeFifthSquares.On.twice U₀ w)
            ∙ E.+IdL _
          read : coHomFun∙ 63 S.l x ≡ b
          read = pres· (snd (coHomHom∙ 63 S.l)) u v
            ∙ cong₂ D._+_ (N.compose S.l S.left b ∙ N.homotopy (S.left ∘∙ S.l) (idfun∙ P) (λ _ → refl) b
              ∙ N.identity P b) (SqRed⁺-natural 62 1 S.l w
              ∙ cong (SqRed⁺ 62 1) (TowerProbeLines.gap62 (coHomFun∙ 62 S.l w))
              ∙ pres1 (snd (SqRed⁺Hom {A = P} 62 1))) ∙ D.+IdR _

    abstract
      kernel : (b : fst (H P 63)) (z : fst (H U 62)) →
        coHomFun∙ 63 proj b ≡ SqRed⁺ 62 1 z → b ≡ 0ₕ∙ 63
      kernel b z t = T.rec (D.is-set _ _) (λ { (v , q) →
          vanishing b v (t ∙ cong (SqRed⁺ 62 1) (sym q)) }) (A.pull62 z)

    module Bockstein = ProbeBocksteinSection.On (H U 63) (H P 63) (H U 62)
      (coHomHom∙ 63 proj) (SqRed⁺Hom 62 1) (At.red-two U 63) (At.red-two P 63) kernel
      using (Part; decompose; unique)
    open Bockstein public using (Part; unique)
    abstract
      decompose : (x : fst (H U 63)) → SqRed⁺ 63 1 x ≡ 0ₕ∙ 64 →
        Σ[ b ∈ fst (H P 63) ] Part x b
      decompose x q = Bockstein.decompose x (T.map build (L.closed x q))
        where
        proof : (v : fst (H U₀ 63)) → coHomFun∙ 63 p₀ v ≡ x →
          (w : fst (H U₀ 62)) → v ≡ (coHomFun∙ 63 S.left (coHomFun∙ 63 S.l v) B.+ SqRed⁺ 62 1 w) →
          (x F.+ coHomFun∙ 63 proj (coHomFun∙ 63 S.l v)) ≡ SqRed⁺ 62 1 (coHomFun∙ 62 p₀ w)
        proof v r w t = F.+Comm x a
          ∙ cong (a F.+_) (sym r ∙ cong (coHomFun∙ 63 p₀) t
            ∙ pres· (snd (coHomHom∙ 63 p₀)) (coHomFun∙ 63 S.left b) (SqRed⁺ 62 1 w)
            ∙ cong₂ F._+_ (N.compose p₀ S.left b) (SqRed⁺-natural 62 1 p₀ w))
          ∙ F.+Assoc a a y ∙ cong (F._+ y) (At.red-two U 63 a) ∙ F.+IdL y
          where
          y : fst (H U 63)
          y = SqRed⁺ 62 1 (coHomFun∙ 62 p₀ w)
          b : fst (H P 63)
          b = coHomFun∙ 63 S.l v
          a : fst (H U 63)
          a = coHomFun∙ 63 proj b

        build : (Σ[ v ∈ fst (H U₀ 63) ] (coHomFun∙ 63 p₀ v ≡ x) × (SqRed⁺ 63 1 v ≡ 0ₕ∙ 64)) →
          Σ[ b ∈ fst (H P 63) ] Part x b
        build (v , r , s) = coHomFun∙ 63 S.l v ,
          T.map (λ { (w , t) → coHomFun∙ 62 p₀ w , proof v r w t }) (S.split v s)

open import Cubical.Foundations.Pointed
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import Cubical.Data.Sum using (isProp⊎)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I)
open import ProbePlus using (module Top; module Out)
import ProbePlusCohomology

import ProbeProjectiveSection as L
import RelativeFifthSquares
open import TowerProbe using (P)
import IntegralModTwoSum
import Cubical.Data.Empty as Empty

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbePlusCohomology.On c e using (U; U⁺; d; βQ; Q; Q⁺lift; Q⁺reads; readsβ;
    onto; injective; kernel; live; low)
  module Old = ProbeClosed.Over c e using (proj; unique; decompose; Part)
  module Sum = IntegralModTwoSum.At 62
  private
    module A = AbGroupStr (snd (H U 63))
    module B = AbGroupStr (snd (H U⁺ 63))
    module V = AbGroupStr (snd (H U 64))

    Parent : fst (H U⁺ 63) → Type
    Parent x = Σ[ y ∈ fst (H U 63) ] coHomFun∙ 63 d y ≡ x
    Branch : fst (H U 63) → Type
    Branch y = (SqRed⁺ 63 1 y ≡ V.0g) ⊎ (SqRed⁺ 63 1 y ≡ ∣ Out.s ∘∙ βQ ∣₂)

    abstract
      unique : (x : fst (H U⁺ 63)) → isProp (Parent x)
      unique x (y , p) (z , q) = Σ≡Prop (λ _ → B.is-set _ _)
        (isInjective→isMono (coHomHom∙ 63 d) injective {x = y} {y = z} (p ∙ sym q))

      bit : (y : fst (H U 63)) → isProp (Branch y)
      bit y = isProp⊎ (V.is-set _ _) (V.is-set _ _) (λ p q → live (sym q ∙ p))

      corrected : (y : fst (H U 63)) → SqRed⁺ 63 1 y ≡ ∣ Out.s ∘∙ βQ ∣₂ →
        SqRed⁺ 63 1 (y A.+ ∣ Q ∣₂) ≡ V.0g
      corrected y p = pres· (snd (SqRed⁺Hom {A = U} 63 1)) y ∣ Q ∣₂
        ∙ cong₂ V._+_ (p ∙ readsβ) refl ∙ At.red-two U 64 _

    integral : fst (H P 63) → U⁺ →∙ Top.Z
    integral a = fst (L.section a) ∘∙ (Old.proj ∘∙ d)

    value : (y : fst (H U 63)) → Branch y → U⁺ →∙ Top.Z
    value y (inl p) = integral (fst (Old.decompose y p))
    value y (inr p) = Sum.sum (integral (fst (Old.decompose (y A.+ ∣ Q ∣₂) (corrected y p)))) Q⁺lift

    abstract
      same : (y z : fst (H U 63)) (a : Branch y) (b : Branch z) (u : fst (H U 62)) →
        (y A.+ z) ≡ SqRed⁺ 62 1 u → value y a ≡ value z b
      same y z (inl p) (inl q) u r = cong integral (Old.unique y z _ _
        (snd (Old.decompose y p)) (snd (Old.decompose z q)) u r)
      same y z (inr p) (inr q) u r = cong (λ j → Sum.sum (integral j) Q⁺lift)
        (Old.unique (y A.+ t) (z A.+ t) _ _ (snd (Old.decompose (y A.+ t) (corrected y p)))
          (snd (Old.decompose (z A.+ t) (corrected z q))) u
          (cong ((y A.+ t) A.+_) (A.+Comm z t) ∙ sym (A.+Assoc y t (t A.+ z))
           ∙ cong (y A.+_) (A.+Assoc t t z ∙ cong (A._+ z) (At.red-two U 63 t) ∙ A.+IdL z) ∙ r))
        where
        t : fst (H U 63)
        t = ∣ Q ∣₂
      same y z (inl p) (inr q) u r = Empty.rec (live
        (sym (V.+IdL _) ∙ cong₂ V._+_ (sym p) (sym q)
         ∙ sym (pres· (snd (SqRed⁺Hom 63 1)) y z) ∙ cong (SqRed⁺ 63 1) r ∙ RelativeFifthSquares.On.twice U u))
      same y z (inr p) (inl q) u r = Empty.rec (live
        (sym (V.+IdR _) ∙ cong₂ V._+_ (sym p) (sym q)
         ∙ sym (pres· (snd (SqRed⁺Hom 63 1)) y z) ∙ cong (SqRed⁺ 63 1) r ∙ RelativeFifthSquares.On.twice U u))

      pull : (a : fst (H P 63)) →
        ∣ Top.s ∘∙ integral a ∣₂ ≡ coHomFun∙ 63 d (coHomFun∙ 63 Old.proj a)
      pull a = cong ∣_∣₂ (sym (∘∙-assoc Top.s (fst (L.section a)) (Old.proj ∘∙ d))
        ∙ sym (∘∙-assoc (Top.s ∘∙ fst (L.section a)) Old.proj d))
        ∙ cong (λ t → coHomFun∙ 63 d (coHomFun∙ 63 Old.proj t)) (snd (L.section a))

      rem : (y : fst (H U 63)) (b : Branch y) →
        T.∥ Σ[ u ∈ fst (H U 62) ] (coHomFun∙ 63 d y B.+ ∣ Top.s ∘∙ value y b ∣₂)
          ≡ SqRed⁺ 62 1 (coHomFun∙ 62 d u) ∥₁
      rem y (inl p) = T.map (λ { (u , r) → u , (cong (coHomFun∙ 63 d y B.+_) (pull a)
          ∙ sym (pres· (snd (coHomHom∙ 63 d)) y (coHomFun∙ 63 Old.proj a))
          ∙ cong (coHomFun∙ 63 d) r ∙ SqRed⁺-natural 62 1 d u) }) (snd (Old.decompose y p))
        where
        a : fst (H P 63)
        a = fst (Old.decompose y p)
      rem y (inr p) = T.map (λ { (u , r) → u , (cong (coHomFun∙ 63 d y B.+_)
          (Sum.reads (integral a) Q⁺lift ∙ cong₂ B._+_ (pull a) Q⁺reads ∙ B.+Comm _ _)
          ∙ B.+Assoc _ _ _ ∙ cong (B._+ coHomFun∙ 63 d (coHomFun∙ 63 Old.proj a))
            (sym (pres· (snd (coHomHom∙ 63 d)) y ∣ Q ∣₂))
          ∙ sym (pres· (snd (coHomHom∙ 63 d)) (y A.+ ∣ Q ∣₂) (coHomFun∙ 63 Old.proj a))
          ∙ cong (coHomFun∙ 63 d) r ∙ SqRed⁺-natural 62 1 d u) }) (snd t)
        where
        t : Σ[ b ∈ fst (H P 63) ] Old.Part (y A.+ ∣ Q ∣₂) b
        t = Old.decompose (y A.+ ∣ Q ∣₂) (corrected y p)
        a : fst (H P 63)
        a = fst t

  module At-map (x : fst (H U⁺ 63)) (p : SqRed⁺ 63 1 x ≡ 0ₕ∙ 64) where
    private
      a = T.rec (unique x) (λ z → z) (onto x)
    y = fst a
    branch = T.rec (bit y) (λ z → z) (kernel (SqRed⁺ 63 1 y)
      (SqRed⁺-natural 63 1 d y ∙ cong (SqRed⁺ 63 1) (snd a) ∙ p))
    change = value y branch
    abstract
      reads : coHomFun∙ 63 d y ≡ x
      reads = snd a
      residual : T.∥ Σ[ u ∈ fst (H U⁺ 62) ] (x B.+ ∣ Top.s ∘∙ change ∣₂) ≡ SqRed⁺ 62 1 u ∥₁
      residual = T.map (λ { (u , r) → coHomFun∙ 62 d u ,
        (cong (B._+ ∣ Top.s ∘∙ change ∣₂) (sym reads) ∙ r) }) (rem y branch)

  module Pair (x z : fst (H U⁺ 63)) (p : SqRed⁺ 63 1 x ≡ 0ₕ∙ 64)
      (q : SqRed⁺ 63 1 z ≡ 0ₕ∙ 64) where
    private
      module J = At-map x p using (branch; change; reads; y)
      module K′ = At-map z q using (branch; change; reads; y)
    abstract
      coherent : (w : fst (H U⁺ 62)) → (x B.+ z) ≡ SqRed⁺ 62 1 w → ∣ J.change ∣₂ ≡ ∣ K′.change ∣₂
      coherent w t = T.rec (ST.squash₂ _ _) (λ { (u , r) →
        cong ∣_∣₂ (same J.y K′.y J.branch K′.branch u
        (isInjective→isMono (coHomHom∙ 63 d) injective {x = J.y A.+ K′.y} {y = SqRed⁺ 62 1 u}
          (pres· (snd (coHomHom∙ 63 d)) J.y K′.y ∙ cong₂ B._+_ J.reads K′.reads ∙ t
          ∙ cong (SqRed⁺ 62 1) (sym r) ∙ sym (SqRed⁺-natural 62 1 d u)))) }) (low 62 (0 , refl) w)
