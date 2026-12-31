{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenInterchange where

-- The full Cartesian product also detects the interchange defect.
-- Restriction from the smash product lifts both paths and their squares.

open import Cubical.Foundations.Prelude

private module EighteenTurn where
  -- Calibrate the last two transpositions with the suspended Hopf map.

  open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_; idfun∙; const∙)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Foundations.Equiv using (equivToIso)
  open import Cubical.Data.Empty using (⊥)
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (north; merid)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StableStems.Range using (module Stem)
  open import SuspendedEtaChain using (η₃; η₃-nonzero)
  open import SuspendedClasses using (normalize)
  open import TurnAdjunction using (S; Detected; pull; pointed)
  import TurnCalibration as Calibration
  open import TwoComponents using (from; paths; Two)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
  open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr)
  open import StableStems.ClassicalLow using (first)
  import EighteenSwapNorm
  import EvenSquareNorm

  private
    module H = Stem 1 using (on-representative; stabilize; suspend)

    Y = (Ω^ 35) (S₊∙ 37)

    loops : ℕ → Pointed₀ → Pointed₀
    loops zero T = T
    loops (suc n) T = loops n (Ω T)

    F : (n : ℕ) → S (n + 2) →∙ S (n + 1)
    F zero = HopfMap
    F (suc n) = H.suspend η₃ n

    advance : (n : ℕ) → F (suc n) ≡ suspMap (n + 2) (F n)
    advance zero = refl
    advance (suc n) = refl

    abstract
      iterate : (n : ℕ) (T : Pointed₀) →
        Detected (n + 2) (n + 1) (fst (F n)) T →
        Detected 2 1 (fst HopfMap) (loops n T)
      iterate zero T d = d
      iterate (suc n) T d = iterate n (Ω T) (pull (n + 2) (n + 1) (fst (F n)) T
        (subst (λ f → Detected (suc (n + 2)) (suc (n + 1)) (fst f) T)
          (advance n ∙ sym (normalize (n + 2) (F n))) d))

      survives : ∣ F 35 ∣₂ ≡ 1π' 38 → ⊥
      survives p = η₃-nonzero (isoFunInjective (equivToIso (fst (H.stabilize 34))) _ _
        (H.on-representative η₃ 34 ∙ p ∙ sym (IsGroupHom.pres1 (snd (H.stabilize 34)))))

      higher : Detected 37 36 (fst (F 35)) (S₊∙ 37)
      higher = idfun∙ _ , λ h → survives (cong ∣_∣₂ (pointed (F 35) h))

      detector : Detected 2 1 (fst HopfMap) Y
      detector = iterate 35 (S₊∙ 37) higher

    module G = EighteenSwapNorm.At (Ω (S₊∙ 37)) using (Z; detect; swap)
    module C = Calibration.At Y using (Z)

    abstract
      generic : Calibration.At.Test Y
      generic = Calibration.Proof.obstruction Y detector

      choice : (x y : C.Z) → Two (x ≡ y)
      choice = paths (Ω (Ω Y)) (isHomogeneousPath _ _)
        (from (invEquiv (compEquiv (fst (first 34))
          (isoToEquiv (fst (π'Gr≅πGr 37 (S₊∙ 37)))))))

  abstract
    obstruction : Σ[ z ∈ G.Z ] (EvenSquareNorm.Zero G.swap z refl → ⊥)
    obstruction = G.detect (generic choice)

private module SmashEighteen where
  -- Transfer the double-interchange test to the ordinary smash product.

  open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
  open import Cubical.Foundations.Equiv using (isEquiv; equivToIso; invEq; secEq)
  open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv; isoFunInjective)
  open import Cubical.Data.Empty using (⊥)
  open import CubicalCellSphere using (Cell; apply)
  open import NormNaturality using (Involution; action; Intertwines; compare; module Along)
  open import Cubical.Foundations.Equiv.Properties using (isEquivCong)
  open import Cubical.Foundations.Path using (compPathl-cancel)
  import CancelTurns as D
  import SmashNorm
  import CellRecursor
  import EighteenSwapNorm as N
  open import EvenSquareNorm using (Zero)
  open import SmashCell using () renaming (module Eighteen to O)

  module Reflect {X Y : Type₀} {A : Involution X} {B : Involution Y} {f : X → Y}
    (w : Intertwines A B f) (h : isEquiv f) where
    private module I = Involution A using (S; d)
    private module J = Involution B using (S; d; norm)
    open Intertwines w using (e)

    abstract
      zero : (x : X) → Zero J.S (f x) (J.d (f x)) → Zero I.S x (I.d x)
      zero x (q , t) = p , isoFunInjective (equivToIso (_ , isEquivCong (f , h))) _ _
        (Along.backward w x p (cong (J.norm (f x)) base ∙ t))
        where
        i : isEquiv (cong {x = I.S x} {y = x} f)
        i = isEquivCong (f , h)
        p : I.S x ≡ x
        p = invEq (_ , i) (sym (e x) ∙ q)
        base : Along.send w x p ≡ q
        base = D.expose (e x) (cong f p)
          ∙ cong (e x ∙_) (secEq (_ , i) (sym (e x) ∙ q)) ∙ compPathl-cancel (e x) q

  module At (Y : Pointed₀) where
    module A = N.At Y using (Z; swap)
    module S = SmashNorm.At O.A∙ Y
    private
      module Q = SmashNorm.Pre O.collapse (pt S.P∙) Y using (good; restrict)
      open O using (B; B∙; z; b; swap; twice; writeB)
      M = B∙ →∙ Y

      reverse : M → M
      reverse (g , p) = (λ x → g (swap x)) , p

      reflected : (g : M) → reverse (reverse g) ≡ g
      reflected (g , p) i = (λ x → g (twice x i)) , p

      orbit : Involution M
      orbit = action reverse reflected

      bridge : Intertwines orbit S.orbit Q.restrict
      Intertwines.e bridge (g , p) i = (λ a → g (O.intertwine a (~ i))) , p
      Intertwines.c bridge (g , p) i j = (λ a → g (O.coherence a (~ j) (~ i))) , p

      write : {T : Type₀} (x : T) → Cell 35 x → B∙ →∙ (T , x)
      write x c = writeB x c , refl

      abstract
        unique : {T : Type₀} (g : B → T) → write (g z) (apply 35 g b) ≡ (g , refl)
        unique g i = (λ x → go x i) , refl
          where
          go : (x : B) → writeB (g z) (apply 35 g b) x ≡ g x
          go z = refl
          go (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18) = refl

        good : isEquiv (write (pt Y))
        good = CellRecursor.At.good B∙ (typ Y) (Cell 35) write
          (λ g → apply 35 g b) unique (λ _ _ → refl) (pt Y)

      raw : Involution A.Z
      raw = action A.swap (λ _ → refl)

      e : (w : A.Z) (x : B) → writeB (pt Y) w (swap x) ≡ writeB (pt Y) (A.swap w) x
      e w z = refl
      e w (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18) = refl

      c : (w : A.Z) (x : B) → Square (e w (swap x)) refl
        (cong (writeB (pt Y) w) (twice x)) (e (A.swap w) x)
      c w z = refl
      c w (b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18) = refl

      cells : Intertwines raw orbit (write (pt Y))
      Intertwines.e cells w i = (λ x → e w x i) , refl
      Intertwines.c cells w i j = (λ x → c w x i j) , refl

    abstract
      detect : Σ[ u ∈ A.Z ] (Zero A.swap u refl → ⊥) →
        Σ[ g ∈ S.M ] (Zero S.reverse g (S.reflect g) → ⊥)
      detect (u , n) = Q.restrict (write (pt Y) u) , λ r → n (Reflect.zero cells good u
        (Reflect.zero bridge (Q.good (isoToIsEquiv O.comparison)) _ r))

open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Wedge using (⋁↪)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import EvenSquareNorm using (Zero)
import CofibreRestriction as R
import CancelTurns as D

open import SmashCell using () renaming (module Eighteen to O)
import SmashNorm
import InterchangePaths

X = S₊∙ 18
Y = Ω (S₊∙ 37)
P = typ X × typ X
M = P → typ Y
swap : {A : Type} → (P → A) → P → A
swap f (x , y) = f (y , x)

private
  module Q = SmashNorm.At X Y
  module A = R.At (⋁↪ {A = X} {B = X}) Y
  open A using (restrict)
  abstract
    connected : isConnectedFun 3 restrict
    connected = A.connected 3 (R.Wedge.connected X (typ Y) 4 (isConnectedSubtr 5 32 s)
      (R.sphere 4 18 (isConnectedSubtr 22 15 s)))
      where
      s : isConnected 37 (typ Y)
      s = isConnectedPath 37 (sphereConnected 37) _ _

    recover : (f : Q.M) → Zero swap (restrict f) refl → T.∥ Zero Q.reverse f (Q.reflect f) ∥₁
    recover f (p , t) = T.rec T.squash₁ step
      (isConnectedSuc→isSurjection (isConnectedCong 2 restrict connected {Q.reverse f} {f}) p)
      where
      step : Σ[ q ∈ Q.reverse f ≡ f ] cong restrict q ≡ p →
        T.∥ Zero Q.reverse f (Q.reflect f) ∥₁
      step (q , a) = T.map (λ z → q , fst z) (isConnectedSuc→isSurjection
        (isConnectedCong 1 (cong restrict) (isConnectedCong 2 restrict connected)
          {D._⊕_ (cong Q.reverse q) q} {Q.reflect f})
        (InterchangePaths.map restrict (cong Q.reverse q) q
          ∙ cong₂ D._⊕_ (cong (cong swap) a) a ∙ t))

  Witness : Pointed₀ → Type
  Witness Z = Σ[ g ∈ SmashNorm.At.M Z Y ]
    (Zero (SmashNorm.At.reverse Z Y) g (SmashNorm.At.reflect Z Y g) → ⊥)

  abstract
    detected : Witness X
    detected = subst Witness (ua∙ (fst O.SphereA.chart) (snd O.SphereA.chart))
      (SmashEighteen.At.detect Y EighteenTurn.obstruction)

abstract
  obstruction : Σ[ v ∈ M ] (Zero swap v refl → ⊥)
  obstruction = let g , d = detected in
    restrict g , λ r → T.rec isProp⊥ d (recover g r)
