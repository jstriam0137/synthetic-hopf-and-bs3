{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedSecondLayer where

-- Only the second-layer coordinates above degree 49 survive on
-- the suspended marked cone.  The high tail carries a canonical
-- lift across the two bottom coordinates of the third layer.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)

private module MarkedFibreNull where
  -- A based family of points in a fibre contracts as soon as its
  -- projection does if the space of based families of loops in the
  -- base is a proposition.  No choice of a second null is needed.

  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import LoopFiberBoundary using (proj; sequence)

  abstract
    descend : {C X L : Pointed₀} (p : X →∙ L) → isProp (C →∙ Ω L) →
      (f : C →∙ fiber∙ p) → proj p ∘∙ f ≡ const∙ _ _ → f ≡ const∙ _ _
    descend {C} {X} {L} p h f e =
      sym A.lift-square ∙ cong (proj (proj p) ∘∙_) (unique A.pointed-lift (const∙ _ _))
      ∙ constantPointed≡ _ refl
      where
      module A = PointedLift (proj p) f e
      unique : isProp (C →∙ fiber∙ (proj p))
      unique = isOfHLevelRespectEquiv 1 (isoToEquiv (pre∘∙equiv {A = C} (fst (sequence p)))) h

  -- A high projection r and its section b supply a representative
  -- in which the first coordinates are pinned to zero.  The family
  -- is evaluated in the fibre of o, retaining its lower null tracks.
  module Along {C X L H F O : Pointed₀}
    (p : X →∙ L) (r : Ω L →∙ Ω H) (b : Ω H →∙ Ω L)
    (split : (y : C →∙ Ω L) →
      b ∘∙ (r ∘∙ y) ≡ y)
    (boundary : Ω L →∙ F) (zero : boundary ∘∙ Ω→ p ≡ const∙ _ _)
    (o : F →∙ O) (J : Ω H →∙ fiber∙ o)
    (reads : proj o ∘∙ J ≡ boundary ∘∙ b)
    (hi : isProp (C →∙ Ω O)) where

    module At (a : C →∙ Ω X) where
      y = Ω→ p ∘∙ a
      high = r ∘∙ y

      abstract
        vanishes : J ∘∙ high ≡ const∙ _ _
        vanishes = descend o hi _ (sym (∘∙-assoc (proj o) J high)
          ∙ cong (_∘∙ high) reads ∙ ∘∙-assoc boundary (b) high
          ∙ cong (boundary ∘∙_) (split y)
          ∙ sym (∘∙-assoc boundary (Ω→ p) a)
          ∙ cong (_∘∙ a) zero ∙ constantPointed≡ _ refl)

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import SteenrodChains using (shift)
open import StableProfiles using (P2)
open import MarkedAdjointBoundary using (boundary; consecutive)

K = EM∙ ℤ/2
d : ℕ → ℕ
d i = 44 + shift P2 i

L : Pointed₀
L = ((i : Fin 11) → typ (K (d (fst i)))) , (λ i → pt (K (d (fst i))))
H : Pointed₀
H = ((i : Fin 8) → typ (K (d (3 + fst i)))) , (λ i → pt (K (d (3 + fst i))))
O : Pointed₀
O = (typ (K 46) × typ (K 49)) , (pt (K 46) , pt (K 49))

tail : L →∙ H
fst tail v (i , t) = v (suc (suc (suc i)) , t)
snd tail = refl

trim : Ω L →∙ Ω H
fst trim v j = fst tail (v j)
snd trim = refl

pad : Ω H →∙ Ω L
fst pad v j (0 , tt) = pt (K 46)
fst pad v j (1 , tt) = pt (K 48)
fst pad v j (2 , tt) = pt (K 49)
fst pad v j (suc (suc (suc i)) , t) = v j (i , t)
snd pad u j (0 , tt) = pt (K 46)
snd pad u j (1 , tt) = pt (K 48)
snd pad u j (2 , tt) = pt (K 49)
snd pad u j (suc (suc (suc i)) , t) = pt H (i , t)

abstract
  high : isConnected 52 (typ H)
  high = finite-product-connected 52 (λ i → typ (K (d (3 + fst i)))) conn
    where
    conn : (i : Fin 8) → isConnected 52 (typ (K (d (3 + fst i))))
    conn (0 , tt) = isConnectedSubtr 52 1 (isConnectedEM 52)
    conn (1 , tt) = isConnectedSubtr 52 2 (isConnectedEM 53)
    conn (2 , tt) = isConnectedSubtr 52 3 (isConnectedEM 54)
    conn (3 , tt) = isConnectedSubtr 52 9 (isConnectedEM 60)
    conn (4 , tt) = isConnectedSubtr 52 10 (isConnectedEM 61)
    conn (5 , tt) = isConnectedSubtr 52 11 (isConnectedEM 62)
    conn (6 , tt) = isConnectedSubtr 52 13 (isConnectedEM 64)
    conn (7 , tt) = isConnectedSubtr 52 25 (isConnectedEM 76)

  low : isOfHLevel 51 (typ O)
  low = isOfHLevel× 51 (isOfHLevelPlus 3 (hLevelEM ℤ/2 46)) (hLevelEM ℤ/2 49)

module Cut (C : Pointed₀) (c : isConnected 50 (typ C)) where
  abstract
    trivial : {D : Pointed₀} → isOfHLevel 51 (typ D) → isProp (C →∙ Ω D)
    trivial {D} h = isConnected→∙ {A = C} {B = Ω D} 50 0 c (isOfHLevelPath' 50 h _ _)

  private
    abstract
      initial : (y : C →∙ Ω L) (i : Fin 11) → isOfHLevel 51 (typ (K (d (fst i)))) →
        (x : typ C) → refl ≡ (λ j → fst y x j i)
      initial y i h x = cong (λ u → fst u x)
        (trivial {K (d (fst i))} h (const∙ _ _) (Ω→ pr ∘∙ y))
        ∙ sym (doubleCompPath-filler refl (λ j → fst y x j i) refl)
        where
        pr : L →∙ K (d (fst i))
        pr = (λ v → v i) , refl

  abstract
    split : (y : C →∙ Ω L) → pad ∘∙ (trim ∘∙ y) ≡ y
    split y = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x t j i → each x i t j)
      where
      each : (x : typ C) (i : Fin 11) →
        Path (pt L i ≡ pt L i)
          (λ j → fst pad (fst trim (fst y x)) j i) (λ j → fst y x j i)
      each x (0 , tt) = initial y (0 , tt) (isOfHLevelPlus 3 (hLevelEM ℤ/2 46)) x
      each x (1 , tt) = initial y (1 , tt) (isOfHLevelPlus 1 (hLevelEM ℤ/2 48)) x
      each x (2 , tt) = initial y (2 , tt) (hLevelEM ℤ/2 49) x
      each x (suc (suc (suc i)) , t) = refl

module Projection {X : Pointed₀} (p : X →∙ L) (o : fiber∙ p →∙ O) where
  private
    abstract
      vanishing : o ∘∙ (boundary p ∘∙ pad) ≡ const∙ _ _
      vanishing = isConnected→∙ {A = Ω H} {B = O} 51 0 (isConnectedPath 51 high _ _) low _ _
    module J = PointedLift o (boundary p ∘∙ pad) vanishing

  open J public using () renaming (pointed-lift to letter; lift-square to reads)

  module From (C : Pointed₀) (c : isConnected 50 (typ C)) (a : C →∙ Ω X) where
    private
      module N = Cut C c using (split; trivial)
      module A = MarkedFibreNull.Along p trim pad N.split (boundary p) (consecutive p)
        o letter reads (N.trivial {O} low) using (module At)

    open A.At a public using () renaming (high to upper; vanishes to vanishes)
