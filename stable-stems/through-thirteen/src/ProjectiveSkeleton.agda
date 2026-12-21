{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ProjectiveSkeleton where

-- Finite approximations of B(C₂) by successively joining the fibres
-- of the universal cover. The dimension controls choices of maps
-- into connected spaces, the connectivity detects equalities.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Fin using (Iso-Bool-Fin2)
open import Cubical.HITs.Join using (join; inl; joinPushout-iso-join)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; Iso-EM-ΩEM+1)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import SyntheticGeometry.Cellular.DimensionFibrations using (sigma-dimension; dimension-proposition)
import SyntheticGeometry.Cellular.LowerOrbit.SigmaPushout as SP
open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)

B = EM ℤ/2 1
base : B
base = 0ₖ 1
D : B → Type₀
D t = base ≡ t
cover : ℕ → B → Type₀
cover zero = D
cover (suc n) t = join (D t) (cover n t)
RP : ℕ → Type₀
RP n = Σ B (cover n)
origin : (n : ℕ) → RP n
origin zero = base , refl
origin (suc n) = base , inl refl

abstract
  paths : (t : B) → isConnected 1 (D t)
  paths t = isConnectedPath 1 (isConnectedEM 1) base t

  discrete : (t : B) → Dim.Dimension ℓ-zero 0 (D t)
  discrete t = Tr.rec dimension-proposition (λ p → subst (λ u → Dim.Dimension ℓ-zero 0 (D u)) p
    (Dim.along-equiv (isoToEquiv (compIso Iso-Bool-Fin2 (Iso-EM-ΩEM+1 {G = ℤ/2} 0))) Dim.boolean))
    (fst (paths t))

  connected : (n : ℕ) (t : B) → isConnected (suc n) (cover n t)
  connected zero = paths
  connected (suc n) t = connected-join 1 (suc n) (paths t) (connected n t)

  dimension : (n : ℕ) → Dim.Dimension ℓ-zero n (RP n)
  dimension zero = Dim.contractible (isContrSingl base)
  dimension (suc n) = Dim.along-equiv
    (compEquiv (invEquiv F.equivalence) (Σ-cong-equiv-snd (λ t →
      isoToEquiv (joinPushout-iso-join (D t) (cover n t)))))
    (Dim.pushout n F.total-left F.total-right edges (Dim.weaken vertex) (Dim.weaken (dimension n)))
    where
    module F = SP.Family D (cover n) (λ t → D t × cover n t) (λ _ → fst) (λ _ → snd)
    vertex : {k : ℕ} → Dim.Dimension ℓ-zero k (RP 0)
    vertex {zero} = Dim.contractible (isContrSingl base)
    vertex {suc k} = Dim.weaken (vertex {k})
    edges : Dim.Dimension ℓ-zero n (Σ[ t ∈ B ] D t × cover n t)
    edges = subst (λ k → Dim.Dimension ℓ-zero k (Σ[ t ∈ B ] D t × cover n t)) (+-zero n) (Dim.along-equiv (isoToEquiv (iso (λ { ((t , u) , p) → t , p , u })
                                            (λ { (t , p , u) → (t , u) , p })
                                            (λ _ → refl) (λ _ → refl)))
      (sigma-dimension {A = RP n} {B = λ x → D (fst x)} n 0 (dimension n) (λ x → discrete (fst x))))

  extend : ∀ {ℓ} (n : ℕ) (Q : B → Type ℓ) → ((t : B) → isOfHLevel (suc n) (Q t)) →
    ((x : RP n) → Q (fst x)) → (t : B) → Q t
  extend n Q level f t = Tr.rec (level t) (λ u → f (t , u)) (fst (connected n t))

  based : ∀ {ℓ} (n : ℕ) (Q : RP (suc n) → Type ℓ) → ((x : RP (suc n)) → isProp (Q x)) →
    Q (origin (suc n)) → (x : RP (suc n)) → Q x
  based n Q prop q (t , a) = Tr.rec (prop (t , a)) (λ p →
    Tr.rec (prop (t , a)) (λ r → subst Q (ΣPathP (p , toPathP r)) q)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 n (subst (λ j → isConnected j (cover (suc n) t))
        (+-comm 2 n) (connected (suc n) t))) (subst (cover (suc n)) p (inl refl)) a)))
    (fst (paths t))
