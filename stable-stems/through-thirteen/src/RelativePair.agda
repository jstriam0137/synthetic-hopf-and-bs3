{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RelativePair where

-- A section for an unordered pair of labels, relative to both axes.
-- The two axes intersect in a point. Including their compatibility
-- is important for the truncation bound.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.SteenrodSource.Cubical.Foundations.Equiv.HalfAdjoint using (ΠIso)
open import HopfInvariantOne.SteenrodSource.Cubical.Data.Bool using (ΠBool×Iso; CasesBool)
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
  using (BipointedUnordJoin; Iso-BipointedUnordJoin-BipointedJoinBool;
         Iso-ΣBipointedJoinBool-Bipointed; IsoBipointedJoinBool₃; BipointedJoinBool'')
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import SyntheticGeometry.Cellular.DimensionFibrations using (sections-connected)

Two = RP∞' ℓ-zero
standard = RP∞'∙ ℓ-zero

abstract
  connected-total : {A : Type₀} {Q : A → Type₀} (d : ℕ) → isConnected d A →
    ((x : A) → isConnected d (Q x)) → isConnected d (Σ A Q)
  connected-total {A} {Q} d c k = isConnectedFun→isConnected d
    (isConnectedComp (λ _ → tt) fst d (isConnected→isConnectedFun d c)
      (λ a → isConnectedRetractFromIso d (invIso (fiberProjIso A Q a)) (k a)))

module Labels (n : ℕ) where
  X = S₊∙ n
  Lab : Two → Type₀
  Lab U = fst U → S₊ n
  Raw : Two → ℕ → Type₀
  Raw U m = Lab U → EM ℤ/2 m
  Axes : (U : Two) (m : ℕ) → Raw U m → Type₀
  Axes U m = BipointedUnordJoin U (λ _ → X) (EM∙ ℤ/2 m)
  Relative : Two → ℕ → Type₀
  Relative U m = Σ (Raw U m) (Axes U m)

  curry : (m : ℕ) → Iso (Relative standard m) (X →∙ (X →∙ EM∙ ℤ/2 m ∙))
  curry m = compIso (Σ-cong-iso-snd (λ f →
      Iso-BipointedUnordJoin-BipointedJoinBool (λ _ → X) (EM∙ ℤ/2 m) f))
    (compIso (invIso (Σ-cong-iso (compIso (invIso curryIso)
      (invIso (ΠIso ΠBool×Iso λ f → idIso))) λ g → idIso))
      (Iso-ΣBipointedJoinBool-Bipointed X X (EM∙ ℤ/2 m)))

  abstract
    level : (m k : ℕ) → suc n + (n + k) ≡ 2 + m →
      (U : Two) → isOfHLevel (suc k) (Relative U m)
    level m k e = RP∞'pt→Prop (λ _ → isPropIsOfHLevel _)
      (isOfHLevelRetractFromIso _ (curry m)
        (isConnected→∙ (suc n) k (sphereConnected n)
          (isConnected→∙ (suc n) (n + k) (sphereConnected n)
            (subst (λ j → isOfHLevel j (EM ℤ/2 m)) (sym e) (hLevelEM ℤ/2 m)))))

    axes : (m d : ℕ) → (d + suc n) ≡ m → (2 + d) ≤ m →
      (U : Two) (f : Raw U m) → isConnected (suc d) (Axes U m f)
    axes m d e (k , p) = RP∞'pt→Prop (λ _ → isPropΠ λ _ → isPropIsContr)
      λ f → isConnectedRetractFromIso _ (compIso
        (Iso-BipointedUnordJoin-BipointedJoinBool (λ _ → X) (EM∙ ℤ/2 m) f)
        (IsoBipointedJoinBool₃ X X (EM∙ ℤ/2 m) _))
        (pairs (λ a b → f (CasesBool {A = λ _ → S₊ n} true a b)))
      where
      side : (g : S₊ n → EM ℤ/2 m) → isConnected (suc d) ((x : S₊ n) → g x ≡ pt (EM∙ ℤ/2 m))
      side g = sections-connected n d (sphere n) _ (λ x →
        subst (λ j → isConnected j (g x ≡ pt (EM∙ ℤ/2 m))) (sym e) (isConnectedPath m (isConnectedEM m) _ _))
      pairs : (g : S₊ n → S₊ n → EM ℤ/2 m) →
        isConnected (suc d) (BipointedJoinBool'' X X (EM∙ ℤ/2 m) g)
      pairs g = connected-total _ (side (g (pt X))) λ l →
        connected-total _ (side (λ x → g x (pt X))) λ r →
          isConnectedPath (suc d) (isConnectedSubtr (2 + d) k
            (subst (λ j → isConnected j (g (pt X) (pt X) ≡ pt (EM∙ ℤ/2 m)))
              (sym p) (isConnectedPath m (isConnectedEM m) _ _))) _ _
