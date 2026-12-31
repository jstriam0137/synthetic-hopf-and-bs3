{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RaiseFirstPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.ZCohomology.Base

module HigherAdditive where
  -- For an operation that raises degree by four, the two-variable
  -- difference vanishes by connectivity as soon as the input degree is five.
  open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
  open import Cubical.Foundations.Path using (compPathr-cancel)
  open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath')
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; lUnitₖ; rUnitₖ)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
  open import StemSeven.BinaryDeloopK using (Additive)

  module _ (k : ℕ) (T : Pointed₀) (level : isOfHLevel ((6 + k) + 5) (typ (Ω T)))
    (f : coHomK-ptd (5 + k) →∙ Ω T) where
    private
      n = 5 + k
      X = coHomK n
      K = coHomK-ptd n
      b = 0ₖ n
      L = typ (Ω T)
      u = fst f

      F G : X → X → L
      F x y = u (x +ₖ y)
      G x y = u x ∙ u y
      right : (x : X) → F x b ≡ G x b
      right x = cong u (rUnitₖ n x) ∙ rUnit (u x) ∙ cong (u x ∙_) (sym (snd f))
      left : (y : X) → F b y ≡ G b y
      left y = cong u (lUnitₖ n y) ∙ lUnit (u y) ∙ cong (_∙ u y) (sym (snd f))
      U V : X → K →∙ Ω T
      U x = (λ y → F x y ∙ sym (G x b)) ,
        cong (_∙ sym (G x b)) (right x) ∙ Cubical.Foundations.GroupoidLaws.rCancel _
      V x = (λ y → G x y ∙ sym (G x b)) , Cubical.Foundations.GroupoidLaws.rCancel _
      small : isOfHLevel 6 (K →∙ Ω T)
      small = isConnected→∙ {A = K} {B = Ω T} (6 + k) 5 (isConnectedKn (4 + k)) level

    abstract
      additive : Additive n T f
      additive x y = sym (compPathr-cancel (G x b) (F x y)) ∙
        cong (λ h → fst h y ∙ G x b) (eq x) ∙ compPathr-cancel (G x b) (G x y)
        where
        eq : (t : X) → U t ≡ V t
        eq t = Tr.elim {B = λ _ → U t ≡ V t} (λ _ → isOfHLevelPath' 5 small _ _)
          (λ p → cong U p ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt (λ z → cong (_∙ sym (G b b)) (left z))) ∙ sym (cong V p))
          (fst (isConnectedSubtr' k 5 (isConnectedPath n (isConnectedKn (4 + k)) t b)))

-- Every degree-four operation on degree-five integral classes
-- extends over the requested number of deloopings of its target.
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Tactics.NatSolver
open import StemSeven.ReducedPowerLoops using (step)
import StemSeven.BinaryDeloopK as D

Loops : ℕ → Pointed₀ → Pointed₀
Loops zero T = T
Loops (suc k) T = Loops k (Ω T)

opaque
  down : (k : ℕ) {T : Pointed₀} → (coHomK-ptd (5 + k) →∙ T) → coHomK-ptd 5 →∙ Loops k T
  down zero f = f
  down (suc k) f = down k (step (5 + k) f)

module Next (k : ℕ) (T : Pointed₀) (l : isOfHLevel (12 + k) (typ T))
  (f : coHomK-ptd (5 + k) →∙ Ω T) where
  private
    left : 11 + k ≡ (6 + k) + 5
    left = solveℕ!
    right : (6 + k + k) + (12 + k) ≡ (6 + k) + (6 + k) + (6 + k)
    right = solveℕ!
    level : isOfHLevel ((6 + k) + 5) (typ (Ω T))
    level = subst (λ n → isOfHLevel n (typ (Ω T))) left (isOfHLevelPath' (11 + k) l _ _)

    high : isOfHLevel ((6 + k) + (6 + k) + (6 + k)) (typ T)
    high = subst (λ n → isOfHLevel n (typ T)) right (isOfHLevelPlus {n = 12 + k} (6 + k + k) l)

    module B = D.On (5 + k) T high f (HigherAdditive.additive k T level f)
  open B public using (operation)
  abstract
    agrees : step (5 + k) operation ≡ f
    agrees = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt B.loops)

opaque
  unfolding down
  raise : (k : ℕ) {T : Pointed₀} → isOfHLevel (11 + k) (typ T) →
    (f : coHomK-ptd 5 →∙ Loops k T) →
    Σ[ u ∈ (coHomK-ptd (5 + k) →∙ T) ] down k u ≡ f
  raise zero l f = f , refl
  raise (suc k) {T} l f = M.operation , cong (down k) M.agrees ∙ snd u
    where
    u : Σ[ v ∈ (coHomK-ptd (5 + k) →∙ Ω T) ] down k v ≡ f
    u = raise k {Ω T} (isOfHLevelPath' (11 + k) l _ _) f
    module M = Next k T l (fst u)
