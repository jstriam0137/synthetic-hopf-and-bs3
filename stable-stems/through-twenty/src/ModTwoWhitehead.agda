{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ModTwoWhitehead where

-- The two words in the adjoint of the Whitehead square differ by
-- a permutation of the sphere factors. A mod-two class cannot
-- distinguish the two orders, even for an even-dimensional target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; invSphere)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
import SpherePairDetection
import LoopProductComparison
import WhiteheadDifference

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (isConnectedEM; Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import ModTwoSphereSwap
import QuadraticLoopDescent

module At (i : ℕ) where
  private module Swap = ModTwoSphereSwap.At i
  open QuadraticLoopDescent.At i using (Source; Target; adjoint; inclusion; extend-over)
  module Null where
    k = 2 + i
    Z = Swap.Z
    open WhiteheadDifference.At k
    m = n + n
    module In (level : isOfHLevel (n + m) (typ (Ω Z)))
       (q : Ω Y →∙ Ω Z) where
      u : L → typ (Ω Z)
      u = fst q
      Boundary = (x : S₊ n) → u (c ∙ σ x) ≡ u c
      private
        pair : S₊ m → L → typ (Ω Z)
        pair s v = u (fst w s ∙ v)
        module P = LoopProductComparison.On (S₊∙ m) (Ω Y) (n + m)
          (isConnected⋁↪ {n = k + n} {m = k}
            (sphereConnected m) (isConnectedPath (suc n) (sphereConnected (suc n)) _ _))
          (pt Z) level pair

        abstract
          compare : (s : S₊ m) (v : L) → pair s v ≡ u v → u (fst w s) ≡ refl
          compare s v e = cong u (rUnit _)
            ∙ P.compare s v (e ∙ cong u (lUnit v ∙ cong (_∙ v) (sym (snd w))))
            ∙ cong u (sym (rUnit _) ∙ snd w) ∙ snd q

      module Along (axes : Boundary) where
        private
          start : σ b ≡ refl
          start = snd (toSuspPointed X)
          l : (x : S₊ n) → u c ≡ u (word x b)
          l x = sym (axes x) ∙ cong (λ z → u (c ∙ z)) (rUnit _ ∙ cong (σ x ∙_) (sym start))
          r : (y : S₊ n) → u c ≡ u (word b y)
          r y = sym (axes y) ∙ cong (λ z → u (c ∙ z)) (lUnit _ ∙ cong (_∙ σ y) (sym start))
          module Order = Swap.Axes (λ x y → u (word x y)) (u c) l r

          zero : (x y : S₊ n) → u (fst w (x ⌣S y)) ≡ refl
          zero x y = compare (x ⌣S y) (word y (invSphere x))
            (cong u (difference x y) ∙ Order.swap (invSphere x) y)

        opaque
          null : (s : S₊ m) → u (fst w s) ≡ refl
          null = SpherePairDetection.Detect.On.read k (pt Z) (λ s → u (fst w s)) zero

  private
    n = 3 + i
    m = n + n
    K = EM∙ ℤ/2 m
    e = Iso-EM-ΩEM+1 {G = ℤ/2} m
    height : suc i + (2 + m) ≡ n + m
    height = solveℕ!
    depth : suc m ≡ (2 + i) + (2 + n)
    depth = solveℕ!
    point : suc m ≡ ((2 + i) + n) + 2
    point = solveℕ!
    level : isOfHLevel (n + m) Swap.L
    level = subst (λ u → isOfHLevel u Swap.L) height
      (isOfHLevelPlus (suc i) (isOfHLevelPath' (2 + m) (hLevelEM ℤ/2 (suc m)) _ _))

    module Along (q : Source →∙ Ω Swap.Z) where
      module A = Null.In level q
      abstract
        exists : T.∥ A.Boundary ∥₁
        exists = Dim.sphere n _ λ x → isConnectedPath (suc n)
          (isConnectedSubtr (2 + n) (2 + i)
            (subst (λ u → isConnected u Swap.L) depth
              (isConnectedPath (suc m) (isConnectedEM (suc m)) _ _))) _ _

        zero : T.∥ ((s : S₊ m) → fst q (fst adjoint s) ≡ refl) ∥₁
        zero = T.map A.Along.null exists

  module Extend (f : typ Source → typ K) where
    private
      module Point (p : f (pt Source) ≡ pt K) where
        q : Source →∙ Ω Swap.Z
        q = Iso.fun e ∘ f , cong (Iso.fun e) p ∙ EM→ΩEM+1-0ₖ {G = ℤ/2} m

        abstract
          extend : T.∥ Σ[ v ∈ (typ Target → typ K) ] v ∘ fst inclusion ≡ f ∥₁
          extend = T.∣ extend-over (hLevelEM ℤ/2 m) f
            (T.map (λ h → Iso.inv e refl , λ s → sym (Iso.ret e _) ∙ cong (Iso.inv e) (h s))
              (Along.zero q)) ∣₁

    abstract
      exists : T.∥ Σ[ v ∈ (typ Target → typ K) ] v ∘ fst inclusion ≡ f ∥₁
      exists = T.rec T.squash₁ Point.extend
        (Dim.inhabited (isConnectedPath 1 (isConnectedSubtr 2 ((2 + i) + n) (subst (λ u → isConnected u (typ K)) point (isConnectedEM m))) _ _))
