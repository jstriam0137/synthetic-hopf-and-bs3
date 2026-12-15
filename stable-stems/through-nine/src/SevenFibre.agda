{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenFibre where

-- The integral degree-seventeen comparison identifies π₁₃ through
-- π₁₅ of the first James fibre with the corresponding groups of S⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SevenFibreHopf public using (James; E₆; H; H-map)
import JamesFibreComparison as Lift
import SixFibre as Six
import SevenFibreExact as Sequence
import SevenRestriction as R
import SevenAlgebra as Algebra

Comparison : James → Type₁
Comparison h = (A : AbGroup ℓ-zero) → isEmbedding (R.Extend.compare A 17 (fst h))

private
  X = S₊∙ 6
  Z = Ω (S₊∙ 13)
  σ = toSuspPointed X
  B = π'Gr 13 X
  E = suspMapπ'Hom {A = X} 13

module On (h : James) (p : h ∘∙ σ ≡ const∙ X Z) (comparison : Comparison h) where
  module F = π'LES h
  j = Lift.FibreLift.lift h σ p
  module G = π'LES j
  read = H h 14

  abstract
    connected-projection : isConnectedFun 12 (λ (a : typ F.fib) → fst a)
    connected-projection x = isConnectedRetractFromIso 12
      (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
      (isConnectedPath 12 (isConnectedPath 13 (sphereConnected 13) _ _) _ _)

    first : isConnected 7 (typ F.fib)
    first = connectedFunPresConnected 7 {f = fst}
      (isConnectedPath 7 (sphereConnected 7) _ _) (isConnectedFunSubtr 7 5 _ connected-projection)

    second : isConnected 11 (typ G.fib)
    second = isConnectedFunCancel' (fst j) fst 11 connected-projection
      (isConnectedFunSubtr 11 1 _ (isConnectedσ 5 {A = X} (sphereConnected 6))) (pt F.fib)

    acyclic : All G.fib 15
    acyclic A = fibre (fst j) (isConnectedSubtr 3 4 first) A 15
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl)
        A 16 (comparison A))) (pt F.fib)

    twelve : isContr (π' 12 G.fib)
    twelve = detect 11 G.fib (isConnectedSubtr 3 8 second)
      (λ A → down A 12 (down A 13 (down A 14 (acyclic A))))

    thirteen : isContr (π' 13 G.fib)
    thirteen = detect 12 G.fib (isConnectedSubtr 3 8 second)
      (λ A → down A 13 (down A 14 (acyclic A)))

    fourteen : isContr (π' 14 G.fib)
    fourteen = detect 13 G.fib (isConnectedSubtr 3 8 second)
      (λ A → down A 14 (acyclic A))

    fifteen : isContr (π' 15 G.fib)
    fifteen = detect 14 G.fib (isConnectedSubtr 3 8 second) acyclic

  module At₁₂ = Sequence.Degree h j (λ _ → refl) 12 (Six.Along.inclusion j 11 twelve thirteen)
  module At₁₃ = Sequence.Degree h j (λ _ → refl) 13 (Six.Along.inclusion j 12 thirteen fourteen)
  module At₁₄ = Sequence.Degree h j (λ _ → refl) 14 (Six.Along.inclusion j 13 fourteen fifteen)
  d = At₁₃.boundary

  abstract
    injective : isInjective E₆
    injective = At₁₄.injective (fourth-stem 7)

    exact-lower : (x : π' 14 (S₊∙ 7)) → isInKer (H h 12) x →
      isInIm (suspMapπ'Hom {A = X} 12) x
    exact-lower = At₁₂.exact

    exact : (x : π' 16 (S₊∙ 7)) → isInKer read x → isInIm E₆ x
    exact = At₁₄.exact

    annihilate : (x : π' 15 X) → isInKer read (fst E₆ x)
    annihilate = At₁₄.annihilate

    -- The suspension target π₁₅(S⁷) has exponent two. By exactness
    -- the preceding boundary therefore covers every double in π₁₄(S⁶).
    halves : (y : fst B) → isInIm d (pos 2 ℤ[ B ]· y)
    halves y = At₁₃.previous _ (homPresℤ· E y (pos 2) ∙ Algebra.source (fst E y))

    two : (x : π' 16 (S₊∙ 7)) → pos 2 ℤ[ π'Gr 15 (S₊∙ 13) ]· fst read x ≡ 1π' 16
    two x = Algebra.bound d halves (fst read x) (At₁₃.following x)
